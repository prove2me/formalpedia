-- Prove2me | solution 1 for BilatMatch.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:04:43.10424+00:00
-- url     : https://prove2.me/submissions/9d842018-513d-4216-807e-3a31d48702ec

import Mathlib
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB

open MeasureTheory
namespace BilatMatch

/-- A finite grid quantizer only uses the finite vector of threshold comparisons. -/
theorem bm_meas_floor (G : Finset ℝ) : Measurable (floorTo (G : Set ℝ)) := by
  classical
  let output (p : G → Prop) := sSup {x : ℝ | ∃ g : G, x = g.val ∧ p g}
  have hm : Measurable (fun t : ℝ => fun g : G => g.val ≤ t) :=
    measurable_pi_lambda _ fun _ => measurableSet_setOfPred.mp measurableSet_Ici
  have hf : Measurable output := measurable_of_countable _
  convert hf.comp hm using 1
  funext t
  change sSup {x : ℝ | x ∈ G ∧ x ≤ t} = sSup {x : ℝ | ∃ g : G, x = g.val ∧ g.val ≤ t}
  congr 1
  ext t'
  constructor
  · rintro ⟨hG,ht⟩
    exact ⟨⟨t',hG⟩,rfl,ht⟩
  · rintro ⟨g,rfl,hg⟩
    exact ⟨g.property,hg⟩

theorem bm_meas_ceil (G : Finset ℝ) : Measurable (ceilTo (G : Set ℝ)) := by
  classical
  let output (p : G → Prop) := sInf {x : ℝ | ∃ g : G, x = g.val ∧ p g}
  have hm : Measurable (fun t : ℝ => fun g : G => t ≤ g.val) :=
    measurable_pi_lambda _ fun _ => measurableSet_setOfPred.mp measurableSet_Iic
  have hf : Measurable output := measurable_of_countable _
  convert hf.comp hm using 1
  funext t
  change sInf {x : ℝ | x ∈ G ∧ t ≤ x} = sInf {x : ℝ | ∃ g : G, x = g.val ∧ t ≤ g.val}
  congr 1
  ext t'
  constructor
  · rintro ⟨hG,ht⟩
    exact ⟨⟨t',hG⟩,rfl,ht⟩
  · rintro ⟨g,rfl,hg⟩
    exact ⟨g.property,hg⟩

theorem bm_floor_le (G : Finset ℝ) (t : ℝ) (h : ∃ g ∈ G, g ≤ t) : floorTo (G : Set ℝ) t ≤ t :=
  csSup_le (by simpa only [Set.nonempty_def, Set.mem_ofPred_eq, Finset.mem_coe] using h)
    (fun _ hx => hx.2)

theorem bm_floor_grid (G : Finset ℝ) (t : ℝ) (h : ∃ g ∈ G, g ≤ t) :
    floorTo (G : Set ℝ) t ∈ G := by
  classical
  let T := G.filter (· ≤ t)
  have ht : T.Nonempty := by simpa [T, Finset.Nonempty, and_assoc] using h
  have hmax := Finset.max'_mem T ht
  have hEq : floorTo (G : Set ℝ) t = T.max' ht := by
    refine IsGreatest.csSup_eq ?_
    · exact ⟨Finset.mem_filter.mp hmax, fun x hx => Finset.le_max' T x (Finset.mem_filter.mpr hx)⟩
  rw [hEq]
  exact (Finset.mem_filter.mp hmax).1

end BilatMatch

open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

/-- Push each independent prior forward under its own reporting map. -/
noncomputable def bmMapped (I : Market B S) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) : Market B S :=
  { I with buyerLaw := fun i => (I.buyerLaw i).map (f i), sellerLaw := fun j => (I.sellerLaw j).map (g j) }

def bmMapProfile (f : B → ℝ → ℝ) (g : S → ℝ → ℝ) (θ : Profile B S) : Profile B S :=
  (fun i => f i (θ.1 i), fun j => g j (θ.2 j))

theorem bm_map_preserving (I : Market B S) (hI : I.IsValid) (f : B → ℝ → ℝ) (g : S → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j)) :
    MeasurePreserving (bmMapProfile f g) (typeMeasure I) (typeMeasure (bmMapped I f g)) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hb : MeasurePreserving (fun (x : B → ℝ) i => f i (x i))
      (Measure.infinitePi I.buyerLaw) (Measure.infinitePi fun i => (I.buyerLaw i).map (f i)) :=
    ⟨measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i),
      Measure.infinitePi_map_pi I.buyerLaw hf⟩
  have hs : MeasurePreserving (fun (x : S → ℝ) j => g j (x j))
      (Measure.infinitePi I.sellerLaw) (Measure.infinitePi fun j => (I.sellerLaw j).map (g j)) :=
    ⟨measurable_pi_lambda _ fun j => (hg j).comp (measurable_pi_apply j),
      Measure.infinitePi_map_pi I.sellerLaw hg⟩
  exact hb.prod hs
end BilatMatch

open MeasureTheory
namespace BilatMatch

variable {B S : Type*} [Fintype B] [Fintype S]

/-- A choice of active real reports and a report translation for every agent. -/
structure ReportTranslation (B S : Type*) where
  f : B → ℝ → ℝ
  g : S → ℝ → ℝ
  mf : ∀ i, Measurable (f i)
  mg : ∀ j, Measurable (g j)
  P : B → Set ℝ
  Q : S → Set ℝ
  mP : ∀ i, MeasurableSet (P i)
  mQ : ∀ j, MeasurableSet (Q j)

namespace ReportTranslation
variable (T : ReportTranslation B S)

def active : Set (Profile B S) := fun θ => (∀ i, θ.1 i ∈ T.P i) ∧ ∀ j, θ.2 j ∈ T.Q j

theorem active_meas : MeasurableSet T.active := by
  change MeasurableSet ({θ : Profile B S | ∀ i, θ.1 i ∈ T.P i} ∩ {θ | ∀ j, θ.2 j ∈ T.Q j})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (T.mP i).preimage ((measurable_pi_apply i).comp measurable_fst))
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun j => (T.mQ j).preimage ((measurable_pi_apply j).comp measurable_snd))

omit [Fintype B] [Fintype S] in
theorem profile_meas : Measurable (bmMapProfile T.f T.g) := by
  unfold bmMapProfile
  exact (measurable_pi_lambda _ (fun i => (T.mf i).comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    (measurable_pi_lambda _ (fun j => (T.mg j).comp ((measurable_pi_apply j).comp measurable_snd)))

omit [Fintype B] [Fintype S] in
private theorem empty_mem {I : Market B S} (hI : I.IsValid) : (∅ : Set (B × S)) ∈ I.family := by
  obtain ⟨M, hM⟩ := hI.family_nonempty
  exact hI.family_downward M hM _ (Set.empty_subset _)

open Classical in
noncomputable def lift (I J : Market B S) (hI : I.IsValid) (hF : J.family = I.family)
    (A : Mechanism J) : Mechanism I where
  alloc := fun θ ω => if θ ∈ T.active then A.alloc (bmMapProfile T.f T.g θ) ω else ∅
  alloc_mem := by
    intro θ ω
    split_ifs
    · exact hF ▸ A.alloc_mem _ _
    · exact empty_mem hI
  alloc_meas := by
    intro e
    have h := (A.alloc_meas e).preimage ((T.profile_meas.comp measurable_fst).prodMk measurable_snd)
    have hact : MeasurableSet {p : Profile B S × unitInterval | p.1 ∈ T.active} := T.active_meas.preimage measurable_fst
    convert hact.inter h using 1
    ext ⟨θ,ω⟩
    by_cases ht : θ ∈ T.active <;> simp [ht]
  pay := fun θ u => if θ ∈ T.active then A.pay (bmMapProfile T.f T.g θ) u else 0
  pay_meas := fun u => Measurable.ite T.active_meas ((A.pay_meas u).comp T.profile_meas) measurable_const

variable {I J : Market B S} (hI : I.IsValid) (hF : J.family = I.family) (A : Mechanism J)

open Classical in
theorem pay_eq (θ : Profile B S) (u : B ⊕ S) :
    (T.lift I J hI hF A).pay θ u =
      if θ ∈ T.active then A.pay (bmMapProfile T.f T.g θ) u else 0 := rfl

open Classical in
theorem x_eq (θ : Profile B S) (e : B × S) :
    (T.lift I J hI hF A).x e θ =
      if θ ∈ T.active then A.x e (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.x, lift, ht]

open Classical in
theorem xB_eq (θ : Profile B S) (i : B) :
    (T.lift I J hI hF A).xB i θ =
      if θ ∈ T.active then A.xB i (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.xB, x_eq, ht]

open Classical in
theorem xS_eq (θ : Profile B S) (j : S) :
    (T.lift I J hI hF A).xS j θ =
      if θ ∈ T.active then A.xS j (bmMapProfile T.f T.g θ) else 0 := by
  by_cases ht : θ ∈ T.active <;> simp [Mechanism.xS, x_eq, ht]

omit [Fintype B] [Fintype S] in
theorem updateB_active {θ : Profile B S} (hθ : θ ∈ T.active) (i : B) (r : ℝ) :
    updateBuyer θ i r ∈ T.active ↔ r ∈ T.P i := by
  classical
  constructor
  · rintro ⟨h,_⟩
    simpa [updateBuyer] using h i
  · intro hr
    refine ⟨?_,hθ.2⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateBuyer] using hr
    · simpa [updateBuyer,Function.update_of_ne h] using hθ.1 k

omit [Fintype B] [Fintype S] in
theorem updateS_active {θ : Profile B S} (hθ : θ ∈ T.active) (j : S) (r : ℝ) :
    updateSeller θ j r ∈ T.active ↔ r ∈ T.Q j := by
  classical
  constructor
  · rintro ⟨_,h⟩
    simpa [updateSeller] using h j
  · intro hr
    refine ⟨hθ.1,?_⟩
    intro k
    by_cases h : k = j
    · subst k
      simpa [updateSeller] using hr
    · simpa [updateSeller,Function.update_of_ne h] using hθ.2 k

omit [Fintype B] [Fintype S] in
theorem map_updateB (θ : Profile B S) (i : B) (r : ℝ) :
    bmMapProfile T.f T.g (updateBuyer θ i r) =
      updateBuyer (bmMapProfile T.f T.g θ) i (T.f i r) := by
  classical
  apply Prod.ext
  · funext k
    by_cases h : k = i
    · subst k
      simp [bmMapProfile, updateBuyer]
    · simp [bmMapProfile, updateBuyer, Function.update_of_ne h]
  · rfl

omit [Fintype B] [Fintype S] in
theorem map_updateS (θ : Profile B S) (j : S) (r : ℝ) :
    bmMapProfile T.f T.g (updateSeller θ j r) =
      updateSeller (bmMapProfile T.f T.g θ) j (T.g j r) := by
  classical
  apply Prod.ext
  · rfl
  · funext k
    by_cases h : k = j
    · subst k
      simp [bmMapProfile, updateSeller]
    · simp [bmMapProfile, updateSeller, Function.update_of_ne h]

end ReportTranslation
end BilatMatch

open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Countable B] [Countable S] {I J : Market B S}

/-- Countable intersections of coordinatewise almost-sure facts hold for a random profile. -/
theorem bm_joint_ae (I : Market B S) (hI : I.IsValid) (P : B → ℝ → Prop) (Q : S → ℝ → Prop)
    (hp : ∀ i, ∀ᵐ t ∂I.buyerLaw i, P i t) (hq : ∀ j, ∀ᵐ t ∂I.sellerLaw j, Q j t) :
    ∀ᵐ θ ∂typeMeasure I, (∀ i, P i (θ.1 i)) ∧ ∀ j, Q j (θ.2 j) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  apply Filter.Eventually.and <;> rw [ae_all_iff]
  · intro i
    have h : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    exact h.quasiMeasurePreserving.tendsto_ae (hp i)
  · intro j
    have h : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    exact h.quasiMeasurePreserving.tendsto_ae (hq j)

theorem bmDomain_ae (J : Market B S) (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, ∀ᵐ t ∂J.law u, t ∈ D u) : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D :=
  bm_joint_ae J hJ (fun i t => t ∈ D (.inl i)) (fun j t => t ∈ D (.inr j))
    (fun i => hD (.inl i)) (fun j => hD (.inr j))

namespace ReportTranslation
variable (T : ReportTranslation B S)

omit [Countable B] [Countable S] in
theorem profile_preserving_laws (hI : I.IsValid)
    (hb : ∀ i, (I.buyerLaw i).map (T.f i) = J.buyerLaw i)
    (hs : ∀ j, (I.sellerLaw j).map (T.g j) = J.sellerLaw j) :
    MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J) := by
  have h := bm_map_preserving I hI T.f T.g T.mf T.mg
  have hh : typeMeasure (bmMapped I T.f T.g) = typeMeasure J := by
    unfold typeMeasure bmMapped
    rw [funext hb,funext hs]
  exact hh ▸ h

end ReportTranslation
end BilatMatch

open MeasureTheory
namespace BilatMatch

noncomputable def bmBuyUtil (D : Finset ℝ) (q : ℝ → ℝ) (t r : ℝ) : ℝ :=
  t * q r - buyerEnvelopePay (D : Set ℝ) q r

/-- On adjacent grid points, the envelope makes the buyer indifferent at the upper endpoint. -/
theorem bm_buyer_adjacent (D : Finset ℝ) (q : ℝ → ℝ) {d s : ℝ}
    (hd : d ∈ D) (hs : s ∈ D) (hds : d < s) (hnext : ∀ z ∈ D, d < z → s ≤ z) :
    bmBuyUtil D q s d = bmBuyUtil D q s s := by
  classical
  have hsuc : succIn (D : Set ℝ) d = s :=
    (show IsLeast {z : ℝ | z ∈ D ∧ d < z} s from ⟨⟨hs,hds⟩,fun z hz => hnext z hz.1 hz.2⟩).csInf_eq
  let small : Set ℝ := {z | z ∈ D ∧ z < d}
  have hsets : {z : ℝ | z ∈ D ∧ z < s} = insert d small := by
    ext z
    change (z ∈ D ∧ z < s) ↔ z = d ∨ (z ∈ D ∧ z < d)
    constructor
    · rintro ⟨hz,hzs⟩
      by_cases h : z = d
      · exact Or.inl h
      · exact Or.inr ⟨hz, lt_of_not_ge fun hdz => (not_le_of_gt hzs) (hnext z hz (lt_of_le_of_ne hdz (Ne.symm h)))⟩
    · rintro (rfl|⟨hz,hzd⟩)
      · exact ⟨hd,hds⟩
      · exact ⟨hz,hzd.trans hds⟩
  have hnot : d ∉ small := fun h => lt_irrefl d h.2
  have hfin : small.Finite := D.finite_toSet.subset fun _ hz => hz.1
  have hr : buyerRent (D : Set ℝ) q s = (s-d)*q d + buyerRent (D : Set ℝ) q d := by
    simp only [buyerRent, if_pos D.finite_toSet]
    change (∑ᶠ z ∈ {z : ℝ | z ∈ D ∧ z < s}, (succIn (D : Set ℝ) z - z)*q z) = _
    rw [hsets, finsum_mem_insert _ hnot hfin, hsuc]
    rfl
  unfold bmBuyUtil buyerEnvelopePay
  linarith only [hr]

theorem bm_floor_menu (D : Finset ℝ) (q : ℝ → ℝ) (hn : ∀ d ∈ D, 0 ≤ q d)
    (hm : MonotoneOn q (D : Set ℝ))
    (hic : ∀ d ∈ D, ∀ r ∈ D, bmBuyUtil D q d r ≤ bmBuyUtil D q d d)
    (hir : ∀ d ∈ D, 0 ≤ bmBuyUtil D q d d) (t : ℝ) :
    ((∃ d ∈ D, d ≤ t) → 0 ≤ bmBuyUtil D q t (floorTo (D : Set ℝ) t) ∧
      ∀ r ∈ D, bmBuyUtil D q t r ≤ bmBuyUtil D q t (floorTo (D : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ D, d ≤ t) → ∀ r ∈ D, bmBuyUtil D q t r ≤ 0) := by
  classical
  constructor
  · rintro ⟨a,ha,hat⟩
    let lower := D.filter (· ≤ t)
    have hne : lower.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hat⟩⟩
    let d := lower.max' hne
    have hd := Finset.mem_filter.mp (lower.max'_mem hne)
    have hmax : ∀ r ∈ D, r ≤ t → r ≤ d := fun r hr hrt => lower.le_max' r (Finset.mem_filter.mpr ⟨hr,hrt⟩)
    have hfloor : floorTo (D : Set ℝ) t = d :=
      (show IsGreatest {z : ℝ | z ∈ D ∧ z ≤ t} d from ⟨hd, fun z hz => hmax z hz.1 hz.2⟩).csSup_eq
    rw [hfloor]
    constructor
    · have h1 := hir d hd.1
      have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (hn d hd.1)
      unfold bmBuyUtil at *
      nlinarith only [h1,h2]
    · intro r hr
      by_cases hrd : r ≤ d
      · have h1 := hic d hd.1 r hr
        have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr (hm hr hd.1 hrd))
        unfold bmBuyUtil at *
        nlinarith only [h1,h2]
      · let upper := D.filter (d < ·)
        have hu : upper.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,lt_of_not_ge hrd⟩⟩
        let s := upper.min' hu
        have hs := Finset.mem_filter.mp (upper.min'_mem hu)
        have hnext : ∀ z ∈ D, d < z → s ≤ z := fun z hz hdz => upper.min'_le z (Finset.mem_filter.mpr ⟨hz,hdz⟩)
        have hts : t ≤ s := le_of_not_ge fun hst => (not_le_of_gt hs.2) (hmax s hs.1 hst)
        have h1 := hic s hs.1 r hr
        rw [← bm_buyer_adjacent D q hd.1 hs.1 hs.2 hnext] at h1
        have h2 := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr (hm hd.1 hr (le_of_not_ge hrd)))
        unfold bmBuyUtil at *
        nlinarith only [h1,h2]
  · intro h r hr
    let m := D.min' ⟨r,hr⟩
    have hmin : m ∈ D := D.min'_mem _
    have htm : t ≤ m := le_of_not_ge fun hmt => h ⟨m,hmin,hmt⟩
    have hempty : {z : ℝ | z ∈ D ∧ z < m} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => (not_le_of_gt hz.2) (D.min'_le _ hz.1)
    have hz : bmBuyUtil D q m m = 0 := by
      simp [bmBuyUtil,buyerEnvelopePay,buyerRent,D.finite_toSet,hempty]
    have h1 := hic m hmin r hr
    rw [hz] at h1
    have h2 := mul_nonneg (sub_nonneg.mpr htm) (hn r hr)
    unfold bmBuyUtil at *
    nlinarith only [h1,h2]

end BilatMatch

open MeasureTheory
namespace BilatMatch

noncomputable def bmSellUtil (D : Finset ℝ) (q : ℝ → ℝ) (t r : ℝ) : ℝ :=
  -(t * q r) - sellerEnvelopePay (D : Set ℝ) q r

/-- For adjacent costs, reporting the upper endpoint or the lower gives the same utility at the lower endpoint. -/
theorem bm_seller_adjacent (D : Finset ℝ) (q : ℝ → ℝ) {d s : ℝ}
    (hd : d ∈ D) (hs : s ∈ D) (hds : d < s) (hprev : ∀ z ∈ D, z < s → z ≤ d) :
    bmSellUtil D q d s = bmSellUtil D q d d := by
  classical
  have hpred : predIn (D : Set ℝ) s = d :=
    (show IsGreatest {z : ℝ | z ∈ D ∧ z < s} d from ⟨⟨hd,hds⟩,fun z hz => hprev z hz.1 hz.2⟩).csSup_eq
  let upper : Set ℝ := {z | z ∈ D ∧ s < z}
  have hsets : {z : ℝ | z ∈ D ∧ d < z} = insert s upper := by
    ext z
    change (z ∈ D ∧ d < z) ↔ z = s ∨ (z ∈ D ∧ s < z)
    constructor
    · rintro ⟨hz,hdz⟩
      by_cases h : z = s
      · exact Or.inl h
      · exact Or.inr ⟨hz, lt_of_not_ge fun hzs => (not_le_of_gt hdz) (hprev z hz (lt_of_le_of_ne hzs h))⟩
    · rintro (rfl|⟨hz,hsz⟩)
      · exact ⟨hs,hds⟩
      · exact ⟨hz,hds.trans hsz⟩
  have hnot : s ∉ upper := fun h => lt_irrefl s h.2
  have hfin : upper.Finite := D.finite_toSet.subset fun _ hz => hz.1
  have hr : sellerRent (D : Set ℝ) q d = (s-d)*q s + sellerRent (D : Set ℝ) q s := by
    simp only [sellerRent, if_pos D.finite_toSet]
    change (∑ᶠ z ∈ {z : ℝ | z ∈ D ∧ d < z}, (z - predIn (D : Set ℝ) z)*q z) = _
    rw [hsets, finsum_mem_insert _ hnot hfin, hpred]
    rfl
  unfold bmSellUtil sellerEnvelopePay
  linarith only [hr]

theorem bm_ceil_menu (D : Finset ℝ) (q : ℝ → ℝ) (hn : ∀ d ∈ D, 0 ≤ q d)
    (hm : AntitoneOn q (D : Set ℝ))
    (hic : ∀ d ∈ D, ∀ r ∈ D, bmSellUtil D q d r ≤ bmSellUtil D q d d)
    (hir : ∀ d ∈ D, 0 ≤ bmSellUtil D q d d) (t : ℝ) :
    ((∃ d ∈ D, t ≤ d) → 0 ≤ bmSellUtil D q t (ceilTo (D : Set ℝ) t) ∧
      ∀ r ∈ D, bmSellUtil D q t r ≤ bmSellUtil D q t (ceilTo (D : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ D, t ≤ d) → ∀ r ∈ D, bmSellUtil D q t r ≤ 0) := by
  classical
  constructor
  · rintro ⟨a,ha,hat⟩
    let upper := D.filter (t ≤ ·)
    have hne : upper.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hat⟩⟩
    let d := upper.min' hne
    have hd := Finset.mem_filter.mp (upper.min'_mem hne)
    have hmin : ∀ r ∈ D, t ≤ r → d ≤ r := fun r hr hrt => upper.min'_le r (Finset.mem_filter.mpr ⟨hr,hrt⟩)
    have hceil : ceilTo (D : Set ℝ) t = d :=
      (show IsLeast {z : ℝ | z ∈ D ∧ t ≤ z} d from ⟨hd, fun z hz => hmin z hz.1 hz.2⟩).csInf_eq
    rw [hceil]
    constructor
    · have h1 := hir d hd.1
      have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (hn d hd.1)
      unfold bmSellUtil at *
      nlinarith only [h1,h2]
    · intro r hr
      by_cases hrd : d ≤ r
      · have h1 := hic d hd.1 r hr
        have h2 := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr (hm hd.1 hr hrd))
        unfold bmSellUtil at *
        nlinarith only [h1,h2]
      · let lower := D.filter (· < d)
        have hu : lower.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,lt_of_not_ge hrd⟩⟩
        let s := lower.max' hu
        have hs := Finset.mem_filter.mp (lower.max'_mem hu)
        have hprev : ∀ z ∈ D, z < d → z ≤ s := fun z hz hdz => lower.le_max' z (Finset.mem_filter.mpr ⟨hz,hdz⟩)
        have hts : s ≤ t := le_of_not_ge fun hst => (not_le_of_gt hs.2) (hmin s hs.1 hst)
        have h1 := hic s hs.1 r hr
        rw [← bm_seller_adjacent D q hs.1 hd.1 hs.2 hprev] at h1
        have h2 := mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr (hm hr hd.1 (le_of_not_ge hrd)))
        unfold bmSellUtil at *
        nlinarith only [h1,h2]
  · intro h r hr
    let m := D.max' ⟨r,hr⟩
    have hmax : m ∈ D := D.max'_mem _
    have htm : m ≤ t := le_of_not_ge fun hmt => h ⟨m,hmax,hmt⟩
    have hempty : {z : ℝ | z ∈ D ∧ m < z} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => (not_le_of_gt hz.2) (D.le_max' _ hz.1)
    have hz : bmSellUtil D q m m = 0 := by
      simp [bmSellUtil,sellerEnvelopePay,sellerRent,D.finite_toSet,hempty]
    have h1 := hic m hmax r hr
    rw [hz] at h1
    have h2 := mul_nonneg (sub_nonneg.mpr htm) (hn r hr)
    unfold bmSellUtil at *
    nlinarith only [h1,h2]

end BilatMatch

open MeasureTheory
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

theorem bm_interimXB_nonneg (A : Mechanism J) (i : B) (r : ℝ) : 0 ≤ A.interimXB i r :=
  integral_nonneg fun _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg

theorem bm_interimXS_nonneg (A : Mechanism J) (j : S) (r : ℝ) : 0 ≤ A.interimXS j r :=
  integral_nonneg fun _ => tsum_nonneg fun _ => ENNReal.toReal_nonneg

theorem bm_ic_monoB (A : Mechanism J) (D : B ⊕ S → Set ℝ) (hic : A.IsBICOn D) (i : B) :
    MonotoneOn (A.interimXB i) (D (.inl i)) := by
  intro d hd r hr h
  rcases h.eq_or_lt with h|h
  · simp [h]
  by_contra! hq
  have a := hic.1 i d hd r hr
  have b := hic.1 i r hr d hd
  unfold Mechanism.utilB at a b
  nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

theorem bm_ic_antiS (A : Mechanism J) (D : B ⊕ S → Set ℝ) (hic : A.IsBICOn D) (j : S) :
    AntitoneOn (A.interimXS j) (D (.inr j)) := by
  intro d hd r hr h
  rcases h.eq_or_lt with h|h
  · simp [h]
  by_contra! hq
  have a := hic.2 j d hd r hr
  have b := hic.2 j r hr d hd
  unfold Mechanism.utilS at a b
  nlinarith only [a,b,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq)]

theorem bm_intpayB (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (i : B)
    (r : ℝ) (hr : r ∈ D (.inl i)) :
    A.interimPayB i r = buyerEnvelopePay (D (.inl i)) (A.interimXB i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hupdate : ∀ᵐ θ ∂typeMeasure J, updateBuyer θ i r ∈ domainProfiles D := by
    filter_upwards [hdom] with θ varθ
    refine ⟨?_,varθ.2⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateBuyer] using hr
    · simpa [updateBuyer,Function.update_of_ne h] using varθ.1 k
  unfold Mechanism.interimPayB
  calc
    _ = ∫ _ : Profile B S, buyerEnvelopePay (D (.inl i)) (A.interimXB i) r ∂typeMeasure J := by
      apply integral_congr_ae
      filter_upwards [hupdate] with θ hθ
      simpa [updateBuyer] using (henv _ hθ).1 i
    _ = _ := by simp

theorem bm_buyer_response (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : B) (G : Finset ℝ) (he : D (.inl i) = (G : Set ℝ)) (t : ℝ) :
    ((∃ d ∈ G, d ≤ t) → 0 ≤ A.utilB i t (floorTo (G : Set ℝ) t) ∧
      ∀ r ∈ G, A.utilB i t r ≤ A.utilB i t (floorTo (G : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ G, d ≤ t) → ∀ r ∈ G, A.utilB i t r ≤ 0) := by
  classical
  have hn (z) (hz : z ∈ G) : z ∈ D (.inl i) := he ▸ hz
  have huv (v r) (hr : r ∈ G) : A.utilB i v r = bmBuyUtil G (A.interimXB i) v r := by
    simp only [Mechanism.utilB, bmBuyUtil, bm_intpayB hJ D hdom A henv i r (hn r hr), he]
  have g := bm_floor_menu G (A.interimXB i) (fun z _ => bm_interimXB_nonneg A i z)
    (he ▸ bm_ic_monoB A D hic i)
    (fun d hd r hr => by simpa only [← huv d r hr, ← huv d d hd] using hic.1 i d (hn d hd) r (hn r hr))
    (fun d hd => by simpa only [← huv d d hd] using hir.1 i d (hn d hd)) t
  constructor
  · intro h
    have hmem : floorTo (G : Set ℝ) t ∈ G := by
      let Q := G.filter (fun d => d ≤ t)
      have hQ : Q.Nonempty := by obtain ⟨d,hd,ht⟩ := h; exact ⟨d,Finset.mem_filter.mpr ⟨hd,ht⟩⟩
      let m := Q.max' hQ
      have hm := Finset.mem_filter.mp (Q.max'_mem hQ)
      have hgate : floorTo (G : Set ℝ) t = m :=
        (show IsGreatest {d : ℝ | d ∈ G ∧ d ≤ t} m from
          ⟨hm,fun d hd => Q.le_max' d (Finset.mem_filter.mpr hd)⟩).csSup_eq
      exact hgate ▸ hm.1
    exact ⟨(huv _ _ hmem).symm ▸ (g.1 h).1,fun r hr => by simpa only [huv t r hr,huv t _ hmem] using (g.1 h).2 r hr⟩
  · intro h r hr
    simpa only [huv t r hr] using g.2 h r hr

theorem bm_intpayS (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (i : S)
    (r : ℝ) (hr : r ∈ D (.inr i)) :
    A.interimPayS i r = sellerEnvelopePay (D (.inr i)) (A.interimXS i) r := by
  classical
  let : ∀ i, IsProbabilityMeasure (J.buyerLaw i) := hJ.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (J.sellerLaw j) := hJ.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure J) := by unfold typeMeasure; infer_instance
  have hupdate : ∀ᵐ θ ∂typeMeasure J, updateSeller θ i r ∈ domainProfiles D := by
    filter_upwards [hdom] with θ varθ
    refine ⟨varθ.1,?_⟩
    intro k
    by_cases h : k = i
    · subst k
      simpa [updateSeller] using hr
    · simpa [updateSeller,Function.update_of_ne h] using varθ.2 k
  unfold Mechanism.interimPayS
  calc
    _ = ∫ _ : Profile B S, sellerEnvelopePay (D (.inr i)) (A.interimXS i) r ∂typeMeasure J := by
      apply integral_congr_ae
      filter_upwards [hupdate] with θ hθ
      simpa [updateSeller] using (henv _ hθ).2 i
    _ = _ := by simp

theorem bm_seller_response (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : S) (G : Finset ℝ) (he : D (.inr i) = (G : Set ℝ)) (t : ℝ) :
    ((∃ d ∈ G, t ≤ d) → 0 ≤ A.utilS i t (ceilTo (G : Set ℝ) t) ∧
      ∀ r ∈ G, A.utilS i t r ≤ A.utilS i t (ceilTo (G : Set ℝ) t)) ∧
    ((¬ ∃ d ∈ G, t ≤ d) → ∀ r ∈ G, A.utilS i t r ≤ 0) := by
  classical
  have hn (z) (hz : z ∈ G) : z ∈ D (.inr i) := he ▸ hz
  have huv (v r) (hr : r ∈ G) : A.utilS i v r = bmSellUtil G (A.interimXS i) v r := by
    simp only [Mechanism.utilS, bmSellUtil, bm_intpayS hJ D hdom A henv i r (hn r hr), he]
  have g := bm_ceil_menu G (A.interimXS i) (fun z _ => bm_interimXS_nonneg A i z)
    (he ▸ bm_ic_antiS A D hic i)
    (fun d hd r hr => by simpa only [← huv d r hr, ← huv d d hd] using hic.2 i d (hn d hd) r (hn r hr))
    (fun d hd => by simpa only [← huv d d hd] using hir.2 i d (hn d hd)) t
  constructor
  · intro h
    have hmem : ceilTo (G : Set ℝ) t ∈ G := by
      let Q := G.filter (fun d => t ≤ d)
      have hQ : Q.Nonempty := by obtain ⟨d,hd,ht⟩ := h; exact ⟨d,Finset.mem_filter.mpr ⟨hd,ht⟩⟩
      let m := Q.min' hQ
      have hm := Finset.mem_filter.mp (Q.min'_mem hQ)
      have hgate : ceilTo (G : Set ℝ) t = m :=
        (show IsLeast {d : ℝ | d ∈ G ∧ t ≤ d} m from
          ⟨hm,fun d hd => Q.min'_le d (Finset.mem_filter.mpr hd)⟩).csInf_eq
      exact hgate ▸ hm.1
    exact ⟨(huv _ _ hmem).symm ▸ (g.1 h).1,fun r hr => by simpa only [huv t r hr,huv t _ hmem] using (g.1 h).2 r hr⟩
  · intro h r hr
    simpa only [huv t r hr] using g.2 h r hr

end BilatMatch

open MeasureTheory Set
namespace BilatMatch

def bm4Domain (l u : ℝ) (d : Set ℝ) := (d.Finite ∧ l ∈ d ∧ u ∈ d ∧ d ⊆ Icc l u) ∨ d = Icc l u

theorem b4end {l u : ℝ} (hlu : l ≤ u) {d : Set ℝ} (hd : bm4Domain l u d) :
    l ∈ d ∧ u ∈ d ∧ d ⊆ Icc l u := by
  rcases hd with h|rfl
  · exact h.2
  · exact ⟨left_mem_Icc.mpr hlu,right_mem_Icc.mpr hlu,Subset.rfl⟩

theorem b4ClipMem (l u : ℝ) (hlu : l ≤ u) (t : ℝ) : proj l u t ∈ Icc l u :=
  ⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩

theorem b4BuyerRound {B S : Type*} (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (i : B) :
    Measurable (roundMap l u D (.inl i)) ∧ ∀ t,
      roundMap l u D (.inl i) t ∈ D (.inl i) ∧ roundMap l u D (.inl i) t ≤ proj l u t := by
  classical
  have he := b4end hlu (hD (.inl i))
  have hm : Measurable (proj l u) := by unfold proj; fun_prop
  by_cases hf : (D (.inl i)).Finite
  · let G := hf.toFinset
    have hd : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
    have heq : roundMap l u D (.inl i) = floorTo (G : Set ℝ) ∘ proj l u := by
      funext t; simp only [roundMap,hd,if_pos G.finite_toSet,Function.comp_apply]
    rw [heq]
    refine ⟨(bm_meas_floor G).comp hm, ?_⟩
    intro t
    have hx : ∃ g ∈ G, g ≤ proj l u t := ⟨l,hf.mem_toFinset.mpr he.1,(b4ClipMem l u hlu t).1⟩
    exact ⟨hf.mem_toFinset.mp (bm_floor_grid G _ hx), bm_floor_le G _ hx⟩
  · have hd := (hD (.inl i)).resolve_left fun h => hf h.1
    have heq : roundMap l u D (.inl i) = proj l u := by
      funext t; simp only [roundMap,if_neg hf]
    rw [heq,hd]
    exact ⟨hm,fun t => ⟨b4ClipMem l u hlu t,le_rfl⟩⟩

theorem b4SellerRound {B S : Type*} (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (j : S) :
    Measurable (roundMap l u D (.inr j)) ∧ ∀ t,
      roundMap l u D (.inr j) t ∈ D (.inr j) ∧ proj l u t ≤ roundMap l u D (.inr j) t := by
  classical
  have he := b4end hlu (hD (.inr j))
  have hm : Measurable (proj l u) := by unfold proj; fun_prop
  by_cases hf : (D (.inr j)).Finite
  · let G := hf.toFinset
    have hd : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
    have heq : roundMap l u D (.inr j) = ceilTo (G : Set ℝ) ∘ proj l u := by
      funext t; simp only [roundMap,hd,if_pos G.finite_toSet,Function.comp_apply]
    rw [heq]
    refine ⟨(bm_meas_ceil G).comp hm,?_⟩
    intro t
    let F := G.filter (proj l u t ≤ ·)
    have hn : F.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr he.2.1,(b4ClipMem l u hlu t).2⟩⟩
    have hmin := Finset.mem_filter.mp (F.min'_mem hn)
    have heq : ceilTo (G : Set ℝ) (proj l u t) = F.min' hn :=
      IsLeast.csInf_eq ⟨hmin,fun z hz => F.min'_le z (Finset.mem_filter.mpr hz)⟩
    change ceilTo (G : Set ℝ) (proj l u t) ∈ D (.inr j) ∧ proj l u t ≤ ceilTo (G : Set ℝ) (proj l u t)
    rw [heq]
    exact ⟨hf.mem_toFinset.mp hmin.1,hmin.2⟩
  · have hd := (hD (.inr j)).resolve_left fun h => hf h.1
    have heq : roundMap l u D (.inr j) = proj l u := by
      funext t; simp only [roundMap,if_neg hf]
    rw [heq,hd]
    exact ⟨hm,fun t => ⟨b4ClipMem l u hlu t,le_rfl⟩⟩

theorem b4_positive_gap (l u x y a b : ℝ) (hlu : l ≤ u)
    (ha : a ≤ proj l u x) (hb : proj l u y ≤ b) (h : b < a) :
    a-b ≤ x-y ∧ y < x := by
  have hxy := hb.trans_lt (h.trans_le ha)
  have hl : l < x := by
    by_contra! hxl
    have he : proj l u x = l := max_eq_left ((min_le_right _ _).trans hxl)
    rw [he] at hxy
    exact hxy.not_ge (b4ClipMem l u hlu y).1
  have hu : y < u := by
    by_contra! huy
    have he : proj l u y = u := by simp [proj,min_eq_left huy,max_eq_right hlu]
    rw [he] at hxy
    exact hxy.not_ge (b4ClipMem l u hlu x).2
  have ha' : a ≤ x := ha.trans (max_le hl.le (min_le_right _ _))
  have hb' : y ≤ b := by
    apply le_trans _ hb
    simpa only [proj,min_eq_right hu.le] using le_max_right l y
  exact ⟨sub_le_sub ha' hb',hb'.trans_lt (h.trans_le ha')⟩

end BilatMatch

open MeasureTheory
namespace BilatMatch

private theorem bm_chord_bounds (D : Finset ℝ) (q u : ℝ → ℝ)
    (hm : MonotoneOn q (D : Set ℝ))
    (hadj : ∀ a ∈ D, ∀ b ∈ D, a < b → (∀ k ∈ D, a < k → b ≤ k) →
      (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b)
    (a : ℝ) (ha : a ∈ D) (b : ℝ) (hb : b ∈ D) (hab : a ≤ b) :
    (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b := by
  classical
  let P (t : ℝ) := D.filter (· < t)
  suffices h : ∀ n t, (P t).card = n → t ∈ D → a ≤ t →
      (t-a)*q a ≤ u t-u a ∧ u t-u a ≤ (t-a)*q t from h _ _ rfl hb hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht hD hat
    rcases hat.lt_or_eq with hlt|rfl
    · have hP : (P t).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hlt⟩⟩
      let k := (P t).max' hP
      have hk : k ∈ P t := Finset.max'_mem _ _
      have hkD := Finset.mem_filter.mp hk
      have hak : a ≤ k := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha,hlt⟩)
      have hnext : ∀ z ∈ D, k < z → t ≤ z := by
        intro z hz hkz
        by_contra! hzt
        exact hkz.not_ge (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hz,hzt⟩))
      have hc : (P k).card < n := by
        rw [← ht]
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_of_subset (fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
          (Finset.mem_filter.mp hz).2.trans hkD.2⟩) |>.mpr
        exact ⟨k,hk,by simp [P]⟩
      obtain ⟨hl,hu⟩ := ih _ hc k rfl hkD.1 hak
      obtain ⟨hl',hu'⟩ := hadj k hkD.1 t hD hkD.2 hnext
      have hqa := mul_le_mul_of_nonneg_left (hm ha hkD.1 hak) (sub_nonneg.mpr hkD.2.le)
      have hqb := mul_le_mul_of_nonneg_left (hm hkD.1 hD hkD.2.le) (sub_nonneg.mpr hak)
      exact ⟨by nlinarith only [hl,hl',hqa],by nlinarith only [hu,hu',hqb]⟩
    · simp

theorem bm_finite_buyer_ic (D : Finset ℝ) (q : ℝ → ℝ) (hm : MonotoneOn q (D : Set ℝ))
    (t : ℝ) (ht : t ∈ D) (r : ℝ) (hr : r ∈ D) :
    bmBuyUtil D q t r ≤ bmBuyUtil D q t t := by
  let u (v : ℝ) := bmBuyUtil D q v v
  have ha (a) (ha : a ∈ D) (b) (hb : b ∈ D) (lt : a < b) (h : ∀ k ∈ D, a < k → b ≤ k) :
      (b-a)*q a ≤ u b-u a ∧ u b-u a ≤ (b-a)*q b := by
    have h1 := bm_buyer_adjacent D q ha hb lt h
    have h2 := mul_le_mul_of_nonneg_left (hm ha hb lt.le) (sub_nonneg.mpr lt.le)
    unfold u bmBuyUtil at *
    constructor <;> nlinarith only [h1,h2]
  rcases le_total r t with h|h
  · have h1 := (bm_chord_bounds D q u hm ha r hr t ht h).1
    unfold u bmBuyUtil at *
    nlinarith only [h1]
  · have h1 := (bm_chord_bounds D q u hm ha t ht r hr h).2
    unfold u bmBuyUtil at *
    nlinarith only [h1]

theorem bm_finite_seller_ic (D : Finset ℝ) (q : ℝ → ℝ) (hm : AntitoneOn q (D : Set ℝ))
    (t : ℝ) (ht : t ∈ D) (r : ℝ) (hr : r ∈ D) :
    bmSellUtil D q t r ≤ bmSellUtil D q t t := by
  let u (v : ℝ) := bmSellUtil D q v v
  let g (v : ℝ) := -q v
  have hg : MonotoneOn g (D : Set ℝ) := fun _ ha _ hb h => neg_le_neg (hm ha hb h)
  have ha (a) (ha : a ∈ D) (b) (hb : b ∈ D) (lt : a < b) (h : ∀ k ∈ D, a < k → b ≤ k) :
      (b-a)*g a ≤ u b-u a ∧ u b-u a ≤ (b-a)*g b := by
    have hp : ∀ z ∈ D, z < b → z ≤ a := by
      intro z hz hz'
      exact le_of_not_gt (fun haz => hz'.not_ge (h z hz haz))
    have h1 := bm_seller_adjacent D q ha hb lt hp
    have h2 := mul_le_mul_of_nonneg_left (hg ha hb lt.le) (sub_nonneg.mpr lt.le)
    unfold u g bmSellUtil at *
    constructor <;> nlinarith only [h1,h2]
  rcases le_total r t with h|h
  · have h1 := (bm_chord_bounds D g u hg ha r hr t ht h).1
    unfold u g bmSellUtil at *
    nlinarith only [h1]
  · have h1 := (bm_chord_bounds D g u hg ha t ht r hr h).2
    unfold u g bmSellUtil at *
    nlinarith only [h1]

end BilatMatch

open MeasureTheory
namespace BilatMatch

theorem bm_finite_buyer_ir (D : Finset ℝ) (q : ℝ → ℝ) (hm : MonotoneOn q (D : Set ℝ))
    (hn : ∀ t, 0 ≤ q t) (t : ℝ) (ht : t ∈ D) : 0 ≤ bmBuyUtil D q t t := by
  classical
  let a := D.min' ⟨t,ht⟩
  have ha : a ∈ D := D.min'_mem _
  have hl : a ≤ t := D.min'_le t ht
  have he : {x : ℝ | x ∈ D ∧ x < a} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge (D.min'_le x h.1))
  have hbase : buyerRent (D : Set ℝ) q a = 0 := by simp [buyerRent,D.finite_toSet,he]
  have hbest := bm_finite_buyer_ic D q hm t ht a ha
  unfold bmBuyUtil buyerEnvelopePay at *
  nlinarith only [hbest,hbase,mul_nonneg (sub_nonneg.mpr hl) (hn a)]

theorem bm_finite_seller_ir (D : Finset ℝ) (q : ℝ → ℝ) (hm : AntitoneOn q (D : Set ℝ))
    (hn : ∀ t, 0 ≤ q t) (t : ℝ) (ht : t ∈ D) : 0 ≤ bmSellUtil D q t t := by
  classical
  let a := D.max' ⟨t,ht⟩
  have ha : a ∈ D := D.max'_mem _
  have hl : t ≤ a := D.le_max' t ht
  have he : {x : ℝ | x ∈ D ∧ a < x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge (D.le_max' x h.1))
  have hbase : sellerRent (D : Set ℝ) q a = 0 := by simp [sellerRent,D.finite_toSet,he]
  have hbest := bm_finite_seller_ic D q hm t ht a ha
  unfold bmSellUtil sellerEnvelopePay at *
  nlinarith only [hbest,hbase,mul_nonneg (sub_nonneg.mpr hl) (hn a)]

end BilatMatch

open MeasureTheory Set
namespace BilatMatch

private theorem bmIntervalChord {l u : ℝ} {q : ℝ → ℝ} (hm : MonotoneOn q (Icc l u))
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
    (b-a) * q a ≤ ∫ t in a..b, q t ∧ (∫ t in a..b, q t) ≤ (b-a) * q b := by
  have hInt := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable (μ:=volume)
  have h₁ := intervalIntegral.integral_mono_on (f := fun _ => q a) (g := q) hab intervalIntegrable_const hInt
    (fun t ht => hm ha ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ ht.1)
  have h₂ := intervalIntegral.integral_mono_on (f := q) (g := fun _ => q b) hab hInt intervalIntegrable_const
    (fun t ht => hm ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩ hb ht.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using And.intro h₁ h₂

private theorem bmIntervalAntiChord {l u : ℝ} {q : ℝ → ℝ} (hm : AntitoneOn q (Icc l u))
    {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a ≤ b) :
    (b-a) * q b ≤ ∫ t in a..b, q t ∧ (∫ t in a..b, q t) ≤ (b-a) * q a := by
  have h := bmIntervalChord (q:=fun t => -q t) (fun _ ha _ hb h => neg_le_neg (hm ha hb h)) ha hb hab
  simp only [intervalIntegral.integral_neg] at h
  exact ⟨by nlinarith only [h.2], by nlinarith only [h.1]⟩

theorem bm_interval_buyer_ic {l u : ℝ} (hlu : l < u) (q : ℝ → ℝ) (hm : MonotoneOn q (Icc l u))
    (t r : ℝ) (ht : t ∈ Icc l u) (hr : r ∈ Icc l u) :
    t*q r - buyerEnvelopePay (Icc l u) q r ≤ t*q t - buyerEnvelopePay (Icc l u) q t := by
  simp only [buyerEnvelopePay,buyerRent,if_neg (Icc_infinite hlu).not_finite,csInf_Icc hlu.le]
  have hInt {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      IntervalIntegrable q volume a b := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hl : l ∈ Icc l u := left_mem_Icc.mpr hlu.le
  rcases le_total r t with h|h
  · have hc := (bmIntervalChord hm hr ht h).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hl hr) (hInt hr ht)
    nlinarith only [hc,hadd]
  · have hc := (bmIntervalChord hm ht hr h).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hl ht) (hInt ht hr)
    nlinarith only [hc,hadd]

theorem bm_interval_seller_ic {l u : ℝ} (hlu : l < u) (q : ℝ → ℝ) (hm : AntitoneOn q (Icc l u))
    (t r : ℝ) (ht : t ∈ Icc l u) (hr : r ∈ Icc l u) :
    -(t*q r) - sellerEnvelopePay (Icc l u) q r ≤ -(t*q t) - sellerEnvelopePay (Icc l u) q t := by
  simp only [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite hlu).not_finite,csSup_Icc hlu.le]
  have hInt {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      IntervalIntegrable q volume a b := (hm.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hu : u ∈ Icc l u := right_mem_Icc.mpr hlu.le
  rcases le_total r t with h|h
  · have hc := (bmIntervalAntiChord hm hr ht h).2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt hr ht) (hInt ht hu)
    nlinarith only [hc,hadd]
  · have hc := (bmIntervalAntiChord hm ht hr h).1
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hInt ht hr) (hInt hr hu)
    nlinarith only [hc,hadd]

end BilatMatch

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

/-- On each auxiliary domain, normalized envelope transfers and monotone interim allocations
implement truthfulness and nonnegative truthful utility. -/
theorem bm_normalized_ic_ir (hJ : J.IsValid) (l u : ℝ) (hlu : l ≤ u)
    (D : B ⊕ S → Set ℝ) (hD : ∀ z, (D z).Finite ∨ D z = Icc l u)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D)
    (hmB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j))) :
    A.IsBICOn D ∧ A.IsIIROn D := by
  classical
  have hb (i : B) (t r : ℝ) (ht : t ∈ D (.inl i)) (hr : r ∈ D (.inl i)) :
      A.utilB i t r ≤ A.utilB i t t ∧ 0 ≤ A.utilB i t t := by
    simp only [Mechanism.utilB,bm_intpayB hJ D hdom A henv i r hr,bm_intpayB hJ D hdom A henv i t ht]
    by_cases hf : (D (.inl i)).Finite
    · let G := hf.toFinset
      have he : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
      have ht' : t ∈ G := hf.mem_toFinset.mpr ht
      have hr' : r ∈ G := hf.mem_toFinset.mpr hr
      rw [he]
      exact ⟨bm_finite_buyer_ic G _ (he ▸ hmB i) t ht' r hr',
        bm_finite_buyer_ir G _ (he ▸ hmB i) (bm_interimXB_nonneg A i) t ht'⟩
    · have he := (hD (.inl i)).resolve_left hf
      have lt : l < u := hlu.lt_of_ne (fun h => hf (by simpa [he,h] using (Set.finite_singleton u)))
      rw [he]
      refine ⟨bm_interval_buyer_ic lt _ (he ▸ hmB i) t r (he ▸ ht) (he ▸ hr),?_⟩
      simp only [buyerEnvelopePay,buyerRent,if_neg (Icc_infinite lt).not_finite,csInf_Icc hlu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg_of_forall (show t ∈ Icc l u from he ▸ ht).1 (bm_interimXB_nonneg A i)
  have hs (j : S) (t r : ℝ) (ht : t ∈ D (.inr j)) (hr : r ∈ D (.inr j)) :
      A.utilS j t r ≤ A.utilS j t t ∧ 0 ≤ A.utilS j t t := by
    simp only [Mechanism.utilS,bm_intpayS hJ D hdom A henv j r hr,bm_intpayS hJ D hdom A henv j t ht]
    by_cases hf : (D (.inr j)).Finite
    · let G := hf.toFinset
      have he : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
      have ht' : t ∈ G := hf.mem_toFinset.mpr ht
      have hr' : r ∈ G := hf.mem_toFinset.mpr hr
      rw [he]
      exact ⟨bm_finite_seller_ic G _ (he ▸ hmS j) t ht' r hr',
        bm_finite_seller_ir G _ (he ▸ hmS j) (bm_interimXS_nonneg A j) t ht'⟩
    · have he := (hD (.inr j)).resolve_left hf
      have lt : l < u := hlu.lt_of_ne (fun h => hf (by simpa [he,h] using (Set.finite_singleton u)))
      rw [he]
      refine ⟨bm_interval_seller_ic lt _ (he ▸ hmS j) t r (he ▸ ht) (he ▸ hr),?_⟩
      simp only [sellerEnvelopePay,sellerRent,if_neg (Icc_infinite lt).not_finite,csSup_Icc hlu,sub_sub_cancel]
      exact intervalIntegral.integral_nonneg_of_forall (show t ∈ Icc l u from he ▸ ht).2 (bm_interimXS_nonneg A j)
  exact ⟨⟨fun i t ht r hr => (hb i t r ht hr).1,fun j t ht r hr => (hs j t r ht hr).1⟩,
    fun i t ht => (hb i t t ht ht).2,fun j t ht => (hs j t t ht ht).2⟩
end BilatMatch

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} {J : Market B S}

private theorem b4_buyer_end {l u : ℝ} {d : Set ℝ} (hlu : l ≤ u) (hd : bm4Domain l u d) (q : ℝ → ℝ) :
    buyerEnvelopePay d q l = l * q l := by
  classical
  unfold buyerEnvelopePay buyerRent
  by_cases hf : d.Finite
  · have he : {x : ℝ | x ∈ d ∧ x < l} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge ((b4end hlu hd).2.2 h.1).1)
    simp [hf,he]
  · have he := hd.resolve_left fun h => hf h.1
    rw [if_neg hf,he]
    simp only [csInf_Icc hlu,intervalIntegral.integral_same,sub_zero]

private theorem b4_seller_end {l u : ℝ} {d : Set ℝ} (hlu : l ≤ u) (hd : bm4Domain l u d) (q : ℝ → ℝ) :
    sellerEnvelopePay d q u = -(u * q u) := by
  classical
  unfold sellerEnvelopePay sellerRent
  by_cases hf : d.Finite
  · have he : {x : ℝ | x ∈ d ∧ u < x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x h => h.2.not_ge ((b4end hlu hd).2.2 h.1).2)
    simp [hf,he]
  · have he := hd.resolve_left fun h => hf h.1
    rw [if_neg hf,he]
    simp only [csSup_Icc hlu,intervalIntegral.integral_same,sub_zero]

theorem b4BuyerValid (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z))
    (hJ : J.IsValid) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (i : B) (t : ℝ) :
    (l ≤ t → 0 ≤ A.utilB i t (roundMap l u D (.inl i) t) ∧
      ∀ r ∈ D (.inl i), A.utilB i t r ≤ A.utilB i t (roundMap l u D (.inl i) t)) ∧
    (t < l → (∀ r ∈ D (.inl i), A.utilB i t r ≤ 0) ∧
      (roundMap l u D (.inl i) t = l) ∧
      A.utilB i t l = (t-l) * A.interimXB i l) := by
  classical
  let d := D (.inl i)
  have h := b4end hlu (hD (.inl i))
  constructor
  · intro ht
    by_cases hf : d.Finite
    · let G := hf.toFinset
      have he : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
      have htG : ∃ g ∈ G, g ≤ t := ⟨l,hf.mem_toFinset.mpr h.1,ht⟩
      have hh := (bm_buyer_response hJ D hdom A henv hic hir i G he t).1 htG
      have hfl : floorTo (G : Set ℝ) t = roundMap l u D (.inl i) t := by
        simp only [roundMap,he,if_pos G.finite_toSet]
        unfold floorTo
        congr 1
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        constructor
        · rintro ⟨hxG,hxt⟩
          exact ⟨hxG,le_trans (le_min ((h.2.2 (hf.mem_toFinset.mp hxG)).2) hxt) (le_max_right _ _)⟩
        · rintro ⟨hxG,hxp⟩
          exact ⟨hxG,hxp.trans (max_le ht (min_le_right _ _))⟩
      rw [← hfl,he]
      exact hh
    · have he := (hD (.inl i)).resolve_left (fun h => hf h.1)
      rw [show roundMap l u D (.inl i) t = proj l u t by unfold roundMap; exact if_neg hf]
      by_cases hu : t ≤ u
      · rw [show proj l u t = t by simp [proj,min_eq_right hu,max_eq_right ht]]
        have hd : t ∈ D (.inl i) := he ▸ (show t ∈ Icc l u from ⟨ht,hu⟩)
        exact ⟨hir.1 i t hd,hic.1 i t hd⟩
      · have hut := le_of_not_ge hu
        rw [show proj l u t = u by simp [proj,min_eq_left hut,max_eq_right hlu]]
        have hh := hir.1 i u h.2.1
        constructor
        · unfold Mechanism.utilB at *
          nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hut) (bm_interimXB_nonneg A i u)]
        · intro r hr
          have hic' := hic.1 i u h.2.1 r hr
          have hm := bm_ic_monoB A D hic i hr h.2.1 (h.2.2 hr).2
          unfold Mechanism.utilB at *
          nlinarith only [hic',mul_nonneg (sub_nonneg.mpr hut) (sub_nonneg.mpr hm)]
  · intro ht
    have he : proj l u t = l := max_eq_left ((min_le_right _ _).trans ht.le)
    obtain ⟨hm,hs⟩ := (b4BuyerRound l u hlu D hD i).2 t
    have hrl : roundMap l u D (.inl i) t = l := le_antisymm (hs.trans_eq he) (h.2.2 hm).1
    have hp := (bm_intpayB hJ D hdom A henv i l h.1).trans (b4_buyer_end hlu (hD (.inl i)) _)
    refine ⟨?_,hrl,by unfold Mechanism.utilB; rw [hp]; ring⟩
    intro r hr
    have hl := hic.1 i l h.1 r hr
    unfold Mechanism.utilB at *
    rw [hp] at hl
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr ht.le) (bm_interimXB_nonneg A i r)]

theorem b4SellerValid (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z))
    (hJ : J.IsValid) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (j : S) (t : ℝ) :
    (t ≤ u → 0 ≤ A.utilS j t (roundMap l u D (.inr j) t) ∧
      ∀ r ∈ D (.inr j), A.utilS j t r ≤ A.utilS j t (roundMap l u D (.inr j) t)) ∧
    (u < t → (∀ r ∈ D (.inr j), A.utilS j t r ≤ 0) ∧
      (roundMap l u D (.inr j) t = u) ∧
      A.utilS j t u = (u-t) * A.interimXS j u) := by
  classical
  let d := D (.inr j)
  have h := b4end hlu (hD (.inr j))
  constructor
  · intro ht
    by_cases hf : d.Finite
    · let G := hf.toFinset
      have he : D (.inr j) = (G : Set ℝ) := hf.coe_toFinset.symm
      have htG : ∃ g ∈ G, t ≤ g := ⟨u,hf.mem_toFinset.mpr h.2.1,ht⟩
      have hh := (bm_seller_response hJ D hdom A henv hic hir j G he t).1 htG
      have hfl : ceilTo (G : Set ℝ) t = roundMap l u D (.inr j) t := by
        simp only [roundMap,he,if_pos G.finite_toSet]
        unfold ceilTo
        congr 1
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        constructor
        · rintro ⟨hxG,hxt⟩
          exact ⟨hxG,max_le ((h.2.2 (hf.mem_toFinset.mp hxG)).1) ((min_le_right _ _).trans hxt)⟩
        · rintro ⟨hxG,hxp⟩
          exact ⟨hxG,(le_trans (le_min ht le_rfl) (le_max_right _ _)).trans hxp⟩
      rw [← hfl,he]
      exact hh
    · have he := (hD (.inr j)).resolve_left (fun h => hf h.1)
      rw [show roundMap l u D (.inr j) t = proj l u t by unfold roundMap; exact if_neg hf]
      by_cases hl : l ≤ t
      · rw [show proj l u t = t by simp [proj,min_eq_right ht,max_eq_right hl]]
        have hd : t ∈ D (.inr j) := he ▸ (show t ∈ Icc l u from ⟨hl,ht⟩)
        exact ⟨hir.2 j t hd,hic.2 j t hd⟩
      · have htl := le_of_not_ge hl
        rw [show proj l u t = l by simp [proj,min_eq_right ht,max_eq_left htl]]
        have hh := hir.2 j l h.1
        constructor
        · unfold Mechanism.utilS at *
          nlinarith only [hh,mul_nonneg (sub_nonneg.mpr htl) (bm_interimXS_nonneg A j l)]
        · intro r hr
          have hic' := hic.2 j l h.1 r hr
          have hm := bm_ic_antiS A D hic j h.1 hr (h.2.2 hr).1
          unfold Mechanism.utilS at *
          nlinarith only [hic',mul_nonneg (sub_nonneg.mpr htl) (sub_nonneg.mpr hm)]
  · intro ht
    have he : proj l u t = u := by simp [proj,min_eq_left ht.le,max_eq_right hlu]
    obtain ⟨hm,hs⟩ := (b4SellerRound l u hlu D hD j).2 t
    rw [he] at hs
    have hru : roundMap l u D (.inr j) t = u := le_antisymm (h.2.2 hm).2 hs
    have hp := (bm_intpayS hJ D hdom A henv j u h.2.1).trans (b4_seller_end hlu (hD (.inr j)) _)
    refine ⟨?_,hru,by unfold Mechanism.utilS; rw [hp]; ring⟩
    intro r hr
    have hl := hic.2 j u h.2.1 r hr
    unfold Mechanism.utilS at *
    rw [hp] at hl
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr ht.le) (bm_interimXS_nonneg A j r)]
end BilatMatch

open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

theorem bm_meas_x {I : Market B S} (A : Mechanism I) (e : B × S) : Measurable (A.x e) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

theorem bm_meas_xB [Countable S] {I : Market B S} (A : Mechanism I) (i : B) : Measurable (A.xB i) :=
  Measurable.tsum (fun j => bm_meas_x A (i,j))

theorem bm_meas_xS [Countable B] {I : Market B S} (A : Mechanism I) (j : S) : Measurable (A.xS j) :=
  Measurable.tsum (fun i => bm_meas_x A (i,j))

theorem bm_meas_updateB (i : B) (r : ℝ) : Measurable (fun θ : Profile B S => updateBuyer θ i r) := by
  classical
  unfold updateBuyer
  fun_prop

theorem bm_meas_updateS (j : S) (r : ℝ) : Measurable (fun θ : Profile B S => updateSeller θ j r) := by
  classical
  unfold updateSeller
  fun_prop

end BilatMatch

open MeasureTheory

namespace BilatMatch.ReportTranslation
variable {B S : Type*} [Fintype B] [Fintype S] (T : ReportTranslation B S)
variable {I J : Market B S} (hI : I.IsValid) (hF : J.family = I.family) (A : Mechanism J)
  (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J))
  (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active)

private theorem integral_map_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {v : Measure X} {w : Measure Y} {m : X → Y} (hm : MeasurePreserving m v w)
    {f : X → ℝ} {g : Y → ℝ} (hg : Measurable g) (hfg : ∀ᵐ x ∂v, f x = g (m x)) :
    ∫ x, f x ∂v = ∫ y, g y ∂w := by
  rw [integral_congr_ae hfg, ← hm.map_eq, integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]


include hp hact

open Classical in
theorem interimB (i : B) (r : ℝ) :
    (T.lift I J hI hF A).interimXB i r = (if r ∈ T.P i then A.interimXB i (T.f i r) else 0) ∧
    (T.lift I J hI hF A).interimPayB i r = (if r ∈ T.P i then A.interimPayB i (T.f i r) else 0) := by
  by_cases hr : r ∈ T.P i
  · simp only [if_pos hr]
    constructor
    · unfold Mechanism.interimXB
      apply integral_map_ae hp ((bm_meas_xB A i).comp (bm_meas_updateB i _))
      filter_upwards [hact] with θ hθ
      rw [T.xB_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
      rfl
    · unfold Mechanism.interimPayB
      apply integral_map_ae hp ((A.pay_meas _).comp (bm_meas_updateB i _))
      filter_upwards [hact] with θ hθ
      rw [T.pay_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
      rfl
  · simp only [if_neg hr]
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.xB_eq hI hF A _ i).trans (if_neg fun hu => hr ((T.updateB_active hθ i r).mp hu))
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.pay_eq hI hF A _ _).trans (if_neg fun hu => hr ((T.updateB_active hθ i r).mp hu))

open Classical in
theorem utilB_eq (i : B) (t r : ℝ) :
    (T.lift I J hI hF A).utilB i t r = if r ∈ T.P i then A.utilB i t (T.f i r) else 0 := by
  obtain ⟨hx,hp'⟩ := T.interimB hI hF A hp hact i r
  by_cases h : r ∈ T.P i <;> simp [Mechanism.utilB, hx, hp', h]

theorem integrableB (hA : A.Admissible) (i : B) (r : ℝ) :
    Integrable (fun θ => (T.lift I J hI hF A).pay (updateBuyer θ i r) (.inl i)) (typeMeasure I) := by
  classical
  by_cases hr : r ∈ T.P i
  · have hint := hA.2.2.1 i (T.f i r)
    apply ((hp.integrable_comp hint.aestronglyMeasurable).mpr hint).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_pos ((T.updateB_active hθ i r).mpr hr), T.map_updateB]
    rfl
  · apply (integrable_zero (Profile B S) ℝ (typeMeasure I)).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_neg (fun hu => hr ((T.updateB_active hθ i r).mp hu))]
    rfl

open Classical in
theorem interimS (i : S) (r : ℝ) :
    (T.lift I J hI hF A).interimXS i r = (if r ∈ T.Q i then A.interimXS i (T.g i r) else 0) ∧
    (T.lift I J hI hF A).interimPayS i r = (if r ∈ T.Q i then A.interimPayS i (T.g i r) else 0) := by
  by_cases hr : r ∈ T.Q i
  · simp only [if_pos hr]
    constructor
    · unfold Mechanism.interimXS
      apply integral_map_ae hp ((bm_meas_xS A i).comp (bm_meas_updateS i _))
      filter_upwards [hact] with θ hθ
      rw [T.xS_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
      rfl
    · unfold Mechanism.interimPayS
      apply integral_map_ae hp ((A.pay_meas _).comp (bm_meas_updateS i _))
      filter_upwards [hact] with θ hθ
      rw [T.pay_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
      rfl
  · simp only [if_neg hr]
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.xS_eq hI hF A _ i).trans (if_neg fun hu => hr ((T.updateS_active hθ i r).mp hu))
    · apply integral_eq_zero_of_ae
      filter_upwards [hact] with θ hθ
      exact (T.pay_eq hI hF A _ _).trans (if_neg fun hu => hr ((T.updateS_active hθ i r).mp hu))

open Classical in
theorem utilS_eq (i : S) (t r : ℝ) :
    (T.lift I J hI hF A).utilS i t r = if r ∈ T.Q i then A.utilS i t (T.g i r) else 0 := by
  obtain ⟨hx,hp'⟩ := T.interimS hI hF A hp hact i r
  by_cases h : r ∈ T.Q i <;> simp [Mechanism.utilS, hx, hp', h]

theorem integrableS (hA : A.Admissible) (i : S) (r : ℝ) :
    Integrable (fun θ => (T.lift I J hI hF A).pay (updateSeller θ i r) (.inr i)) (typeMeasure I) := by
  classical
  by_cases hr : r ∈ T.Q i
  · have hint := hA.2.2.2 i (T.g i r)
    apply ((hp.integrable_comp hint.aestronglyMeasurable).mpr hint).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_pos ((T.updateS_active hθ i r).mpr hr), T.map_updateS]
    rfl
  · apply (integrable_zero (Profile B S) ℝ (typeMeasure I)).congr
    filter_upwards [hact] with θ hθ
    rw [T.pay_eq, if_neg (fun hu => hr ((T.updateS_active hθ i r).mp hu))]
    rfl

end BilatMatch.ReportTranslation

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

/-- Off-support reports opt out as a profile only in the bounded-prior construction. -/
noncomputable def b4T (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (full : Bool) : ReportTranslation B S where
  f := fun i => roundMap l u D (.inl i)
  g := fun j => roundMap l u D (.inr j)
  mf := fun i => (b4BuyerRound l u hlu D hD i).1
  mg := fun j => (b4SellerRound l u hlu D hD j).1
  P := fun _ => {t | full = true ∨ l ≤ t}
  Q := fun _ => {t | full = true ∨ t ≤ u}
  mP := fun _ => by cases full <;> simp; exact measurableSet_setOfPred.mp measurableSet_Ici
  mQ := fun _ => by cases full <;> simp; exact measurableSet_setOfPred.mp measurableSet_Iic

private theorem b4MenuOpt (m : ℝ → ℝ) (d : Set ℝ) (U : ℝ → ℝ → ℝ)
    (good active : ℝ → Prop) [DecidablePred active]
    (hd : ∀ r, m r ∈ d) (hg : ∀ t, good t → active t)
    (hw : ∀ t, good t → 0 ≤ U t (m t) ∧ ∀ z ∈ d, U t z ≤ U t (m t))
    (hl : ∀ t, ¬good t → ∀ z ∈ d, U t z ≤ 0)
    (hz : ∀ t, ¬good t → active t → U t (m t) = 0) :
    (∀ t r, (if active r then U t (m r) else 0) ≤ (if active t then U t (m t) else 0)) ∧
    ∀ t, 0 ≤ (if active t then U t (m t) else 0) := by
  constructor
  · intro t r
    by_cases h : good t
    · rw [if_pos (hg t h)]
      split_ifs with hr
      · exact (hw t h).2 _ (hd r)
      · exact (hw t h).1
    · have he : (if active t then U t (m t) else 0) = 0 := by split_ifs with hh; exact hz t h hh; rfl
      rw [he]
      split_ifs
      · exact hl t h _ (hd r)
      · rfl
  · intro t
    by_cases h : good t
    · rw [if_pos (hg t h)]; exact (hw t h).1
    · split_ifs with hh
      · rw [hz t h hh]
      · rfl

private theorem b4_xB_low (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (hpos : A.PosSurplusOn (domainProfiles D)) (i : B) : A.interimXB i l = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards [hdom] with θ hθ
  have hu : updateBuyer θ i l ∈ domainProfiles D := by
    refine ⟨?_,hθ.2⟩
    intro k; by_cases hk : k=i
    · subst k; simpa [updateBuyer] using (b4end hlu (hD (.inl i))).1
    · simpa [updateBuyer,Function.update_of_ne hk] using hθ.1 k
  have hz (j : S) : A.x (i,j) (updateBuyer θ i l) = 0 := by
    have he : {ω | (i,j) ∈ A.alloc (updateBuyer θ i l) ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have gp := hpos _ hu ω _ hω
      have hj := ((b4end hlu (hD (.inr j))).2.2 (hθ.2 j)).1
      simpa [updateBuyer, not_lt_of_ge hj] using gp
    simp [Mechanism.x,he]
  simp only [Mechanism.xB,hz,tsum_zero,Pi.zero_apply]

private theorem b4_xS_high (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (hpos : A.PosSurplusOn (domainProfiles D)) (j : S) : A.interimXS j u = 0 := by
  classical
  apply integral_eq_zero_of_ae
  filter_upwards [hdom] with θ hθ
  have hu : updateSeller θ j u ∈ domainProfiles D := by
    refine ⟨hθ.1,?_⟩
    intro k; by_cases hk : k=j
    · subst k; simpa [updateSeller] using (b4end hlu (hD (.inr j))).2.1
    · simpa [updateSeller,Function.update_of_ne hk] using hθ.2 k
  have hz (i : B) : A.x (i,j) (updateSeller θ j u) = 0 := by
    have he : {ω | (i,j) ∈ A.alloc (updateSeller θ j u) ω} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have gp := hpos _ hu ω _ hω
      have hi := ((b4end hlu (hD (.inl i))).2.2 (hθ.1 i)).2
      simpa [updateSeller, not_lt_of_ge hi] using gp
    simp [Mechanism.x,he]
  simp only [Mechanism.xS,hz,tsum_zero,Pi.zero_apply]

theorem b4LiftIC (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (full : Bool) (hI : I.IsValid) (hJ : J.IsValid)
    (hF : J.family = I.family) (A : Mechanism J) (henv : A.IsNormalizedEnvelope D)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (hpos : full = true → A.PosSurplusOn (domainProfiles D))
    (hp : MeasurePreserving (bmMapProfile (b4T l u hlu D hD full).f (b4T l u hlu D hD full).g) (typeMeasure I) (typeMeasure J))
    (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ (b4T l u hlu D hD full).active) :
    let A' := (b4T l u hlu D hD full).lift I J hI hF A
    A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) := by
  classical
  let T := b4T l u hlu D hD full
  have hb (i : B) := b4MenuOpt (T.f i) (D (.inl i)) (A.utilB i) (fun t => l ≤ t) (fun t => t ∈ T.P i)
    (fun r => ((b4BuyerRound l u hlu D hD i).2 r).1) (fun _ h => Or.inr h)
    (fun t => (b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).1)
    (fun t h => ((b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).2 (lt_of_not_ge h)).1)
    (fun t h ha => by
      obtain ⟨_,hr,hu⟩ := (b4BuyerValid l u hlu D hD hJ hdom A henv hic hir i t).2 (lt_of_not_ge h)
      change A.utilB i t (roundMap l u D (.inl i) t) = 0
      rw [hr,hu,b4_xB_low l u hlu D hD hdom A (hpos (ha.resolve_right h)) i,mul_zero])
  have hs (j : S) := b4MenuOpt (T.g j) (D (.inr j)) (A.utilS j) (fun t => t ≤ u) (fun t => t ∈ T.Q j)
    (fun r => ((b4SellerRound l u hlu D hD j).2 r).1) (fun _ h => Or.inr h)
    (fun t => (b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).1)
    (fun t h => ((b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).2 (lt_of_not_ge h)).1)
    (fun t h ha => by
      obtain ⟨_,hr,hu⟩ := (b4SellerValid l u hlu D hD hJ hdom A henv hic hir j t).2 (lt_of_not_ge h)
      change A.utilS j t (roundMap l u D (.inr j) t) = 0
      rw [hr,hu,b4_xS_high l u hlu D hD hdom A (hpos (ha.resolve_right h)) j,mul_zero])
  change (T.lift I J hI hF A).IsBICOn _ ∧ (T.lift I J hI hF A).IsIIROn _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i t _ r _; simpa only [T.utilB_eq hI hF A hp hact] using (hb i).1 t r
  · intro j t _ r _; simpa only [T.utilS_eq hI hF A hp hact] using (hs j).1 t r
  · intro i t _; simpa only [T.utilB_eq hI hF A hp hact] using (hb i).2 t
  · intro j t _; simpa only [T.utilS_eq hI hF A hp hact] using (hs j).2 t

end BilatMatch

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

private theorem b4NoTrade {A : Mechanism I} {θ : Profile B S} {e : B × S}
    (h : ¬∃ ω, e ∈ A.alloc θ ω) : A.x e θ = 0 := by
  have he : {ω : unitInterval | e ∈ A.alloc θ ω} = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun ω hω => h ⟨ω,hω⟩)
  simp [Mechanism.x,he]

theorem b4_pos_gft (D : Set (Profile B S)) (A : Mechanism J) (hpos : A.PosSurplusOn D)
    (θ : Profile B S) (ht : θ ∈ D) : 0 ≤ A.gftIntegrand θ := by
  unfold Mechanism.gftIntegrand
  apply tsum_nonneg
  intro e
  by_cases h : ∃ ω, e.val ∈ A.alloc θ ω
  · obtain ⟨ω,hω⟩ := h
    exact mul_nonneg (sub_nonneg.mpr (hpos _ ht ω _ hω).le) ENNReal.toReal_nonneg
  · simp [b4NoTrade h]

theorem b4MeasGft (A : Mechanism J) : Measurable A.gftIntegrand :=
  Measurable.tsum fun e : J.edges =>
    (((measurable_pi_apply e.val.1).comp measurable_fst).sub
      ((measurable_pi_apply e.val.2).comp measurable_snd)).mul (bm_meas_x A e.val)

theorem b4PointGain (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (hE : J.edges = I.edges) (A : Mechanism J) (θ : Profile B S) (ht : θ ∈ T.active)
    (h : ∀ e : B × S, (∃ ω, e ∈ A.alloc (bmMapProfile T.f T.g θ) ω) →
      T.f e.1 (θ.1 e.1) - T.g e.2 (θ.2 e.2) ≤ θ.1 e.1 - θ.2 e.2) :
    A.gftIntegrand (bmMapProfile T.f T.g θ) ≤ (T.lift I J hI hF A).gftIntegrand θ := by
  classical
  unfold Mechanism.gftIntegrand
  rw [hE]
  simp only [tsum_fintype]
  apply Finset.sum_le_sum
  intro e _
  rw [T.x_eq hI hF A θ e.val,if_pos ht]
  by_cases hn : ∃ ω, e.val ∈ A.alloc (bmMapProfile T.f T.g θ) ω
  · exact mul_le_mul_of_nonneg_right (h _ hn) ENNReal.toReal_nonneg
  · simp [b4NoTrade hn]

theorem b4PosLift (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (l u : ℝ) (hlu : l ≤ u) (A : Mechanism J) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ θ, bmMapProfile T.f T.g θ ∈ domainProfiles D)
    (hb : ∀ i t, T.f i t ≤ proj l u t) (hs : ∀ j t, proj l u t ≤ T.g j t)
    (hpos : A.PosSurplusOn (domainProfiles D)) :
    (T.lift I J hI hF A).PosSurplusOn Set.univ := by
  classical
  intro θ _ ω e he
  by_cases ht : θ ∈ T.active
  · have hpos' := hpos _ (hdom θ) ω e (by simpa [ReportTranslation.lift, ht] using he)
    exact (b4_positive_gap l u _ _ _ _ hlu (hb _ _) (hs _ _) hpos').2
  · simp [ReportTranslation.lift,ht] at he

theorem b4GainII (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (hE : J.edges = I.edges) (l u : ℝ) (hlu : l ≤ u) (A : Mechanism J) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ θ, bmMapProfile T.f T.g θ ∈ domainProfiles D)
    (hb : ∀ i t, T.f i t ≤ proj l u t) (hs : ∀ j t, proj l u t ≤ T.g j t)
    (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J))
    (hact : ∀ θ, θ ∈ T.active) (hpos : A.PosSurplusOn (domainProfiles D)) :
    let A' := T.lift I J hI hF A
    (∀ᵐ θ ∂typeMeasure I, 0 ≤ A'.gftIntegrand θ) ∧
      ENNReal.ofReal A.GFT ≤ ∫⁻ θ, ENNReal.ofReal (A'.gftIntegrand θ) ∂typeMeasure I := by
  classical
  let A' := T.lift I J hI hF A
  let φ := bmMapProfile T.f T.g
  have hn (θ : Profile B S) := b4_pos_gft _ _ (b4PosLift T hI hF l u hlu A D hdom hb hs hpos) θ (Set.mem_univ _)
  have hfrom (θ : Profile B S) := b4_pos_gft _ _ hpos _ (hdom θ)
  have hge (θ : Profile B S) : A.gftIntegrand (φ θ) ≤ A'.gftIntegrand θ := by
    refine b4PointGain T hI hF hE A θ (hact θ) ?_
    rintro e ⟨ω,hω⟩
    exact (b4_positive_gap l u _ _ _ _ hlu (hb _ _) (hs _ _) (hpos _ (hdom θ) ω e hω)).1
  refine ⟨Filter.Eventually.of_forall hn,?_⟩
  have signed : A.GFT = ∫ θ, A.gftIntegrand (φ θ) ∂typeMeasure I := by
    unfold Mechanism.GFT
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (b4MeasGft A).aestronglyMeasurable]
  rw [signed,integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hfrom)
    ((b4MeasGft A).comp hp.measurable).aestronglyMeasurable]
  exact ENNReal.ofReal_toReal_le.trans (lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hge θ))

end BilatMatch

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

theorem b4Interim (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (A : Mechanism J) (D : B ⊕ S → Set ℝ) (henv : A.IsNormalizedEnvelope D)
    (hmap : ∀ θ, bmMapProfile T.f T.g θ ∈ domainProfiles D) :
    (T.lift I J hI hF A).InterimIntegrable := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  constructor
  · intro i r
    let c := buyerEnvelopePay (D (.inl i)) (A.interimXB i) (T.f i r)
    let E := (fun θ : Profile B S => updateBuyer θ i r) ⁻¹' T.active
    have hm : MeasurableSet E := T.active_meas.preimage (bm_meas_updateB i r)
    apply ((integrable_const (μ := typeMeasure I) c).indicator hm).congr
    apply Filter.Eventually.of_forall
    intro θ
    change E.indicator (fun _ => c) θ = (T.lift I J hI hF A).pay (updateBuyer θ i r) (.inl i)
    by_cases ht : updateBuyer θ i r ∈ T.active
    · have hP := (henv _ (hmap (updateBuyer θ i r))).1 i
      rw [T.pay_eq hI hF A,if_pos ht,Set.indicator_of_mem (show θ ∈ E from ht),hP]
      simp [bmMapProfile,updateBuyer,c]
    · rw [T.pay_eq hI hF A,if_neg ht,Set.indicator_of_notMem (show θ ∉ E from ht)]
  · intro j r
    let c := sellerEnvelopePay (D (.inr j)) (A.interimXS j) (T.g j r)
    let E := (fun θ : Profile B S => updateSeller θ j r) ⁻¹' T.active
    have hm : MeasurableSet E := T.active_meas.preimage (bm_meas_updateS j r)
    apply ((integrable_const (μ := typeMeasure I) c).indicator hm).congr
    apply Filter.Eventually.of_forall
    intro θ
    change E.indicator (fun _ => c) θ = (T.lift I J hI hF A).pay (updateSeller θ j r) (.inr j)
    by_cases ht : updateSeller θ j r ∈ T.active
    · have hP := (henv _ (hmap (updateSeller θ j r))).2 j
      rw [T.pay_eq hI hF A,if_pos ht,Set.indicator_of_mem (show θ ∈ E from ht),hP]
      simp [bmMapProfile,updateSeller,c]
    · rw [T.pay_eq hI hF A,if_neg ht,Set.indicator_of_notMem (show θ ∉ E from ht)]

theorem b4PayLaw (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (A : Mechanism J) (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J))
    (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active) :
    (T.lift I J hI hF A).payLaw = A.payLaw := by
  classical
  unfold Mechanism.payLaw
  let φ := bmMapProfile T.f T.g
  have he : (T.lift I J hI hF A).pay =ᵐ[typeMeasure I] A.pay ∘ φ := by
    filter_upwards [hact] with θ ht
    funext z
    exact (T.pay_eq hI hF A θ z).trans (if_pos ht)
  rw [Measure.map_congr he, ← Measure.map_map (measurable_pi_lambda _ A.pay_meas) hp.measurable, hp.map_eq]

theorem b4Extension (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (full : Bool) (hI : I.IsValid) (hJ : J.IsValid)
    (hF : J.family = I.family) (A : Mechanism J) (henv : A.IsNormalizedEnvelope D)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (hpos : full = true → A.PosSurplusOn (domainProfiles D))
    (hp : MeasurePreserving (bmMapProfile (b4T l u hlu D hD full).f (b4T l u hlu D hD full).g) (typeMeasure I) (typeMeasure J))
    (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ (b4T l u hlu D hD full).active) :
    IsPaymentPreservingExtension D A ((b4T l u hlu D hD full).lift I J hI hF A) := by
  let T := b4T l u hlu D hD full
  have hm : ∀ θ, bmMapProfile T.f T.g θ ∈ domainProfiles D :=
    fun θ => ⟨fun i => ((b4BuyerRound l u hlu D hD i).2 (θ.1 i)).1,
            fun j => ((b4SellerRound l u hlu D hD j).2 (θ.2 j)).1⟩
  obtain ⟨hb,hr⟩ := b4LiftIC l u hlu D hD full hI hJ hF A henv hdom hic hir hpos hp hact
  exact ⟨b4Interim T hI hF A D henv hm,hb,hr,b4PayLaw T hI hF A hp hact,
    b4PosLift T hI hF l u hlu A D hm (fun i t => ((b4BuyerRound l u hlu D hD i).2 t).2)
       (fun j t => ((b4SellerRound l u hlu D hD j).2 t).2)⟩

end BilatMatch

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem b4_validJ (I : Market B S) (hI : I.IsValid) (G : B ⊕ S → Measure ℝ)
    (hG : ∀ z, IsProbabilityMeasure (G z)) : (I.withLaws G).IsValid :=
  ⟨hI.family_matching,hI.family_nonempty,hI.family_downward,
   fun i => hG (.inl i),fun j => hG (.inr j)⟩

theorem b4_domainJ (I : Market B S) (hI : I.IsValid) (G : B ⊕ S → Measure ℝ)
    (hG : ∀ z, IsProbabilityMeasure (G z)) (D : B ⊕ S → Set ℝ) (hGD : ∀ z, G z (D z)ᶜ = 0) :
    ∀ᵐ θ ∂typeMeasure (I.withLaws G), θ ∈ domainProfiles D := by
  apply bmDomain_ae _ (b4_validJ I hI G hG)
  rintro (i|j)
  · exact mem_ae_iff.mpr (hGD (.inl i))
  · exact mem_ae_iff.mpr (hGD (.inr j))

theorem b4_push (I : Market B S) (hI : I.IsValid) (l u : ℝ) (hlu : l ≤ u)
    (G : B ⊕ S → Measure ℝ) (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z)) (full : Bool)
    (hmap : ∀ z, G z = (I.law z).map (roundMap l u D z)) :
    let T := b4T l u hlu D hD full
    MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure (I.withLaws G)) := by
  let T := b4T l u hlu D hD full
  apply T.profile_preserving_laws hI
  · exact fun i => (hmap (.inl i)).symm
  · exact fun j => (hmap (.inr j)).symm

theorem b4_clause_ii (I : Market B S) (hI : I.IsValid) (l u : ℝ) (hlu : l ≤ u)
    (G : B ⊕ S → Measure ℝ) (hG : ∀ z, IsProbabilityMeasure (G z)) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hGD : ∀ z, G z (D z)ᶜ = 0)
    (A : Mechanism (I.withLaws G))
    (hmonoB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmonoS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j)))
    (henv : A.IsNormalizedEnvelope D)
    (hmap : ∀ z, G z = (I.law z).map (roundMap l u D z))
    (hpos : A.PosSurplusOn (domainProfiles D)) :
    ∃ A' : Mechanism I, IsPaymentPreservingExtension D A A' ∧
      (∀ᵐ θ ∂typeMeasure I, 0 ≤ A'.gftIntegrand θ) ∧
      ENNReal.ofReal A.GFT ≤ ∫⁻ θ, ENNReal.ofReal (A'.gftIntegrand θ) ∂typeMeasure I := by
  let J := I.withLaws G
  let T := b4T l u hlu D hD true
  have hF : J.family = I.family := rfl
  have hE : J.edges = I.edges := rfl
  have hp := b4_push I hI l u hlu G D hD true hmap
  have hact (θ : Profile B S) : θ ∈ T.active := ⟨fun _ => Or.inl rfl,fun _ => Or.inl rfl⟩
  have haux : ∀ z, (D z).Finite ∨ D z = Icc l u := fun z => (hD z).imp And.left id
  have hJ := b4_validJ I hI G hG
  have hdom := b4_domainJ I hI G hG D hGD
  obtain ⟨hic,hir⟩ := bm_normalized_ic_ir hJ l u hlu D haux hdom A henv hmonoB hmonoS
  refine ⟨T.lift I J hI hF A,b4Extension l u hlu D hD true hI hJ hF A henv hdom hic hir
      (fun _ => hpos) hp (Filter.Eventually.of_forall hact),?_⟩
  exact b4GainII T hI hF hE l u hlu A D (fun θ => ⟨
      fun i => ((b4BuyerRound l u hlu D hD i).2 (θ.1 i)).1,
      fun j => ((b4SellerRound l u hlu D hD j).2 (θ.2 j)).1⟩)
    (fun i t => ((b4BuyerRound l u hlu D hD i).2 t).2)
    (fun j t => ((b4SellerRound l u hlu D hD j).2 t).2) hp hact hpos
end BilatMatch

open MeasureTheory
namespace BilatMatch.ReportTranslation
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

private theorem edgeMeas (A : Mechanism I) (e : B × S) :
    Measurable (fun θ : Profile B S => (θ.1 e.1 - θ.2 e.2) * A.x e θ) :=
  (((measurable_pi_apply e.1).comp measurable_fst).sub
    ((measurable_pi_apply e.2).comp measurable_snd)).mul
    (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (A.alloc_meas e)).ennreal_toReal

private theorem gftIntegrable (A : Mechanism I)
    (h : (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ| ∂typeMeasure I) < ⊤) :
    Integrable A.gftIntegrand (typeMeasure I) := by
  classical
  unfold Mechanism.gftIntegrand
  simp_rw [tsum_fintype]
  apply integrable_finsetSum
  intro e _
  refine ⟨(edgeMeas A e).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs] using lt_of_le_of_lt (lintegral_mono
    (fun θ => ENNReal.le_tsum (f := fun e : I.edges => ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ|) e)) h

private theorem boundedGains (A : Mechanism I) (hI : I.IsValid)
    (hbnd : ∀ u, ∃ K : ℝ, (I.law u) (Set.Icc (-K) K)ᶜ = 0) :
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A.x e θ| ∂typeMeasure I) < ⊤ := by
  classical
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  simp_rw [tsum_fintype]
  rw [lintegral_finsetSum]
  · apply ENNReal.sum_lt_top.mpr
    intro e _
    let i := e.val.1
    let j := e.val.2
    obtain ⟨K, hK⟩ := hbnd (.inl i)
    obtain ⟨L, hL⟩ := hbnd (.inr j)
    have hb : ∀ᵐ t ∂I.buyerLaw i, t ∈ Set.Icc (-K) K := mem_ae_iff.mpr hK
    have hs : ∀ᵐ t ∂I.sellerLaw j, t ∈ Set.Icc (-L) L := mem_ae_iff.mpr hL
    have mb : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
      (measurePreserving_eval_infinitePi I.buyerLaw i).comp measurePreserving_fst
    have ms : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
      (measurePreserving_eval_infinitePi I.sellerLaw j).comp measurePreserving_snd
    apply lt_of_le_of_lt (b := ∫⁻ _ : Profile B S, ENNReal.ofReal (K+L) ∂typeMeasure I)
    · apply lintegral_mono_ae
      filter_upwards [mb.quasiMeasurePreserving.tendsto_ae hb, ms.quasiMeasurePreserving.tendsto_ae hs] with θ hb hs
      have hx : A.x e θ ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul, abs_of_nonneg (show 0 ≤ A.x e θ from ENNReal.toReal_nonneg)]
      apply (mul_le_of_le_one_right (abs_nonneg _) hx).trans
      apply abs_le.mpr
      have hb' : -K ≤ θ.1 i ∧ θ.1 i ≤ K := hb
      have hs' : -L ≤ θ.2 j ∧ θ.2 j ≤ L := hs
      change -(K+L) ≤ θ.1 i - θ.2 j ∧ θ.1 i - θ.2 j ≤ K+L
      exact ⟨by linarith [hb'.1,hs'.2], by linarith [hb'.2, hs'.1]⟩
    · simp
  · intro e _; exact (edgeMeas A e).abs.ennreal_ofReal

theorem integrable_gft_of_bounded (I : Market B S) (hI : I.IsValid) (A : Mechanism I)
    (hbnd : ∀ u, ∃ K : ℝ, (I.law u) (Set.Icc (-K) K)ᶜ = 0) :
    Integrable A.gftIntegrand (typeMeasure I) := gftIntegrable A (boundedGains A hI hbnd)

end BilatMatch.ReportTranslation

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem b4_bound_laws (I : Market B S) (l u : ℝ) (h : ∀ z, I.law z (Icc l u)ᶜ = 0) :
    ∀ z, ∃ K : ℝ, I.law z (Icc (-K) K)ᶜ = 0 := by
  intro z
  refine ⟨max (-l) u,measure_mono_null ?_ (h z)⟩
  apply compl_subset_compl.mpr
  exact Icc_subset_Icc (by linarith [le_max_left (-l) u]) (le_max_right _ _)

theorem b4_Jbounded (I : Market B S) (l u : ℝ) (hlu : l ≤ u) (G : B ⊕ S → Measure ℝ)
    (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z)) (hGD : ∀ z, G z (D z)ᶜ = 0) :
    ∀ z, (I.withLaws G).law z (Icc l u)ᶜ = 0 := by
  intro z
  have hh : G z (Icc l u)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (b4end hlu (hD z)).2.2) (hGD z)
  cases z <;> exact hh

theorem b4_in_box (I : Market B S) (hI : I.IsValid) (l u : ℝ) (h : ∀ z, I.law z (Icc l u)ᶜ = 0) :
    ∀ᵐ θ ∂typeMeasure I, (∀ i, θ.1 i ∈ Icc l u) ∧ ∀ j, θ.2 j ∈ Icc l u :=
  bm_joint_ae I hI _ _ (fun i => mem_ae_iff.mpr (h (.inl i))) (fun j => mem_ae_iff.mpr (h (.inr j)))

theorem b4_bounded_lift (I : Market B S) (hI : I.IsValid) (l u : ℝ) (hlu : l ≤ u)
    (G : B ⊕ S → Measure ℝ) (hG : ∀ z, IsProbabilityMeasure (G z)) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hGD : ∀ z, G z (D z)ᶜ = 0)
    (A : Mechanism (I.withLaws G))
    (hmonoB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmonoS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j)))
    (henv : A.IsNormalizedEnvelope D) (hbox : ∀ z, I.law z (Icc l u)ᶜ = 0)
    (hmap : ∀ z, G z = (I.law z).map (roundMap l u D z)) :
    let J := I.withLaws G
    let T := b4T l u hlu D hD false
    let A' := T.lift I J hI (show J.family = I.family from rfl) A
    IsPaymentPreservingExtension D A A' ∧ A.GFT ≤ A'.GFT := by
  classical
  let J := I.withLaws G
  let T := b4T l u hlu D hD false
  have hF : J.family = I.family := rfl
  have hE : J.edges = I.edges := rfl
  let A' := T.lift I J hI hF A
  have hp := b4_push I hI l u hlu G D hD false hmap
  have hboth := b4_in_box I hI l u hbox
  have hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active := hboth.mono (fun θ hθ =>
    ⟨fun i => Or.inr (hθ.1 i).1,fun j => Or.inr (hθ.2 j).2⟩)
  have haux : ∀ z, (D z).Finite ∨ D z = Icc l u := fun z => (hD z).imp And.left id
  have hJ := b4_validJ I hI G hG
  have hdom := b4_domainJ I hI G hG D hGD
  obtain ⟨hic,hir⟩ := bm_normalized_ic_ir hJ l u hlu D haux hdom A henv hmonoB hmonoS
  refine ⟨b4Extension l u hlu D hD false hI hJ hF A henv hdom hic hir (fun h => nomatch h) hp hact,?_⟩
  have hge : (fun θ => A.gftIntegrand (bmMapProfile T.f T.g θ)) ≤ᵐ[typeMeasure I] A'.gftIntegrand := by
    filter_upwards [hboth,hact] with θ hθ hθ'
    refine b4PointGain T hI hF hE A θ hθ' (fun e _ => ?_)
    have hb := ((b4BuyerRound l u hlu D hD e.1).2 (θ.1 e.1)).2
    have hs := ((b4SellerRound l u hlu D hD e.2).2 (θ.2 e.2)).2
    rw [show proj l u (θ.1 e.1) = θ.1 e.1 by simp [proj,min_eq_right (hθ.1 _).2,max_eq_right (hθ.1 _).1]] at hb
    rw [show proj l u (θ.2 e.2) = θ.2 e.2 by simp [proj,min_eq_right (hθ.2 _).2,max_eq_right (hθ.2 _).1]] at hs
    exact sub_le_sub hb hs
  have hi := ReportTranslation.integrable_gft_of_bounded I hI A' (b4_bound_laws I l u hbox)
  have hj := ReportTranslation.integrable_gft_of_bounded J hJ A
    (b4_bound_laws J l u (b4_Jbounded I l u hlu G D hD hGD))
  unfold Mechanism.GFT
  change (∫ θ, A.gftIntegrand θ ∂typeMeasure J) ≤ ∫ θ, A'.gftIntegrand θ ∂typeMeasure I
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (b4MeasGft A).aestronglyMeasurable]
  exact integral_mono_ae ((hp.integrable_comp hj.aestronglyMeasurable).mpr hj) hi hge

end BilatMatch

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I : Market B S}

theorem b4_card_le_R (I : Market B S) (M : Set (B × S)) (hm : M ∈ I.family) :
    M.ncard ≤ maxMatchSize I :=
  le_csSup ((I.family.toFinite.image Set.ncard).bddAbove) (Set.mem_image_of_mem _ hm)

/-- Expected number of traded edges cannot exceed the size of any largest feasible matching. -/
theorem b4_sum_x_le_R (I : Market B S) (A : Mechanism I) (θ : Profile B S) :
    ∑' e : I.edges, A.x e θ ≤ (maxMatchSize I : ℝ) := by
  classical
  let E (e : I.edges) : Set unitInterval := {ω | e.val ∈ A.alloc θ ω}
  have m (e : I.edges) : MeasurableSet (E e) :=
    (A.alloc_meas e).preimage (measurable_const.prodMk measurable_id)
  let v (e : I.edges) := (E e).indicator (1 : unitInterval → ℝ)
  have hi (e : I.edges) : Integrable (v e) := (integrable_const (1 : ℝ)).indicator (m e)
  have hx (e : I.edges) : A.x e.val θ = ∫ ω, v e ω := (integral_indicator_one (m e)).symm
  have hpoint (ω : unitInterval) : ∑ e : I.edges, v e ω ≤ maxMatchSize I := by
    let M := A.alloc θ ω
    let Q := Finset.univ.filter (fun e : I.edges => e.val ∈ M)
    have hc : Q.card ≤ M.toFinset.card := Finset.card_le_card_of_injOn Subtype.val
      (fun e he => Set.mem_toFinset.mpr (Finset.mem_filter.mp he).2) Subtype.val_injective.injOn
    have hR := (b4_card_le_R I M (A.alloc_mem θ ω))
    rw [Set.ncard_eq_toFinset_card'] at hR
    have heq : ∑ e : I.edges, v e ω = (Q.card : ℝ) := by
      unfold v
      simp only [Set.indicator_apply,Pi.one_apply]
      exact Finset.sum_boole (fun e : I.edges => e.val ∈ M) Finset.univ
    rw [heq]
    exact_mod_cast hc.trans hR
  simp only [tsum_fintype,hx]
  rw [← integral_finsetSum Finset.univ (fun e _ => hi e)]
  exact (integral_mono (integrable_finsetSum _ (fun e _ => hi e)) (integrable_const (maxMatchSize I : ℝ)) hpoint).trans_eq
    (by simp)

theorem b4_seller_fixed (I : Market B S) (hI : I.IsValid) (l u : ℝ) (hlu : l ≤ u)
    (D : B ⊕ S → Set ℝ) (hD : ∀ z, bm4Domain l u (D z))
    (hbox : ∀ z, (I.law z) (Icc l u)ᶜ = 0) (j : S)
    (hlaw : (I.sellerLaw j).map (roundMap l u D (.inr j)) = I.sellerLaw j) :
    roundMap l u D (.inr j) =ᵐ[I.sellerLaw j] id := by
  let μ := I.sellerLaw j
  let f := roundMap l u D (.inr j)
  let : IsProbabilityMeasure μ := hI.sellerLaw_prob j
  have hmem : ∀ᵐ t ∂μ, t ∈ Icc l u := mem_ae_iff.mpr (hbox (.inr j))
  have hm : Measurable f := (b4SellerRound l u hlu D hD j).1
  have hp : MeasurePreserving f μ μ := ⟨hm,hlaw⟩
  have hi : Integrable id μ := by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable (max (-l) u)
    filter_upwards [hmem] with t ht
    change |t| ≤ max (-l) u
    exact abs_le.mpr ⟨(by linarith [le_max_left (-l) u, ht.1]),ht.2.trans (le_max_right _ _)⟩
  have hf : Integrable f μ := (hp.integrable_comp measurable_id.aestronglyMeasurable).mpr hi
  have hle : id ≤ᵐ[μ] f := by
    filter_upwards [hmem] with t ht
    simpa [f,proj,min_eq_right ht.2,max_eq_right ht.1] using ((b4SellerRound l u hlu D hD j).2 t).2
  apply Filter.EventuallyEq.symm ((integral_eq_iff_of_ae_le hi hf hle).mp ?_)
  calc
    ∫ t, id t ∂μ = ∫ t, id t ∂μ.map f := by rw [hp.map_eq]
    _ = _ := integral_map hm.aemeasurable measurable_id.aestronglyMeasurable

theorem b4_mesh_loss (l u : ℝ) (hlu : l ≤ u) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmesh : ∀ i, (D (.inl i)).Finite → ∀ d ∈ D (.inl i), d < u → succIn (D (.inl i)) d - d ≤ δ)
    (i : B) (t : ℝ) (ht : t ∈ Icc l u) :
    t - roundMap l u D (.inl i) t ≤ δ := by
  classical
  have he := b4end hlu (hD (.inl i))
  have hproj : proj l u t = t := by simp [proj,min_eq_right ht.2,max_eq_right ht.1]
  by_cases hf : (D (.inl i)).Finite
  · let d := floorTo (D (.inl i)) t
    let G := hf.toFinset
    have deq : D (.inl i) = (G : Set ℝ) := hf.coe_toFinset.symm
    have hd : d ∈ D (.inl i) := by
      change floorTo (D (.inl i)) t ∈ _
      rw [deq]
      exact bm_floor_grid G t ⟨l,hf.mem_toFinset.mpr he.1,ht.1⟩
    change t - (if (D (.inl i)).Finite then floorTo (D (.inl i)) (proj l u t) else proj l u t) ≤ δ
    rw [if_pos hf,hproj]
    change t-d ≤ δ
    rcases (he.2.2 hd).2.lt_or_eq with hdu|hdu
    · let Q := G.filter (d < ·)
      have hp : Q.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr he.2.1,hdu⟩⟩
      let z := Q.min' hp
      have hz := Finset.mem_filter.mp (Finset.min'_mem Q hp)
      have hsuc : succIn (D (.inl i)) d = z := IsLeast.csInf_eq ⟨⟨hf.mem_toFinset.mp hz.1,hz.2⟩,
        fun k hk => Q.min'_le k (Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hk.1,hk.2⟩)⟩
      have htz : t ≤ z := by
        by_contra! hzt
        have hzd : z ≤ d := le_csSup ⟨t, fun _ hx => hx.2⟩ ⟨hf.mem_toFinset.mp hz.1,hzt.le⟩
        exact hz.2.not_ge hzd
      have hh := hmesh i hf d hd hdu
      rw [hsuc] at hh
      linarith
    · linarith [ht.2]
  · simpa [roundMap,hf,hproj] using hδ
end BilatMatch

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {I J : Market B S}

private noncomputable def b4Score (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

private theorem b4ScoreMeas (I : Market B S) : Measurable (b4Score I) := by
  classical
  unfold b4Score
  refine Measurable.iSup fun M => Measurable.iSup fun _ => Measurable.tsum fun e => ?_
  exact (((measurable_pi_apply e.val.1).comp measurable_fst).sub
    ((measurable_pi_apply e.val.2).comp measurable_snd)).ennreal_ofReal

private theorem b4ScoreDelta (I : Market B S) (v w : Profile B S) (δ : ℝ)
    (h : ∀ e : B × S, v.1 e.1-v.2 e.2 ≤ (w.1 e.1-w.2 e.2) + δ) :
    b4Score I v ≤ b4Score I w + maxMatchSize I • ENNReal.ofReal δ := by
  classical
  refine iSup₂_le fun M hM => ?_
  let f (e : M) := ENNReal.ofReal (v.1 e.val.1-v.2 e.val.2)
  let g (e : M) := ENNReal.ofReal (w.1 e.val.1-w.2 e.val.2)
  have he (e : M) : f e ≤ g e + ENNReal.ofReal δ := (ENNReal.ofReal_le_ofReal (h e)).trans ENNReal.ofReal_add_le
  change (∑' e, f e) ≤ _
  calc
    _ ≤ ∑ e, (g e + ENNReal.ofReal δ) := by rw [tsum_fintype]; exact Finset.sum_le_sum (fun e _ => he e)
    _ = (∑' e, g e) + Fintype.card M • ENNReal.ofReal δ := by simp [tsum_fintype,Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (le_iSup₂_of_le M hM le_rfl) (nsmul_le_nsmul_left zero_le (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact b4_card_le_R I M hM))

theorem b4FB (I : Market B S) (hI : I.IsValid) (G : B ⊕ S → Measure ℝ) (T : ReportTranslation B S)
    (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure (I.withLaws G)))
    (δ : ℝ)
    (hh : ∀ᵐ θ ∂typeMeasure I, (∀ i, T.f i (θ.1 i) ≤ θ.1 i ∧ θ.1 i - T.f i (θ.1 i) ≤ δ) ∧
      ∀ j, T.g j (θ.2 j) = θ.2 j) :
    FB I ≤ FB (I.withLaws G) + ENNReal.ofReal (maxMatchSize I * δ) ∧ FB (I.withLaws G) ≤ FB I := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  let φ := bmMapProfile T.f T.g
  have hf : FB (I.withLaws G) = ∫⁻ θ, b4Score I (φ θ) ∂typeMeasure I := (hp.lintegral_comp (b4ScoreMeas I)).symm
  rw [hf]
  change (∫⁻ θ, b4Score I θ ∂typeMeasure I) ≤ _ ∧ _ ≤ ∫⁻ θ, b4Score I θ ∂typeMeasure I
  constructor
  · calc
      _ ≤ ∫⁻ θ, b4Score I (φ θ) + maxMatchSize I • ENNReal.ofReal δ ∂typeMeasure I := by
        apply lintegral_mono_ae
        filter_upwards [hh] with θ ⟨hb,hs⟩
        apply b4ScoreDelta
        intro e
        change θ.1 e.1 - θ.2 e.2 ≤ (T.f e.1 (θ.1 e.1) - T.g e.2 (θ.2 e.2)) + δ
        rw [hs]
        linarith [(hb e.1).2]
      _ = _ := by
        rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ maxMatchSize I)]
        simp
  · apply lintegral_mono_ae
    filter_upwards [hh] with θ ⟨hb,hs⟩
    have h := b4ScoreDelta I (φ θ) θ 0 (fun e => by
      change T.f e.1 (θ.1 e.1) - T.g e.2 (θ.2 e.2) ≤ θ.1 e.1 - θ.2 e.2 + 0
      rw [hs,add_zero]
      exact sub_le_sub_right (hb e.1).1 _)
    simpa using h

theorem b4GftDelta (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (hE : J.edges = I.edges) (A : Mechanism J) (δ : ℝ) (hδ : 0 ≤ δ)
    (θ : Profile B S) (ht : θ ∈ T.active)
    (hb : ∀ i, θ.1 i - T.f i (θ.1 i) ≤ δ) (hs : ∀ j, T.g j (θ.2 j) = θ.2 j) :
    (T.lift I J hI hF A).gftIntegrand θ ≤ A.gftIntegrand (bmMapProfile T.f T.g θ) +
      (maxMatchSize I : ℝ) * δ := by
  classical
  let A' := T.lift I J hI hF A
  let φ := bmMapProfile T.f T.g
  let g (e : I.edges) := ((φ θ).1 e.val.1 - (φ θ).2 e.val.2) * A.x e.val (φ θ)
  have htot := b4_sum_x_le_R I A' θ
  rw [tsum_fintype] at htot
  change (∑' e : I.edges, (θ.1 e.val.1-θ.2 e.val.2) * A'.x e θ) ≤
    (∑' e : J.edges, ((φ θ).1 e.val.1 - (φ θ).2 e.val.2) * A.x e (φ θ)) + _
  rw [hE]
  simp only [tsum_fintype]
  calc
    _ ≤ ∑ e : I.edges, (g e + δ * A'.x e θ) := by
      apply Finset.sum_le_sum
      intro e _
      have hx : A'.x e θ = A.x e (φ θ) := (T.x_eq hI hF A θ e).trans (if_pos ht)
      have hn : 0 ≤ A'.x e θ := ENNReal.toReal_nonneg
      have hw : (θ.1 e.val.1 - θ.2 e.val.2) ≤ ((φ θ).1 e.val.1 - (φ θ).2 e.val.2) + δ := by
        change _ ≤ T.f _ (θ.1 _) - T.g _ (θ.2 _) + δ
        rw [hs]
        linarith [hb e.val.1]
      dsimp only [g]
      rw [← hx]
      simpa only [add_mul] using mul_le_mul_of_nonneg_right hw hn
    _ = (∑ e : I.edges, g e) + δ * ∑ e : I.edges, A'.x e θ := by rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left htot hδ).trans_eq (mul_comm _ _))
end BilatMatch

open MeasureTheory Set
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

private theorem b4Rev_payLaw {I : Market B S} (A : Mechanism I) :
    A.Rev = ∫ p, ∑' z : B ⊕ S, p z ∂A.payLaw := by
  unfold Mechanism.Rev Mechanism.payLaw
  symm
  exact integral_map (measurable_pi_lambda _ A.pay_meas).aemeasurable
    (Measurable.tsum (fun z : B ⊕ S => measurable_pi_apply z)).aestronglyMeasurable

theorem b4_clause_iii (I : Market B S) (hI : I.IsValid) (l u : ℝ) (hlu : l ≤ u)
    (G : B ⊕ S → Measure ℝ) (hG : ∀ z, IsProbabilityMeasure (G z)) (D : B ⊕ S → Set ℝ)
    (hD : ∀ z, bm4Domain l u (D z)) (hGD : ∀ z, G z (D z)ᶜ = 0)
    (A : Mechanism (I.withLaws G))
    (hmonoB : ∀ i, MonotoneOn (A.interimXB i) (D (.inl i)))
    (hmonoS : ∀ j, AntitoneOn (A.interimXS j) (D (.inr j)))
    (henv : A.IsNormalizedEnvelope D) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbox : ∀ z, I.law z (Icc l u)ᶜ = 0)
    (hmap : ∀ z, G z = (I.law z).map (roundMap l u D z))
    (hS : ∀ j, G (Sum.inr j) = I.sellerLaw j)
    (hmesh : ∀ i, (D (.inl i)).Finite → ∀ d ∈ D (.inl i), d < u → succIn (D (.inl i)) d - d ≤ δ) :
    (∃ A' : Mechanism I, IsPaymentPreservingExtension D A A' ∧ A'.Rev = A.Rev ∧
      0 ≤ A'.GFT-A.GFT ∧ A'.GFT-A.GFT ≤ maxMatchSize I * δ) ∧
    FB I ≤ FB (I.withLaws G) + ENNReal.ofReal (maxMatchSize I * δ) ∧ FB (I.withLaws G) ≤ FB I := by
  classical
  let J := I.withLaws G
  let T := b4T l u hlu D hD false
  have hF : J.family = I.family := rfl
  have hE : J.edges = I.edges := rfl
  let A' := T.lift I J hI hF A
  let φ := bmMapProfile T.f T.g
  let C : ℝ := maxMatchSize I * δ
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  let : IsProbabilityMeasure (typeMeasure I) := by unfold typeMeasure; infer_instance
  have hp := b4_push I hI l u hlu G D hD false hmap
  have hboth := b4_in_box I hI l u hbox
  have hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active := hboth.mono (fun θ hθ =>
    ⟨fun i => Or.inr (hθ.1 i).1,fun j => Or.inr (hθ.2 j).2⟩)
  have hcoord : ∀ᵐ θ ∂typeMeasure I, (∀ i, T.f i (θ.1 i) ≤ θ.1 i ∧ θ.1 i - T.f i (θ.1 i) ≤ δ) ∧
      ∀ j, T.g j (θ.2 j) = θ.2 j := by
    apply bm_joint_ae I hI (fun i t => T.f i t ≤ t ∧ t - T.f i t ≤ δ) (fun j t => T.g j t = t)
    · intro i
      have hb : ∀ᵐ t ∂I.buyerLaw i, t ∈ Icc l u := mem_ae_iff.mpr (hbox (.inl i))
      filter_upwards [hb] with t ht
      refine ⟨?_,b4_mesh_loss l u hlu D hD δ hδ hmesh i t ht⟩
      simpa [T,b4T,proj,min_eq_right ht.2,max_eq_right ht.1] using ((b4BuyerRound l u hlu D hD i).2 t).2
    · intro j
      exact b4_seller_fixed I hI l u hlu D hD hbox j ((hmap (.inr j)).symm.trans (hS j))
  obtain ⟨hext,hg₀⟩ := b4_bounded_lift I hI l u hlu G hG D hD hGD A hmonoB hmonoS henv hbox hmap
  have hr : A'.Rev = A.Rev := by
    rw [b4Rev_payLaw A',b4Rev_payLaw A]
    rw [show A'.payLaw = A.payLaw from hext.2.2.2.1]
  refine ⟨⟨A',hext,hr,sub_nonneg.mpr hg₀,?_⟩, b4FB I hI G T hp δ hcoord⟩
  have hi := ReportTranslation.integrable_gft_of_bounded I hI A' (b4_bound_laws I l u hbox)
  have hj := ReportTranslation.integrable_gft_of_bounded J (b4_validJ I hI G hG) A
    (b4_bound_laws J l u (b4_Jbounded I l u hlu G D hD hGD))
  have hj' : Integrable (fun θ => A.gftIntegrand (φ θ)) (typeMeasure I) :=
    (hp.integrable_comp hj.aestronglyMeasurable).mpr hj
  have hgft : ∫ θ, A.gftIntegrand (φ θ) ∂typeMeasure I = A.GFT := by
    unfold Mechanism.GFT
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable (b4MeasGft A).aestronglyMeasurable]
  have hg : A'.gftIntegrand ≤ᵐ[typeMeasure I] (fun θ => A.gftIntegrand (φ θ) + C) := by
    filter_upwards [hact, hcoord] with θ ht hθ
    exact b4GftDelta T hI hF hE A δ hδ θ ht (fun i => (hθ.1 i).2) hθ.2
  have hh := integral_mono_ae hi (hj'.add (integrable_const C)) hg
  change (∫ θ, A'.gftIntegrand θ ∂typeMeasure I) ≤ ∫ θ, A.gftIntegrand (φ θ) + C ∂typeMeasure I at hh
  rw [integral_add hj' (integrable_const C)] at hh
  rw [hgft,show (∫ _ : Profile B S, C ∂typeMeasure I) = C by simp] at hh
  exact sub_le_iff_le_add'.mpr hh

end BilatMatch

open MeasureTheory BilatMatch

theorem solution {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (L U : ℝ) (hLU : L ≤ U) (G : B ⊕ S → Measure ℝ) (hG : ∀ u, IsProbabilityMeasure (G u))
    (D : B ⊕ S → Set ℝ)
    (hD : ∀ u, ((D u).Finite ∧ L ∈ D u ∧ U ∈ D u ∧ D u ⊆ Set.Icc L U) ∨ D u = Set.Icc L U)
    (hGD : ∀ u, G u (D u)ᶜ = 0) (A : Mechanism (I.withLaws G))
    (hmonoB : ∀ i, MonotoneOn (A.interimXB i) (D (Sum.inl i)))
    (hmonoS : ∀ j, AntitoneOn (A.interimXS j) (D (Sum.inr j)))
    (henv : A.IsNormalizedEnvelope D) :
    ((∀ u, I.law u (Set.Icc L U)ᶜ = 0) → (∀ u, G u = (I.law u).map (roundMap L U D u)) →
      ∃ A' : Mechanism I, IsPaymentPreservingExtension D A A' ∧ A.GFT ≤ A'.GFT) ∧
    ((∀ u, G u = (I.law u).map (roundMap L U D u)) → A.PosSurplusOn (domainProfiles D) →
      ∃ A' : Mechanism I, IsPaymentPreservingExtension D A A' ∧
        (∀ᵐ θ ∂typeMeasure I, 0 ≤ A'.gftIntegrand θ) ∧
        ENNReal.ofReal A.GFT ≤ ∫⁻ θ, ENNReal.ofReal (A'.gftIntegrand θ) ∂typeMeasure I) ∧
    (∀ δ : ℝ, 0 ≤ δ → (∀ u, I.law u (Set.Icc L U)ᶜ = 0) →
      (∀ u, G u = (I.law u).map (roundMap L U D u)) → (∀ j, G (Sum.inr j) = I.sellerLaw j) →
      (∀ i, (D (Sum.inl i)).Finite → ∀ d ∈ D (Sum.inl i), d < U →
        succIn (D (Sum.inl i)) d - d ≤ δ) →
      (∃ A' : Mechanism I, IsPaymentPreservingExtension D A A' ∧ A'.Rev = A.Rev ∧
        0 ≤ A'.GFT - A.GFT ∧ A'.GFT - A.GFT ≤ maxMatchSize I * δ) ∧
      FB I ≤ FB (I.withLaws G) + ENNReal.ofReal (maxMatchSize I * δ) ∧
      FB (I.withLaws G) ≤ FB I) := by
  constructor
  · intro hbox hmap
    exact ⟨_, b4_bounded_lift I hI L U hLU G hG D hD hGD A hmonoB hmonoS henv hbox hmap⟩
  constructor
  · exact b4_clause_ii I hI L U hLU G hG D hD hGD A hmonoB hmonoS henv
  · exact b4_clause_iii I hI L U hLU G hG D hD hGD A hmonoB hmonoS henv
