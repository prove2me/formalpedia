-- Prove2me | solution 1 for BilatMatch.Supplement.buyerGrid_extension
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T13:34:12.200989+00:00
-- url     : https://prove2.me/submissions/ff46bdca-60c2-4f01-ac3b-31cd90b31c74

import Definitions.hex_e7.hex_6e.Def_BilatMatch_Supplement_IsGridApprox
import Definitions.hex_8f.hex_3f.Def_BilatMatch_bilateral
import Definitions.hex_1d.hex_5c.Def_BilatMatch_priorClasses
import Definitions.hex_0e.hex_68.Def_BilatMatch_Market
import Definitions.hex_e6.hex_e8.Def_BilatMatch_Mechanism
import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_c1.hex_de.Def_BilatMatch_submarket
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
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

theorem bm_floor_finiteSupport (G : Finset ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ t ∂μ, ∃ g ∈ G, g ≤ t) : IsFiniteSupport (μ.map (floorTo (G : Set ℝ))) := by
  have hm := bm_meas_floor G
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable,G,?_⟩
  rw [Measure.map_apply hm G.finite_toSet.measurableSet.compl]
  exact mem_ae_iff.mp (h.mono fun t ht => bm_floor_grid G t ht)

end BilatMatch

open MeasureTheory
open scoped ENNReal
namespace BilatMatch

theorem bm_atoms_subset {μ : Measure ℝ} {D : Set ℝ} (hD : μ Dᶜ = 0) :
    atoms μ ⊆ D := by
  intro x hx
  by_contra h
  exact hx.ne' (measure_mono_null (Set.singleton_subset_iff.mpr h) hD)

theorem bm_finite_atoms {μ : Measure ℝ} (hμ : IsFiniteSupport μ) :
    (atoms μ).Finite ∧ (∀ᵐ t ∂μ, t ∈ atoms μ) := by
  classical
  obtain ⟨hprob,s,hs⟩ := hμ
  refine ⟨s.finite_toSet.subset (bm_atoms_subset hs), ?_⟩
  have ha (x : s) : ∀ᵐ t ∂μ, t = x.val → x.val ∈ atoms μ := by
    by_cases h : μ {x.val} = 0
    · have hne : ∀ᵐ t ∂μ, t ≠ x.val := by simpa [ae_iff] using h
      exact hne.mono fun _ ht h' => (ht h').elim
    · exact ae_of_all _ (fun _ _ => pos_of_ne_zero h)
  filter_upwards [mem_ae_iff.mpr hs, ae_all_iff.mpr ha] with t ht hall
  exact hall ⟨t,ht⟩ rfl

theorem bm_not_regular_finite {μ : Measure ℝ} (hμ : IsFiniteSupport μ) {l u : ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw μ l u f) : False := by
  obtain ⟨_,s,hs⟩ := hμ
  obtain ⟨hlu,hf,_,hpos,hμeq⟩ := hr
  rw [hμeq, Measure.add_apply] at hs
  let ν := (volume : Measure ℝ).restrict (Set.Ioo l u)
  have hnull : (ν.withDensity (fun t => ENNReal.ofReal (f t))) (s : Set ℝ)ᶜ = 0 := (add_eq_zero.mp hs).2
  have hsae := (ae_withDensity_iff hf.ennreal_ofReal).mp (mem_ae_iff.mpr hnull)
  have hseq : ν (s : Set ℝ) = 0 := by
    rw [Measure.restrict_apply s.finite_toSet.measurableSet]
    exact measure_mono_null Set.inter_subset_left (s.finite_toSet.countable.measure_zero volume)
  have hns : ∀ᵐ t ∂ν, t ∉ s := by
    exact (show (s : Set ℝ)ᶜ ∈ ae ν from mem_ae_iff.mpr (by simpa using hseq))
  have hv : ν ≠ 0 := by
    dsimp only [ν]
    rw [Ne, Measure.restrict_eq_zero]
    simp [Real.volume_Ioo, hlu]
  have : NeZero ν := ⟨hv⟩
  have hfalse : ∀ᵐ _ ∂ν, False := by
    filter_upwards [hsae,hpos,hns] with t hx hp hn
    exact hn (hx (ENNReal.ofReal_pos.mpr hp).ne')
  exact hfalse.exists.elim fun _ hf => hf

theorem bm_buyer_atoms_domain {μ : Measure ℝ} {D : Set ℝ}
    (hμ : IsFiniteSupport μ) (hD : IsNaturalDomain μ D) : D = atoms μ := by
  rcases hD with ⟨_,hd⟩ | ⟨_,_,_,hr,_⟩
  · exact hd
  · exact (bm_not_regular_finite hμ hr).elim

theorem bm_interval_ae {μ : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw μ l u f) : ∀ᵐ t ∂μ, t ∈ Set.Icc l u := by
  obtain ⟨hlu,_,_,_,heq⟩ := hr
  rw [heq, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hlu.le]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2.le⟩)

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

open Classical in
/-- A translated one-agent menu, including the opt-out outcome with zero utility. -/
structure ReportRule (μ : Measure ℝ) (truth : ℝ → ℝ) (util : ℝ → ℝ → ℝ) where
  map : ℝ → ℝ
  active : Set ℝ
  map_meas : Measurable map
  active_meas : MeasurableSet active
  ae_active : ∀ᵐ t ∂μ, t ∈ active
  ae_map : map =ᵐ[μ] truth
  ic : ∀ t r, (if r ∈ active then util t (map r) else 0) ≤
    if t ∈ active then util t (map t) else 0
  ir : ∀ t, 0 ≤ if t ∈ active then util t (map t) else 0

end BilatMatch

namespace BilatMatch
open Classical in
noncomputable def makeRule {μ : Measure ℝ} {truth : ℝ → ℝ} {util : ℝ → ℝ → ℝ}
    (f : ℝ → ℝ) (P D : Set ℝ) (mf : Measurable f) (mP : MeasurableSet P)
    (pa : ∀ᵐ t ∂μ, t ∈ P) (fa : f =ᵐ[μ] truth) (hd : ∀ t ∈ P, f t ∈ D)
    (hu : ∀ t, (t ∈ P → 0 ≤ util t (f t) ∧ ∀ r ∈ D, util t r ≤ util t (f t)) ∧
      (t ∉ P → ∀ r ∈ D, util t r ≤ 0)) : ReportRule μ truth util where
  map := f
  active := P
  map_meas := mf
  active_meas := mP
  ae_active := pa
  ae_map := fa
  ic := by
    intro t r
    by_cases ht : t ∈ P <;> by_cases hr : r ∈ P
    · exact (if_pos hr).trans_le <| ((hu t).1 ht).2 _ (hd r hr) |>.trans_eq (if_pos ht).symm
    · simpa only [if_neg hr, if_pos ht] using ((hu t).1 ht).1
    · simpa only [if_pos hr, if_neg ht] using (hu t).2 ht _ (hd r hr)
    · simp [ht,hr]
  ir := by
    intro t
    by_cases ht : t ∈ P
    · simpa only [if_pos ht] using ((hu t).1 ht).1
    · simp [ht]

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
variable {B S : Type*} {J : Market B S}

/-- On an interval, a seller below its lower endpoint uses the endpoint and one above its
upper endpoint opts out. On the interval the original incentive constraints apply. -/
theorem bm_interval_response (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D) (A : Mechanism J)
    (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D) (hir : A.IsIIROn D)
    (j : S) (l u : ℝ) (hlu : l < u) (he : D (.inr j) = Set.Icc l u) (t : ℝ) :
    (t ≤ u → 0 ≤ A.utilS j t (proj l u t) ∧
      ∀ r ∈ Set.Icc l u, A.utilS j t r ≤ A.utilS j t (proj l u t)) ∧
    (u < t → ∀ r ∈ Set.Icc l u, A.utilS j t r ≤ 0) := by
  have hl : l ∈ D (.inr j) := he ▸ left_mem_Icc.mpr hlu.le
  have hu : u ∈ D (.inr j) := he ▸ right_mem_Icc.mpr hlu.le
  constructor
  · intro htu
    by_cases hlt : l ≤ t
    · have ht : t ∈ D (.inr j) := he ▸ (show t ∈ Set.Icc l u from ⟨hlt,htu⟩)
      rw [show proj l u t = t by simp [proj,min_eq_right htu,max_eq_right hlt]]
      exact ⟨hir.2 j t ht,fun r hr => hic.2 j t ht r (he ▸ hr)⟩
    · have htl := le_of_not_ge hlt
      rw [show proj l u t = l by simp [proj,min_eq_right htu,max_eq_left htl]]
      constructor
      · have ha := hir.2 j l hl
        have hb := mul_nonneg (sub_nonneg.mpr htl) (bm_interimXS_nonneg A j l)
        unfold Mechanism.utilS at *
        nlinarith only [ha,hb]
      · intro r hr
        have ha := hic.2 j l hl r (he ▸ hr)
        have hb := mul_nonneg (sub_nonneg.mpr htl) (sub_nonneg.mpr ((bm_ic_antiS A D hic j) hl (he ▸ hr) hr.1))
        unfold Mechanism.utilS at *
        nlinarith only [ha,hb]
  · intro hut r hr
    have hn : ¬ (Icc l u).Finite := (Set.Icc_infinite hlu).not_finite
    have hz : A.utilS j u u = 0 := by
      rw [Mechanism.utilS,bm_intpayS hJ D hdom A henv j u hu,he]
      simp [sellerEnvelopePay,sellerRent, hn, csSup_Icc hlu.le]
    have ha := hic.2 j u hu r (he ▸ hr)
    rw [hz] at ha
    have hb := mul_nonneg (sub_nonneg.mpr hut.le) (bm_interimXS_nonneg A j r)
    unfold Mechanism.utilS at *
    nlinarith only [ha,hb]
end BilatMatch

open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S] {J : Market B S}

theorem bm_finite_buyer_rule (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D)
    (hir : A.IsIIROn D) (i : B) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (G : Finset ℝ) (hc : ∀ᵐ t ∂μ, ∃ g ∈ G, g ≤ t)
    (he : J.buyerLaw i = μ.map (floorTo (G : Set ℝ)))
    (hD : IsNaturalDomain (J.buyerLaw i) (D (.inl i))) :
    Nonempty (ReportRule μ (floorTo (G : Set ℝ)) (A.utilB i)) := by
  classical
  have hμ : IsFiniteSupport (J.buyerLaw i) := he ▸ bm_floor_finiteSupport G μ hc
  have hD' := bm_buyer_atoms_domain hμ hD
  obtain ⟨hfin,ha⟩ := bm_finite_atoms hμ
  let K := hfin.toFinset
  have hKD : (K : Set ℝ) = atoms (J.buyerLaw i) := hfin.coe_toFinset
  have hm : Measurable (floorTo (G : Set ℝ)) := bm_meas_floor G
  have hGK : ∀ᵐ t ∂μ, floorTo (G : Set ℝ) t ∈ K := by
    apply ae_of_ae_map hm.aemeasurable
    rwa [← he, show (fun t => t ∈ K) = (fun t => t ∈ atoms (J.buyerLaw i)) from by ext; exact Set.ext_iff.mp hKD _]
  have hs : (K : Set ℝ) ⊆ (G : Set ℝ) := by
    rw [hKD]
    apply bm_atoms_subset
    rw [he,Measure.map_apply hm G.finite_toSet.measurableSet.compl]
    exact mem_ae_iff.mp (hc.mono fun t ht => bm_floor_grid G t ht)
  let P := {t : ℝ | ∃ d ∈ K, d ≤ t}
  have hP : MeasurableSet P := by
    have heq : P = ⋃ d : K, Set.Ici (d : ℝ) := by
      ext t
      simp [P]
    rw [heq]
    exact MeasurableSet.iUnion (fun d : K => measurableSet_Ici (a := (d : ℝ)))
  have hKact : ∀ᵐ t ∂μ, t ∈ P := by
    filter_upwards [hc,hGK] with t h hg
    exact ⟨_,hg,bm_floor_le G t h⟩
  have hkeq : floorTo (K : Set ℝ) =ᵐ[μ] floorTo (G : Set ℝ) := by
    filter_upwards [hc,hGK] with t ht hk
    apply IsGreatest.csSup_eq
    exact ⟨⟨hk,bm_floor_le G t ht⟩, fun z hz => le_csSup ⟨t,fun _ h => h.2⟩ ⟨hs hz.1,hz.2⟩⟩
  exact ⟨makeRule _ P (K : Set ℝ) (bm_meas_floor K) hP hKact hkeq
    (bm_floor_grid K) (bm_buyer_response hJ D hdom A henv hic hir i K (hD'.trans hKD.symm))⟩

private theorem bm_ceil_grid (G : Finset ℝ) (t : ℝ) (ht : ∃ d ∈ G, t ≤ d) :
    ceilTo (G : Set ℝ) t ∈ G := by
  classical
  let K := G.filter (t ≤ ·)
  have hK : K.Nonempty := by simpa [K,Finset.Nonempty,and_assoc] using ht
  have hmin := K.min'_mem hK
  have heq : ceilTo (G : Set ℝ) t = K.min' hK := by
    apply IsLeast.csInf_eq
    exact ⟨Finset.mem_filter.mp hmin,fun _ hx => Finset.min'_le K _ (Finset.mem_filter.mpr hx)⟩
  rw [heq]
  exact (Finset.mem_filter.mp hmin).1

theorem bm_natural_seller_rule (hJ : J.IsValid) (D : B ⊕ S → Set ℝ)
    (hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D)
    (A : Mechanism J) (henv : A.IsNormalizedEnvelope D) (hic : A.IsBICOn D)
    (hir : A.IsIIROn D) (j : S) (hD : IsNaturalDomain (J.sellerLaw j) (D (.inr j))) :
    Nonempty (ReportRule (J.sellerLaw j) id (A.utilS j)) := by
  classical
  rcases hD with ⟨hμ, he⟩ | ⟨l,u,f,hr,he⟩
  · obtain ⟨hfin,ha⟩ := bm_finite_atoms hμ
    let K := hfin.toFinset
    have heK : (K : Set ℝ) = atoms (J.sellerLaw j) := hfin.coe_toFinset
    have hak : ∀ᵐ t ∂J.sellerLaw j, t ∈ K := by simpa [K] using ha
    let Q := {t : ℝ | ∃ d ∈ K, t ≤ d}
    have hQ : MeasurableSet Q := by
      have heq : Q = ⋃ d : K, Set.Iic (d : ℝ) := by
        ext t
        simp [Q]
      rw [heq]
      exact MeasurableSet.iUnion (fun d : K => measurableSet_Iic (a := (d : ℝ)))
    have hkae : ceilTo (K : Set ℝ) =ᵐ[J.sellerLaw j] id := by
      filter_upwards [hak] with t ht
      exact IsLeast.csInf_eq ⟨⟨ht,le_rfl⟩,fun _ h => h.2⟩
    exact ⟨makeRule _ Q (K : Set ℝ) (bm_meas_ceil K) hQ
      (hak.mono fun t ht => ⟨t,ht,le_rfl⟩) hkae (bm_ceil_grid K)
      (bm_seller_response hJ D hdom A henv hic hir j K (he.trans heK.symm))⟩
  · have ha := bm_interval_ae hr
    have hm : Measurable (proj l u) := by unfold proj; fun_prop
    have heq : proj l u =ᵐ[J.sellerLaw j] id :=
      ha.mono fun t ht => by simp [proj, min_eq_right ht.2, max_eq_right ht.1]
    refine ⟨makeRule (proj l u) (Set.Iic u) (Set.Icc l u) hm measurableSet_Iic
      (ha.mono fun _ h => h.2) heq ?_ ?_⟩
    · intro t _
      exact ⟨le_max_left _ _,max_le hr.1.le (min_le_left _ _)⟩
    · intro t
      have hrule := bm_interval_response hJ D hdom A henv hic hir j l u hr.1 he t
      exact ⟨hrule.1,fun h => hrule.2 (lt_of_not_ge h)⟩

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

theorem active_ae (hI : I.IsValid) (hP : ∀ i, ∀ᵐ t ∂I.buyerLaw i, t ∈ T.P i)
    (hQ : ∀ j, ∀ᵐ t ∂I.sellerLaw j, t ∈ T.Q j) : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active :=
  bm_joint_ae I hI (fun i t => t ∈ T.P i) (fun j t => t ∈ T.Q j) hP hQ

theorem dominance_ae (hI : I.IsValid) (hB : ∀ i, ∀ᵐ t ∂I.buyerLaw i, T.f i t ≤ t)
    (hS : ∀ j, ∀ᵐ t ∂I.sellerLaw j, t ≤ T.g j t) :
    ∀ᵐ θ ∂typeMeasure I, (∀ i, T.f i (θ.1 i) ≤ θ.1 i) ∧ ∀ j, θ.2 j ≤ T.g j (θ.2 j) :=
  bm_joint_ae I hI (fun i t => T.f i t ≤ t) (fun j t => t ≤ T.g j t) hB hS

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

omit [Countable B] [Countable S] in
theorem profile_preserving_floor (hI : I.IsValid) (G : B → Finset ℝ)
    (hb : ∀ i, T.f i =ᵐ[I.buyerLaw i] floorTo (G i : Set ℝ))
    (hs : ∀ j, T.g j =ᵐ[I.sellerLaw j] id) :
    MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I)
      (typeMeasure (I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw))) := by
  apply T.profile_preserving_laws hI
  · intro i; exact Measure.map_congr (hb i)
  · intro j
    change _ = I.sellerLaw j
    rw [Measure.map_congr (hs j),Measure.map_id]

end ReportTranslation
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

theorem accounting (T : ReportTranslation B S) (hI : I.IsValid) (hF : J.family = I.family)
    (hedge : J.edges = I.edges) (A : Mechanism J) (hA : A.Admissible)
    (hp : MeasurePreserving (bmMapProfile T.f T.g) (typeMeasure I) (typeMeasure J))
    (hact : ∀ᵐ θ ∂typeMeasure I, θ ∈ T.active)
    (hbnd : ∀ u, ∃ K : ℝ, (I.law u) (Set.Icc (-K) K)ᶜ = 0)
    (hdom : ∀ᵐ θ ∂typeMeasure I, (∀ i, T.f i (θ.1 i) ≤ θ.1 i) ∧ ∀ j, θ.2 j ≤ T.g j (θ.2 j)) :
    let A' := T.lift I J hI hF A
    (∫⁻ θ, ∑' u : B ⊕ S, ENNReal.ofReal |A'.pay θ u| ∂typeMeasure I) < ⊤ ∧
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A'.x e θ| ∂typeMeasure I) < ⊤ ∧
    A.GFT ≤ A'.GFT ∧ A'.Rev = A.Rev := by
  classical
  let A' := T.lift I J hI hF A
  let φ := bmMapProfile T.f T.g
  have hgain := boundedGains A' hI hbnd
  refine ⟨?_, hgain, ?_, ?_⟩
  · let p (θ : Profile B S) := ∑' u, ENNReal.ofReal |A.pay θ u|
    have m : Measurable p := Measurable.tsum (fun u => (A.pay_meas u).abs.ennreal_ofReal)
    calc
      _ = ∫⁻ θ, p (φ θ) ∂typeMeasure I := by
        apply lintegral_congr_ae
        filter_upwards [hact] with θ ht
        simp only [lift,if_pos ht,p,φ]
      _ = _ := hp.lintegral_comp m
      _ < ⊤ := hA.1
  · have hj := gftIntegrable A hA.2.1
    have hi := gftIntegrable A' hgain
    have hm : Measurable A.gftIntegrand := Measurable.tsum (fun e => edgeMeas A e)
    change (∫ θ, A.gftIntegrand θ ∂typeMeasure J) ≤ ∫ θ, A'.gftIntegrand θ ∂typeMeasure I
    calc
      _ = ∫ θ, A.gftIntegrand (φ θ) ∂typeMeasure I := by
        rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
      _ ≤ _ := by
        apply integral_mono_ae ((hp.integrable_comp hj.aestronglyMeasurable).mpr hj) hi
        filter_upwards [hact,hdom] with θ ht hd
        unfold Mechanism.gftIntegrand
        rw [hedge]
        simp only [tsum_fintype]
        apply Finset.sum_le_sum
        intro e _
        rw [show A'.x e θ = _ from T.x_eq hI hF A θ e,if_pos ht]
        exact mul_le_mul_of_nonneg_right (sub_le_sub (hd.1 _) (hd.2 _)) ENNReal.toReal_nonneg
  · let p (θ : Profile B S) := ∑' u, A.pay θ u
    have m : Measurable p := Measurable.tsum A.pay_meas
    unfold Mechanism.Rev
    calc
      _ = ∫ θ, p (φ θ) ∂typeMeasure I := by
        apply integral_congr_ae
        filter_upwards [hact] with θ ht
        simp only [lift,if_pos ht,p,φ]
      _ = ∫ θ, p θ ∂typeMeasure J := by
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable m.aestronglyMeasurable]

end BilatMatch.ReportTranslation

open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

/-- Projection to any two sets of agents preserves their joint law. -/
theorem bm_restrict_map (I : Market B S) (hI : I.IsValid) (D : Set B) (T : Set S) :
    MeasurePreserving (restrictProfile (Bn := D) (Sn := T))
      (typeMeasure I) (typeMeasure (I.restrict D T)) := by
  letI : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  letI : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have b : MeasurePreserving (fun (x : B → ℝ) (i : D) => x i.val)
      (Measure.infinitePi I.buyerLaw) (Measure.infinitePi (fun i : D => I.buyerLaw i)) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict' I.buyerLaw⟩
  have s : MeasurePreserving (fun (x : S → ℝ) (j : T) => x j.val)
      (Measure.infinitePi I.sellerLaw) (Measure.infinitePi (fun j : T => I.sellerLaw j)) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict' I.sellerLaw⟩
  exact b.prod s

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

open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

theorem bm_lift_rules (I : Market B S) (hI : I.IsValid)
    (hbound : ∀ u, ∃ K : ℝ, (I.law u) (Set.Icc (-K) K)ᶜ = 0)
    (G : B → Finset ℝ) (hcover : ∀ i, ∀ᵐ t ∂I.buyerLaw i, ∃ g ∈ G i, g ≤ t)
    (A : Mechanism (I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw)))
    (hA : A.Admissible)
    (BR : ∀ i, ReportRule (I.buyerLaw i) (floorTo (G i : Set ℝ)) (A.utilB i))
    (SR : ∀ j, ReportRule (I.sellerLaw j) id (A.utilS j)) :
    ∃ A' : Mechanism I, A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧
      A'.IsIIROn (wholeLine B S) ∧ A.GFT ≤ A'.GFT ∧ A'.Rev = A.Rev := by
  classical
  let J := I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw)
  have hF : J.family = I.family := rfl
  have hE : J.edges = I.edges := rfl
  let T : ReportTranslation B S := {
    f := fun i => (BR i).map, g := fun j => (SR j).map,
    mf := fun i => (BR i).map_meas,mg := fun j => (SR j).map_meas,
    P := fun i => (BR i).active,Q := fun j => (SR j).active,
    mP := fun i => (BR i).active_meas,mQ := fun j => (SR j).active_meas }
  have hp := T.profile_preserving_floor hI G (fun i => (BR i).ae_map) (fun j => (SR j).ae_map)
  have ha := T.active_ae hI (fun i => (BR i).ae_active) (fun j => (SR j).ae_active)
  have hd := T.dominance_ae hI (fun i => ((BR i).ae_map.and (hcover i)).mono (fun t ht =>
    ht.1.trans_le (bm_floor_le (G i) t ht.2))) (fun j => (SR j).ae_map.mono (fun _ h => h.symm.le))
  obtain ⟨hpay,hgain,hge,hr⟩ := T.accounting hI hF hE A hA hp ha hbound hd
  refine ⟨T.lift _ _ hI hF A, ⟨hpay,hgain,T.integrableB hI hF A hp ha hA,T.integrableS hI hF A hp ha hA⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,hge,hr⟩
  · intro i t _ r _
    rw [T.utilB_eq hI hF A hp ha, T.utilB_eq hI hF A hp ha]
    exact (BR i).ic t r
  · intro j t _ r _
    rw [T.utilS_eq hI hF A hp ha, T.utilS_eq hI hF A hp ha]
    exact (SR j).ic t r
  · intro i t _
    rw [T.utilB_eq hI hF A hp ha]
    exact (BR i).ir t
  · intro j t _
    rw [T.utilS_eq hI hF A hp ha]
    exact (SR j).ir t
end BilatMatch

open MeasureTheory BilatMatch

theorem solution {B S : Type*} [Fintype B] [Fintype S] (I : Market B S)
    (hI : I.IsValid) (hbound : ∀ u, ∃ K : ℝ, I.law u (Set.Icc (-K) K)ᶜ = 0)
    (G : B → Finset ℝ) (hcover : ∀ i, ∀ᵐ t ∂I.buyerLaw i, ∃ g ∈ G i, g ≤ t)
    (D : B ⊕ S → Set ℝ) :
    let J := I.withLaws (Sum.elim (fun i => (I.buyerLaw i).map (floorTo (G i : Set ℝ))) I.sellerLaw)
    ∀ (hD : ∀ u, IsNaturalDomain (J.law u) (D u))
    (A : Mechanism J) (hadm : A.Admissible) (hbic : A.IsBICOn D) (hiir : A.IsIIROn D)
    (henv : A.IsNormalizedEnvelope D) (hpos : A.PosSurplusOn (domainProfiles D))
    (hpay : ∃ K : ℝ, ∀ θ ∈ domainProfiles D, ∀ u, |A.pay θ u| ≤ K),
    ∃ A' : Mechanism I, A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧
      A'.IsIIROn (wholeLine B S) ∧ A.GFT ≤ A'.GFT ∧ A'.Rev = A.Rev := by
  classical
  intro J hD A hadm hbic hiir henv _ _
  letI : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  have hJB (i : B) : IsFiniteSupport (J.buyerLaw i) := bm_floor_finiteSupport _ _ (hcover i)
  have hJ : J.IsValid :=
    ⟨hI.family_matching, hI.family_nonempty, hI.family_downward, fun i => (hJB i).1,hI.sellerLaw_prob⟩
  have hdom : ∀ᵐ θ ∂typeMeasure J, θ ∈ domainProfiles D := by
    apply bmDomain_ae J hJ D
    intro u
    rcases hD u with ⟨hm,hd⟩ | ⟨l,u,f,hr,hd⟩
    · rw [hd]
      exact (bm_finite_atoms hm).2
    · rw [hd]
      exact bm_interval_ae hr
  apply bm_lift_rules I hI hbound G hcover A hadm
  · intro i
    exact Classical.choice (bm_finite_buyer_rule hJ D hdom A henv hbic hiir i
      (I.buyerLaw i) (G i) (hcover i) rfl (hD (.inl i)))
  · intro j
    exact Classical.choice (bm_natural_seller_rule hJ D hdom A henv hbic hiir j (hD (.inr j)))
