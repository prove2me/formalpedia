-- Prove2me | solution 1 for BilatMatch.lemma_B_9
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T04:18:38.927063+00:00
-- url     : https://prove2.me/submissions/c9c08caa-ff7e-4df6-abd2-ae52fbbcf197

import Definitions.hex_c1.hex_de.Def_BilatMatch_submarket
import Definitions.hex_08.hex_d3.Def_BilatMatch_ValphaOn
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB

/-! ### Profile projection and measurability -/

open MeasureTheory

namespace BilatMatch
variable {B S : Type*}

/-- Projection to any two sets of agents preserves their joint law. -/
theorem bm_restrict_map (I : Market B S) (hI : I.IsValid) (D : Set B) (T : Set S) :
    MeasurePreserving (restrictProfile (Bn := D) (Sn := T))
      (typeMeasure I) (typeMeasure (I.restrict D T)) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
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
/-! ### First best as a supremum over finite feasible edge sets -/

namespace BMFirstBest
open BilatMatch

variable {B S : Type*}

private noncomputable def wt (θ : Profile B S) (e : B × S) : ENNReal :=
  ENNReal.ofReal (θ.1 e.1 - θ.2 e.2)

noncomputable def profileFB (I : Market B S) (θ : Profile B S) : ENNReal :=
  ⨆ M ∈ I.family, ∑' e : M, wt θ e

private theorem profileFB_fin (I : Market B S)
    (hd : ∀ M ∈ I.family, ∀ M' : Set (B × S), M' ⊆ M → M' ∈ I.family)
    (θ : Profile B S) :
    profileFB I θ = ⨆ (T : Finset (B × S)) (_ : (T : Set _) ∈ I.family), ∑ e ∈ T, wt θ e := by
  classical
  unfold profileFB
  apply le_antisymm
  · refine iSup₂_le fun M hM => ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let T := s.map (Function.Embedding.subtype (· ∈ M))
    have hT : (T : Set _) ∈ I.family := hd M hM T (by
      intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
      exact a.2)
    calc
      (∑ e ∈ s, wt θ e) = ∑ e ∈ T, wt θ e := by simp [T]
      _ ≤ _ := le_iSup₂_of_le T hT le_rfl
  · refine iSup₂_le fun T hT => ?_
    apply le_iSup₂_of_le (T : Set _) hT
    exact (T.tsum_subtype (wt θ)).symm.le

private theorem measurable_wt (e : B × S) : Measurable (fun θ : Profile B S => wt θ e) :=
  ((measurable_pi_apply e.1).comp measurable_fst |>.sub ((measurable_pi_apply e.2).comp measurable_snd)).ennreal_ofReal

theorem profileFB_meas [Countable B] [Countable S] (I : Market B S)
    (hd : ∀ M ∈ I.family, ∀ M' : Set (B × S), M' ⊆ M → M' ∈ I.family) :
    Measurable (profileFB I) := by
  simp_rw [show profileFB I = fun θ => ⨆ (T : Finset (B × S)) (_ : (T : Set _) ∈ I.family),
      ∑ e ∈ T, wt θ e by funext θ; exact profileFB_fin I hd θ]
  exact Measurable.iSup fun T => Measurable.iSup fun _ => Finset.measurable_fun_sum T fun e _ => measurable_wt e

private theorem restDownward (I : Market B S) (hI : I.IsValid) (D : Set B) (T : Set S) :
    ∀ M ∈ (I.restrict D T).family, ∀ M' : Set (D × T), M' ⊆ M → M' ∈ (I.restrict D T).family := by
  intro M hM M' hsub
  exact hI.family_downward _ hM _ (Set.image_mono hsub)

private def inc (D : Set B) (T : Set S) : D × T ↪ B × S :=
  (Function.Embedding.subtype (· ∈ D)).prodMap (Function.Embedding.subtype (· ∈ T))

private theorem rest_formula (I : Market B S) (hI : I.IsValid) (θ : Profile B S) (D : Set B) (T : Set S) :
    profileFB (I.restrict D T) (restrictProfile θ) =
      ⨆ (s : Finset (B × S)) (_ : (s : Set _) ∈ I.family) (_ : ∀ e ∈ s, e.1 ∈ D ∧ e.2 ∈ T),
        ∑ e ∈ s, wt θ e := by
  classical
  rw [profileFB_fin _ (restDownward I hI D T)]
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    have hs' : ((s.map (inc D T) : Finset _) : Set (B × S)) ∈ I.family := by
      rw [Finset.coe_map]
      exact hs
    have hb : ∀ e ∈ s.map (inc D T), e.1 ∈ D ∧ e.2 ∈ T := by
      intro e he
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_map.mp he
      exact ⟨i.2,j.2⟩
    apply le_iSup_of_le (s.map (inc D T))
    apply le_iSup_of_le hs'
    apply le_iSup_of_le hb
    simp only [Finset.sum_map]
    rfl
  · refine iSup_le fun s => iSup_le fun hs => iSup_le fun hb => ?_
    let unmap : s ↪ D × T := {
      toFun := fun e => (⟨e.val.1,(hb e.val e.2).1⟩, ⟨e.val.2,(hb e.val e.2).2⟩)
      inj' := by
        intro a b hab
        apply Subtype.ext
        exact congrArg (inc D T) hab }
    let t := s.attach.map unmap
    have hst : (inc D T) '' (t : Set (D × T)) = (s : Set (B × S)) := by
      ext e
      constructor
      · rintro ⟨e', he', rfl⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he'
        exact a.2
      · intro he
        exact ⟨unmap ⟨e,he⟩, Finset.mem_map.mpr ⟨⟨e,he⟩, s.mem_attach _, rfl⟩, rfl⟩
    apply le_iSup₂_of_le t (show (t : Set _) ∈ (I.restrict D T).family from show (inc D T) '' (t : Set _) ∈ I.family by rwa [hst])
    change _ ≤ ∑ e ∈ s.attach.map unmap, _
    rw [Finset.sum_map]
    change _ ≤ ∑ e ∈ s.attach, wt θ e.val
    rw [Finset.sum_attach]

theorem profileFB_mono (I : Market B S) (hI : I.IsValid) (θ : Profile B S)
    {D D' : Set B} {T T' : Set S} (hD : D ⊆ D') (hT : T ⊆ T') :
    profileFB (I.restrict D T) (restrictProfile θ) ≤ profileFB (I.restrict D' T') (restrictProfile θ) := by
  rw [rest_formula I hI, rest_formula I hI]
  refine iSup_le fun s => iSup_le fun hs => iSup_le fun hb => ?_
  exact le_iSup_of_le s <| le_iSup_of_le hs <| le_iSup_of_le
    (fun e he => And.intro (hD (hb e he).1) (hT (hb e he).2)) le_rfl

theorem profileFB_exhaust (I : Market B S) (hI : I.IsValid) (θ : Profile B S)
    (Bn : ℕ → Finset B) (Sn : ℕ → Finset S) (hBmono : Monotone Bn) (hSmono : Monotone Sn)
    (hBex : ∀ i, ∃ n, i ∈ Bn n) (hSex : ∀ j, ∃ n, j ∈ Sn n) :
    (⨆ n, profileFB (I.restrict (Bn n : Set B) (Sn n : Set S)) (restrictProfile θ)) = profileFB I θ := by
  classical
  simp_rw [rest_formula I hI]
  rw [profileFB_fin I hI.family_downward]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun s => iSup_le fun hs => iSup_le fun _ => ?_
    exact le_iSup₂_of_le s hs le_rfl
  · refine iSup₂_le fun s hs => ?_
    have hb : ∀ᶠ n in Filter.atTop, ∀ e ∈ s, e.1 ∈ Bn n ∧ e.2 ∈ Sn n := by
      apply (Filter.eventually_all_finset s).2
      intro e he
      obtain ⟨i,hi⟩ := hBex e.1
      obtain ⟨j,hj⟩ := hSex e.2
      exact (Filter.eventually_ge_atTop (max i j)).mono fun k hk =>
        ⟨hBmono ((le_max_left i j).trans hk) hi, hSmono ((le_max_right i j).trans hk) hj⟩
    obtain ⟨n,hn⟩ := hb.exists
    exact le_iSup_of_le n (le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le hn le_rfl)))

theorem convergence [Countable B] [Countable S] (I : Market B S) (hI : I.IsValid)
    (Bn : ℕ → Finset B) (Sn : ℕ → Finset S) (hBmono : Monotone Bn) (hSmono : Monotone Sn)
    (hBex : ∀ i, ∃ n, i ∈ Bn n) (hSex : ∀ j, ∃ n, j ∈ Sn n) :
    Monotone (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) ∧
      Filter.Tendsto (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) Filter.atTop (nhds (FB I)) := by
  let f (n : ℕ) (θ : Profile B S) :=
    profileFB (I.restrict (Bn n : Set B) (Sn n : Set S)) (restrictProfile θ)
  have hp n := bm_restrict_map I hI (Bn n : Set B) (Sn n : Set S)
  have hm n := profileFB_meas (I.restrict (Bn n : Set B) (Sn n : Set S)) (restDownward I hI _ _)
  have hfm (n : ℕ) : Measurable (f n) := (hm n).comp (hp n).measurable
  have hfv (n : ℕ) : FB (I.restrict (Bn n : Set B) (Sn n : Set S)) = ∫⁻ θ, f n θ ∂typeMeasure I :=
    ((hp n).lintegral_comp (hm n)).symm
  have hmono : Monotone f := fun a b hab θ => profileFB_mono I hI θ (hBmono hab) (hSmono hab)
  have hmono' : Monotone (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) := by
    intro a b hab
    change FB _ ≤ FB _
    rw [hfv a, hfv b]
    exact lintegral_mono (hmono hab)
  refine ⟨hmono', ?_⟩
  convert tendsto_atTop_iSup hmono' using 2
  change (∫⁻ θ, profileFB I θ ∂typeMeasure I) = _
  simp_rw [hfv]
  rw [← lintegral_iSup hfm hmono]
  exact lintegral_congr fun θ => (profileFB_exhaust I hI θ Bn Sn hBmono hSmono hBex hSex).symm

end BMFirstBest

open MeasureTheory
namespace BilatMatch
variable {B S : Type*}

private theorem bm_meas_rp (b : Set B) (s : Set S) :
    Measurable (restrictProfile (Bn := b) (Sn := s)) := by
  unfold restrictProfile
  fun_prop

private theorem bm_ext_mem {b : Set B} {s : Set S} (M : Set (b × s))
    (i : b) (j : s) :
    (i.val,j.val) ∈ Prod.map Subtype.val Subtype.val '' M ↔ (i,j) ∈ M := by
  constructor
  · rintro ⟨⟨k,l⟩, hk, he⟩
    have hki : k = i := Subtype.ext (congrArg Prod.fst he)
    have hlj : l = j := Subtype.ext (congrArg Prod.snd he)
    simpa only [hki, hlj] using hk
  · exact Set.mem_image_of_mem _

noncomputable def bm_ext (I : Market B S) (b : Set B) (s : Set S) (A : Mechanism (I.restrict b s)) :
    Mechanism I := by
  classical
  refine {
    alloc := fun θ ω => Prod.map Subtype.val Subtype.val '' A.alloc (restrictProfile θ) ω
    alloc_mem := fun θ ω => A.alloc_mem (restrictProfile θ) ω
    alloc_meas := ?_
    pay := fun θ u => match u with
      | .inl i => if h : i ∈ b then A.pay (restrictProfile θ) (.inl ⟨i,h⟩) else 0
      | .inr j => if h : j ∈ s then A.pay (restrictProfile θ) (.inr ⟨j,h⟩) else 0
    pay_meas := ?_ }
  · rintro ⟨i,j⟩
    by_cases h : i ∈ b ∧ j ∈ s
    · have hm := (A.alloc_meas (⟨i,h.1⟩,⟨j,h.2⟩)).preimage
          (((bm_meas_rp b s).comp measurable_fst).prodMk measurable_snd)
      convert hm using 1
      ext p
      exact bm_ext_mem _ ⟨i,h.1⟩ ⟨j,h.2⟩
    · convert MeasurableSet.empty (α := Profile B S × unitInterval) using 1
      ext p
      constructor
      · rintro ⟨⟨k,l⟩, _, he⟩
        have hk : k.val = i := congrArg Prod.fst he
        have hl : l.val = j := congrArg Prod.snd he
        exact (h ⟨hk ▸ k.property, hl ▸ l.property⟩).elim
      · simp
  · rintro (i|j)
    · by_cases h : i ∈ b
      · simpa [h, Function.comp_def] using (A.pay_meas (.inl ⟨i,h⟩)).comp (bm_meas_rp b s)
      · simp [h]
    · by_cases h : j ∈ s
      · simpa [h, Function.comp_def] using (A.pay_meas (.inr ⟨j,h⟩)).comp (bm_meas_rp b s)
      · simp [h]

theorem bm_ext_x {I : Market B S} {b : Set B} {s : Set S} (A : Mechanism (I.restrict b s))
    (i : b) (j : s) (θ : Profile B S) :
    (bm_ext I b s A).x (i.val,j.val) θ = A.x (i,j) (restrictProfile θ) := by
  unfold Mechanism.x
  congr 2
  ext ω
  exact bm_ext_mem _ i j

theorem bm_ext_x_out {I : Market B S} {b : Set B} {s : Set S} (A : Mechanism (I.restrict b s))
    (e : B × S) (he : ¬ (e.1 ∈ b ∧ e.2 ∈ s)) (θ : Profile B S) :
    (bm_ext I b s A).x e θ = 0 := by
  unfold Mechanism.x
  suffices h : {ω | e ∈ (bm_ext I b s A).alloc θ ω} = ∅ by simp [h]
  ext ω
  constructor
  · rintro ⟨⟨i,j⟩, _, hij⟩
    exact (he (hij ▸ ⟨i.property,j.property⟩)).elim
  · simp
end BilatMatch

open MeasureTheory
open scoped ENNReal

namespace BilatMatch

variable {B S : Type*} {I : Market B S} {b : Set B} {s : Set S}
variable {V : Type*} [AddCommMonoid V] [TopologicalSpace V] 

private theorem bmSumImage {a c : Type*} (e : a → c) (he : Function.Injective e)
    (f : c → V) (g : a → V) (hEq : ∀ u, f (e u) = g u)
    (hZero : ∀ u, u ∉ Set.range e → f u = 0) :
    ∑' u, f u = ∑' u, g u := by
  rw [← he.tsum_eq]
  · exact tsum_congr hEq
  · intro u hu
    exact not_not.mp (fun h => hu (hZero u h))

open Classical in
private theorem bmPaySum (A : Mechanism (I.restrict b s)) (A' : Mechanism I)
    (hb : ∀ θ i, A'.pay θ (.inl i) = if h : i ∈ b then A.pay (restrictProfile θ) (.inl ⟨i,h⟩) else 0)
    (hs : ∀ θ j, A'.pay θ (.inr j) = if h : j ∈ s then A.pay (restrictProfile θ) (.inr ⟨j,h⟩) else 0)
    (θ : Profile B S) (F : ℝ → V) (hF : F 0 = 0) :
    ∑' u, F (A'.pay θ u) = ∑' v, F (A.pay (restrictProfile θ) v) := by
  classical
  let e : b ⊕ s → B ⊕ S := Sum.map Subtype.val Subtype.val
  apply bmSumImage e (Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩)
  · rintro (⟨i,hi⟩ | ⟨j,hj⟩)
    · simp [e, hb, hi]
    · simp [e, hs, hj]
  · rintro (i | j) hout
    · have h : i ∉ b := fun hi => hout ⟨.inl ⟨i,hi⟩, rfl⟩
      simp [hb, h, hF]
    · have h : j ∉ s := fun hj => hout ⟨.inr ⟨j,hj⟩, rfl⟩
      simp [hs, h, hF]

private theorem bmEdgeSum (A : Mechanism (I.restrict b s)) (A' : Mechanism I)
    (hx : ∀ (i : b) (j : s) θ, A'.x (i.val, j.val) θ = A.x (i,j) (restrictProfile θ))
    (hz : ∀ (e : B × S), ¬(e.1 ∈ b ∧ e.2 ∈ s) → ∀ θ, A'.x e θ = 0)
    (θ : Profile B S) (F : ℝ → V) (hF : F 0 = 0) :
    ∑' u : I.edges, F ((θ.1 u.1.1 - θ.2 u.1.2) * A'.x u θ) =
    ∑' v : (I.restrict b s).edges,
      F (((restrictProfile (Bn := b) (Sn := s) θ).1 v.1.1 - (restrictProfile (Bn := b) (Sn := s) θ).2 v.1.2) * A.x v (restrictProfile θ)) := by
  classical
  let e : (I.restrict b s).edges → I.edges := fun v => ⟨(v.1.1.val,v.1.2.val),v.2⟩
  have he : Function.Injective e := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun w : I.edges => w.val.1) huv
    · exact congrArg (fun w : I.edges => w.val.2) huv
  apply bmSumImage e he
  · intro u
    simp only [e, hx]
    rfl
  · intro u hout
    have ho : ¬(u.1.1 ∈ b ∧ u.1.2 ∈ s) := by
      intro h
      exact hout ⟨⟨(⟨u.1.1,h.1⟩,⟨u.1.2,h.2⟩),u.2⟩,rfl⟩
    rw [hz u ho, mul_zero, hF]

private theorem bmIntRestrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {r : α → β} (hp : MeasurePreserving r μ ν)
    (f : β → ℝ) (hf : Measurable f) : ∫ x, f (r x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

private theorem bmLinRestrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {r : α → β} (hp : MeasurePreserving r μ ν)
    (f : β → ℝ≥0∞) (hf : Measurable f) : ∫⁻ x, f (r x) ∂μ = ∫⁻ y, f y ∂ν := by
  rw [← hp.map_eq, lintegral_map hf hp.measurable]

open Classical in
theorem bmAccounting [Countable B] [Countable S]
    (A : Mechanism (I.restrict b s)) (A' : Mechanism I)
    (hp : MeasurePreserving (restrictProfile (Bn := b) (Sn := s)) (typeMeasure I)
      (typeMeasure (I.restrict b s)))
    (hm : ∀ e, Measurable (A.x e))
    (hb : ∀ θ i, A'.pay θ (.inl i) = if h : i ∈ b then A.pay (restrictProfile θ) (.inl ⟨i,h⟩) else 0)
    (hs : ∀ θ j, A'.pay θ (.inr j) = if h : j ∈ s then A.pay (restrictProfile θ) (.inr ⟨j,h⟩) else 0)
    (hx : ∀ (i : b) (j : s) θ, A'.x (i.val, j.val) θ = A.x (i,j) (restrictProfile θ))
    (hz : ∀ (e : B × S), ¬(e.1 ∈ b ∧ e.2 ∈ s) → ∀ θ, A'.x e θ = 0)
    (hA : A.Admissible) :
    (∫⁻ θ, ∑' u : B ⊕ S, ENNReal.ofReal |A'.pay θ u| ∂typeMeasure I) < ⊤ ∧
    (∫⁻ θ, ∑' e : I.edges, ENNReal.ofReal |(θ.1 e.1.1 - θ.2 e.1.2) * A'.x e θ| ∂typeMeasure I) < ⊤ ∧
    A'.GFT = A.GFT ∧ A'.Rev = A.Rev := by
  classical
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal |t|
  have hF : F 0 = 0 := by simp [F]
  have mF : Measurable F := ENNReal.measurable_ofReal.comp measurable_id.abs
  have me (v : (I.restrict b s).edges) : Measurable (fun θ : Profile b s =>
      (θ.1 v.1.1 - θ.2 v.1.2) * A.x v θ) :=
    by
    apply Measurable.mul _ (hm v.val)
    apply Measurable.sub
    · exact (measurable_pi_apply v.val.1).comp measurable_fst
    · exact (measurable_pi_apply v.val.2).comp measurable_snd
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∫⁻ θ, ∑' u, F (A'.pay θ u) ∂typeMeasure I) < ⊤
    simp_rw [bmPaySum A A' hb hs _ F hF]
    exact lt_of_eq_of_lt (bmLinRestrict hp (fun θ => ∑' u, F (A.pay θ u)) (Measurable.tsum fun u => mF.comp (A.pay_meas u))) hA.1
  · change (∫⁻ θ, ∑' e : I.edges, F ((θ.1 e.1.1 - θ.2 e.1.2) * A'.x e θ) ∂typeMeasure I) < ⊤
    simp_rw [bmEdgeSum A A' hx hz _ F hF]
    exact lt_of_eq_of_lt (bmLinRestrict hp (fun θ => ∑' v : (I.restrict b s).edges, F ((θ.1 v.1.1 - θ.2 v.1.2) * A.x v θ)) (Measurable.tsum fun v => mF.comp (me v))) hA.2.1
  · unfold Mechanism.GFT Mechanism.gftIntegrand
    calc
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun θ => bmEdgeSum A A' hx hz θ id rfl))
      _ = _ := bmIntRestrict hp _ (Measurable.tsum me)
  · unfold Mechanism.Rev
    calc
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun θ => bmPaySum A A' hb hs θ id rfl))
      _ = _ := bmIntRestrict hp _ (Measurable.tsum A.pay_meas)

end BilatMatch

open MeasureTheory
namespace BilatMatch
variable {B S : Type*} {I : Market B S} {b : Set B} {s : Set S}

private theorem bm_ext_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {r : α → β} (hp : MeasurePreserving r μ ν)
    (f : β → ℝ) (hf : Measurable f) : ∫ x, f (r x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

private theorem bm_rp_updateB (θ : Profile B S) (i : b) (r : ℝ) :
    restrictProfile (Bn := b) (Sn := s) (updateBuyer θ i.val r) =
      updateBuyer (restrictProfile θ) i r := by
  classical
  apply Prod.ext
  · funext k
    simp only [restrictProfile, updateBuyer]
    by_cases h : k = i
    · subst k
      simp
    · have hn : k.val ≠ i.val := fun he => h (Subtype.ext he)
      simp [Function.update_of_ne, h, hn]
  · rfl

theorem bm_ext_xB (A : Mechanism (I.restrict b s)) (i : b) (θ : Profile B S) :
    (bm_ext I b s A).xB i.val θ = A.xB i (restrictProfile θ) := by
  unfold Mechanism.xB
  rw [← (Subtype.val_injective (p := fun k : S => k ∈ s)).tsum_eq]
  · exact tsum_congr fun j => bm_ext_x A i j θ
  · intro j hne
    by_contra ho
    have hj : j ∉ s := fun hm => ho ⟨⟨j,hm⟩,rfl⟩
    exact hne (bm_ext_x_out A (i.val,j) (fun h => hj h.2) θ)

theorem bm_ext_xB_out (A : Mechanism (I.restrict b s)) (i : B) (hi : i ∉ b) (θ : Profile B S) :
    (bm_ext I b s A).xB i θ = 0 := by
  unfold Mechanism.xB
  simp only [show ∀ j : S, (bm_ext I b s A).x (i,j) θ = 0 from
    fun j => bm_ext_x_out A (i,j) (fun h => hi h.1) θ, tsum_zero]

private theorem bm_ext_payupdB (A : Mechanism (I.restrict b s)) (i : b) (r : ℝ) (θ : Profile B S) :
    (bm_ext I b s A).pay (updateBuyer θ i.val r) (.inl i.val) =
      A.pay (updateBuyer (restrictProfile θ) i r) (.inl i) := by
  classical
  simp [bm_ext, i.property, bm_rp_updateB]

private theorem bm_ext_payupdB_out (A : Mechanism (I.restrict b s)) (i : B) (hi : i ∉ b) (r : ℝ) (θ : Profile B S) :
    (bm_ext I b s A).pay (updateBuyer θ i r) (.inl i) = 0 := by
  classical
  simp [bm_ext, hi]

private theorem bm_ext_utilB [Countable S] (hI : I.IsValid)
    (A : Mechanism (I.restrict b s)) (i : b) (t r : ℝ) :
    (bm_ext I b s A).utilB i.val t r = A.utilB i t r := by
  have hp := bm_restrict_map I hI b s
  have hx : (bm_ext I b s A).interimXB i.val r = A.interimXB i r := by
    unfold Mechanism.interimXB
    simp only [bm_ext_xB, bm_rp_updateB]
    exact bm_ext_integral hp (fun θ => A.xB i (updateBuyer θ i r))
      ((bm_meas_xB A i).comp (bm_meas_updateB i r))
  have hpay : (bm_ext I b s A).interimPayB i.val r = A.interimPayB i r := by
    unfold Mechanism.interimPayB
    simp only [bm_ext_payupdB]
    exact bm_ext_integral hp (fun θ => A.pay (updateBuyer θ i r) (.inl i))
      ((A.pay_meas (.inl i)).comp (bm_meas_updateB i r))
  simp only [Mechanism.utilB, hx, hpay]

private theorem bm_ext_utilB_out (A : Mechanism (I.restrict b s)) (i : B) (hi : i ∉ b) (t r : ℝ) :
    (bm_ext I b s A).utilB i t r = 0 := by
  simp [Mechanism.utilB, Mechanism.interimXB, Mechanism.interimPayB,
    bm_ext_xB_out A i hi, bm_ext_payupdB_out A i hi]

private theorem bm_ext_integrableB (hI : I.IsValid)
    (A : Mechanism (I.restrict b s)) (hA : A.Admissible) (i : B) (r : ℝ) :
    Integrable (fun θ => (bm_ext I b s A).pay (updateBuyer θ i r) (.inl i)) (typeMeasure I) := by
  classical
  by_cases hm : i ∈ b
  · let k : b := ⟨i,hm⟩
    change Integrable (fun θ => (bm_ext I b s A).pay (updateBuyer θ k.val r) (.inl k.val)) _
    simp only [bm_ext_payupdB]
    have hp := bm_restrict_map I hI b s
    have hk := hA.2.2.1 k r
    exact (hp.integrable_comp hk.aestronglyMeasurable).mpr hk
  · simp only [bm_ext_payupdB_out A i hm]
    exact integrable_zero _ _ _

private theorem bm_rp_updateS (θ : Profile B S) (j : s) (r : ℝ) :
    restrictProfile (Bn := b) (Sn := s) (updateSeller θ j.val r) =
      updateSeller (restrictProfile θ) j r := by
  classical
  apply Prod.ext
  · rfl
  · funext k
    simp only [restrictProfile, updateSeller]
    by_cases h : k = j
    · subst k
      simp
    · have hn : k.val ≠ j.val := fun he => h (Subtype.ext he)
      simp [Function.update_of_ne, h, hn]

theorem bm_ext_xS (A : Mechanism (I.restrict b s)) (j : s) (θ : Profile B S) :
    (bm_ext I b s A).xS j.val θ = A.xS j (restrictProfile θ) := by
  unfold Mechanism.xS
  rw [← (Subtype.val_injective (p := fun k : B => k ∈ b)).tsum_eq]
  · exact tsum_congr fun i => bm_ext_x A i j θ
  · intro i hne
    by_contra ho
    have hj : i ∉ b := fun hm => ho ⟨⟨i,hm⟩,rfl⟩
    exact hne (bm_ext_x_out A (i,j.val) (fun h => hj h.1) θ)

theorem bm_ext_xS_out (A : Mechanism (I.restrict b s)) (j : S) (hi : j ∉ s) (θ : Profile B S) :
    (bm_ext I b s A).xS j θ = 0 := by
  unfold Mechanism.xS
  simp only [show ∀ i : B, (bm_ext I b s A).x (i,j) θ = 0 from
    fun i => bm_ext_x_out A (i,j) (fun h => hi h.2) θ, tsum_zero]

private theorem bm_ext_payupdS (A : Mechanism (I.restrict b s)) (j : s) (r : ℝ) (θ : Profile B S) :
    (bm_ext I b s A).pay (updateSeller θ j.val r) (.inr j.val) =
      A.pay (updateSeller (restrictProfile θ) j r) (.inr j) := by
  classical
  simp [bm_ext, j.property, bm_rp_updateS]

private theorem bm_ext_payupdS_out (A : Mechanism (I.restrict b s)) (j : S) (hi : j ∉ s) (r : ℝ) (θ : Profile B S) :
    (bm_ext I b s A).pay (updateSeller θ j r) (.inr j) = 0 := by
  classical
  simp [bm_ext, hi]

private theorem bm_ext_utilS [Countable B] (hI : I.IsValid)
    (A : Mechanism (I.restrict b s)) (j : s) (t r : ℝ) :
    (bm_ext I b s A).utilS j.val t r = A.utilS j t r := by
  have hp := bm_restrict_map I hI b s
  have hx : (bm_ext I b s A).interimXS j.val r = A.interimXS j r := by
    unfold Mechanism.interimXS
    simp only [bm_ext_xS, bm_rp_updateS]
    exact bm_ext_integral hp (fun θ => A.xS j (updateSeller θ j r))
      ((bm_meas_xS A j).comp (bm_meas_updateS j r))
  have hpay : (bm_ext I b s A).interimPayS j.val r = A.interimPayS j r := by
    unfold Mechanism.interimPayS
    simp only [bm_ext_payupdS]
    exact bm_ext_integral hp (fun θ => A.pay (updateSeller θ j r) (.inr j))
      ((A.pay_meas (.inr j)).comp (bm_meas_updateS j r))
  simp only [Mechanism.utilS, hx, hpay]

private theorem bm_ext_utilS_out (A : Mechanism (I.restrict b s)) (j : S) (hi : j ∉ s) (t r : ℝ) :
    (bm_ext I b s A).utilS j t r = 0 := by
  simp [Mechanism.utilS, Mechanism.interimXS, Mechanism.interimPayS,
    bm_ext_xS_out A j hi, bm_ext_payupdS_out A j hi]

private theorem bm_ext_integrableS (hI : I.IsValid)
    (A : Mechanism (I.restrict b s)) (hA : A.Admissible) (j : S) (r : ℝ) :
    Integrable (fun θ => (bm_ext I b s A).pay (updateSeller θ j r) (.inr j)) (typeMeasure I) := by
  classical
  by_cases hm : j ∈ s
  · let k : s := ⟨j,hm⟩
    change Integrable (fun θ => (bm_ext I b s A).pay (updateSeller θ k.val r) (.inr k.val)) _
    simp only [bm_ext_payupdS]
    have hp := bm_restrict_map I hI b s
    have hk := hA.2.2.2 k r
    exact (hp.integrable_comp hk.aestronglyMeasurable).mpr hk
  · simp only [bm_ext_payupdS_out A j hm]
    exact integrable_zero _ _ _

open Classical in
/-- The extension gives the participants their original interim utilities and the other agents zero. -/
theorem bm_extend_market [Countable B] [Countable S]
    (I : Market B S) (hI : I.IsValid) (b : Set B) (s : Set S) (A : Mechanism (I.restrict b s))
    (hA : A.Admissible) (hB : A.IsBICOn (wholeLine _ _)) (hR : A.IsIIROn (wholeLine _ _)) :
    ∃ A' : Mechanism I,
      (∀ θ ω, A'.alloc θ ω = Prod.map Subtype.val Subtype.val '' A.alloc (restrictProfile θ) ω) ∧
      (∀ θ i, A'.pay θ (Sum.inl i) =
        if h : i ∈ b then A.pay (restrictProfile θ) (Sum.inl ⟨i,h⟩) else 0) ∧
      (∀ θ j, A'.pay θ (Sum.inr j) =
        if h : j ∈ s then A.pay (restrictProfile θ) (Sum.inr ⟨j,h⟩) else 0) ∧
      A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) ∧
      A'.GFT = A.GFT ∧ A'.Rev = A.Rev ∧ (0 ≤ A.Rev → 0 ≤ A'.Rev) := by
  classical
  let A' := bm_ext I b s A
  obtain ⟨hpay, hgains, hgft, hrev⟩ := bmAccounting A A' (bm_restrict_map I hI b s)
    (bm_meas_x A) (fun _ _ => rfl) (fun _ _ => rfl) (bm_ext_x A) (bm_ext_x_out A) hA
  refine ⟨A', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ⟨hpay,hgains,bm_ext_integrableB hI A hA,bm_ext_integrableS hI A hA⟩,
    ⟨?_,?_⟩, ⟨?_,?_⟩, hgft, hrev, fun hp => hrev ▸ hp⟩
  · intro i t ht r hr
    by_cases hi : i ∈ b
    · let k : b := ⟨i,hi⟩
      change (bm_ext I b s A).utilB k.val t r ≤ (bm_ext I b s A).utilB k.val t t
      simpa only [bm_ext_utilB hI] using (show A.utilB k t r ≤ A.utilB k t t from hB.1 k t ht r hr)
    · simp only [A',bm_ext_utilB_out A i hi,le_refl]
  · intro j t ht r hr
    by_cases hj : j ∈ s
    · let k : s := ⟨j,hj⟩
      change (bm_ext I b s A).utilS k.val t r ≤ (bm_ext I b s A).utilS k.val t t
      simpa only [bm_ext_utilS hI] using (show A.utilS k t r ≤ A.utilS k t t from hB.2 k t ht r hr)
    · simp only [A',bm_ext_utilS_out A j hj,le_refl]
  · intro i t ht
    by_cases hi : i ∈ b
    · let k : b := ⟨i,hi⟩
      change 0 ≤ (bm_ext I b s A).utilB k.val t t
      simpa only [bm_ext_utilB hI] using (show 0 ≤ A.utilB k t t from hR.1 k t ht)
    · simp only [A',bm_ext_utilB_out A i hi,le_refl]
  · intro j t ht
    by_cases hj : j ∈ s
    · let k : s := ⟨j,hj⟩
      change 0 ≤ (bm_ext I b s A).utilS k.val t t
      simpa only [bm_ext_utilS hI] using (show 0 ≤ A.utilS k t t from hR.2 k t ht)
    · simp only [A',bm_ext_utilS_out A j hj,le_refl]

end BilatMatch

open MeasureTheory
namespace BilatMatch

/-- Matching every admissible outcome in the large market preserves both supremum bounds. -/
theorem bm_benchmark_mono {B S U V : Type*} (J : Market U V) (I : Market B S)
    (h : ∀ A : Mechanism J, A.Admissible → A.IsBICOn (wholeLine U V) → A.IsIIROn (wholeLine U V) →
      ∃ A' : Mechanism I, A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧
        A'.IsIIROn (wholeLine B S) ∧ A'.GFT = A.GFT ∧ A'.Rev = A.Rev) :
    (∀ α : ℝ, 0 ≤ α → Valpha J α ≤ Valpha I α) ∧ SB J ≤ SB I := by
  constructor
  · intro α _
    unfold Valpha ValphaOn
    refine iSup_le fun A => iSup_le fun ⟨ha,hb,hr⟩ => ?_
    obtain ⟨A',ha',hb',hr',hg,hm⟩ := h A ha hb hr
    apply le_iSup_of_le A'
    apply le_iSup_of_le (And.intro ha' (And.intro hb' hr'))
    simp only [hg, hm, le_refl]
  · unfold SB SBOn
    refine iSup_le fun A => iSup_le fun ⟨ha,hb,hr,hw⟩ => ?_
    obtain ⟨A',ha',hb',hr',hg,hm⟩ := h A ha hb hr
    apply le_iSup_of_le A'
    apply le_iSup_of_le (And.intro ha' (And.intro hb' (And.intro hr' (hm.symm ▸ hw))))
    simp only [hg, le_refl]

end BilatMatch

open BilatMatch MeasureTheory
open Classical in
/-- Extension from finite submarkets and convergence of first best (Lemma B.9). -/
theorem solution {B S : Type*} [Countable B] [Countable S] (I : Market B S) (hI : I.IsValid)
    (_hfin : FB I < ⊤) (Bn : ℕ → Finset B) (Sn : ℕ → Finset S) (hBmono : Monotone Bn)
    (hSmono : Monotone Sn) (hBex : ∀ i, ∃ n, i ∈ Bn n) (hSex : ∀ j, ∃ n, j ∈ Sn n) :
    (Monotone (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) ∧
      Filter.Tendsto (fun n => FB (I.restrict (Bn n : Set B) (Sn n : Set S))) Filter.atTop
        (nhds (FB I))) ∧
    (∀ n : ℕ, ∀ A : Mechanism (I.restrict (Bn n : Set B) (Sn n : Set S)), A.Admissible →
      A.IsBICOn (wholeLine _ _) → A.IsIIROn (wholeLine _ _) →
      ∃ A' : Mechanism I,
        (∀ θ ω, A'.alloc θ ω = Prod.map Subtype.val Subtype.val '' A.alloc (restrictProfile θ) ω) ∧
        (∀ θ i, A'.pay θ (Sum.inl i) =
          if h : i ∈ (Bn n : Set B) then A.pay (restrictProfile θ) (Sum.inl ⟨i, h⟩) else 0) ∧
        (∀ θ j, A'.pay θ (Sum.inr j) =
          if h : j ∈ (Sn n : Set S) then A.pay (restrictProfile θ) (Sum.inr ⟨j, h⟩) else 0) ∧
        A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) ∧
        A'.GFT = A.GFT ∧ A'.Rev = A.Rev ∧ (0 ≤ A.Rev → 0 ≤ A'.Rev)) ∧
    (∀ n : ℕ, (∀ α : ℝ, 0 ≤ α →
        Valpha (I.restrict (Bn n : Set B) (Sn n : Set S)) α ≤ Valpha I α) ∧
      SB (I.restrict (Bn n : Set B) (Sn n : Set S)) ≤ SB I) := by
  classical
  refine ⟨BMFirstBest.convergence I hI Bn Sn hBmono hSmono hBex hSex, ?_⟩
  have hext : (∀ n : ℕ, ∀ A : Mechanism (I.restrict (Bn n : Set B) (Sn n : Set S)), A.Admissible →
      A.IsBICOn (wholeLine _ _) → A.IsIIROn (wholeLine _ _) →
      ∃ A' : Mechanism I,
        (∀ θ ω, A'.alloc θ ω = Prod.map Subtype.val Subtype.val '' A.alloc (restrictProfile θ) ω) ∧
        (∀ θ i, A'.pay θ (Sum.inl i) =
          if h : i ∈ (Bn n : Set B) then A.pay (restrictProfile θ) (Sum.inl ⟨i, h⟩) else 0) ∧
        (∀ θ j, A'.pay θ (Sum.inr j) =
          if h : j ∈ (Sn n : Set S) then A.pay (restrictProfile θ) (Sum.inr ⟨j, h⟩) else 0) ∧
        A'.Admissible ∧ A'.IsBICOn (wholeLine B S) ∧ A'.IsIIROn (wholeLine B S) ∧
        A'.GFT = A.GFT ∧ A'.Rev = A.Rev ∧ (0 ≤ A.Rev → 0 ≤ A'.Rev)) := by
    intro n A ha hb hr
    obtain ⟨A', alloc, payB, payS, properties⟩ :=
      bm_extend_market I hI (Bn n : Set B) (Sn n : Set S) A ha hb hr
    refine ⟨A', alloc, ?_, ?_, properties⟩
    · intro θ i
      rw [payB]
      by_cases hi : i ∈ (Bn n : Set B) <;> simp [hi]
    · intro θ j
      rw [payS]
      by_cases hj : j ∈ (Sn n : Set S) <;> simp [hj]
  refine ⟨hext, ?_⟩
  intro n
  apply bm_benchmark_mono
  intro A ha hb hr
  obtain ⟨A', _, _, _, ha', hb', hr', hg, hm, _⟩ := hext n A ha hb hr
  exact ⟨A', ha', hb', hr', hg, hm⟩
