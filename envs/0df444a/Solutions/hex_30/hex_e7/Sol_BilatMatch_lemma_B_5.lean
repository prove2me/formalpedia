-- Prove2me | solution 1 for BilatMatch.lemma_B_5
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T13:27:28.362391+00:00
-- url     : https://prove2.me/submissions/d46a3294-5073-4c94-a027-04da939bdf0d

import Definitions.hex_76.hex_10.Def_BilatMatch_rounding
import Definitions.hex_f7.hex_06.Def_BilatMatch_FB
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


open MeasureTheory Filter
open scoped Topology ENNReal
namespace BilatProjection
open BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

private theorem clipped_gap (l u x y : ℝ) (h : l ≤ u) :
    ENNReal.ofReal (proj l u x - proj l u y) = ENNReal.ofReal (min u x - max l y) := by
  by_cases hx : x ≤ l
  · have hx' : proj l u x = l := max_eq_left ((min_le_right u x).trans hx)
    rw [hx', proj, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_max_left _ _)),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((min_le_right u x).trans (hx.trans (le_max_left _ _))))]
  by_cases hy : u ≤ y
  · have hy' : proj l u y = u := by simp [proj, min_eq_left hy, max_eq_right h]
    rw [hy', proj, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (max_le h (min_le_left _ _))),
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr ((min_le_left u x).trans (hy.trans (le_max_right _ _))))]
  simp [proj, max_eq_right (le_min h (le_of_not_ge hx)), min_eq_right (le_of_not_ge hy)]

private noncomputable def score (θ : Profile B S) (M : Set (B × S)) : ℝ≥0∞ :=
  ∑' e : M, ENNReal.ofReal (θ.1 e.val.1 - θ.2 e.val.2)

private noncomputable def best (I : Market B S) (θ : Profile B S) : ℝ≥0∞ :=
  ⨆ M ∈ I.family, score θ M

private theorem best_meas (I : Market B S) : Measurable (best I) := by
  classical
  refine Measurable.iSup fun M => Measurable.iSup fun _ => Measurable.tsum fun e : M => ?_
  exact (((measurable_pi_apply e.val.1).comp measurable_fst).sub
    ((measurable_pi_apply e.val.2).comp measurable_snd)).ennreal_ofReal

omit [Fintype B] [Fintype S] in
private theorem eval_ae (I : Market B S) (hI : I.IsValid) {P : ℝ → Prop}
    (i : B) (ha : ∀ᵐ t ∂I.buyerLaw i, P t) : ∀ᵐ θ ∂typeMeasure I, P (θ.1 i) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hp : MeasurePreserving (fun θ : Profile B S => θ.1 i) (typeMeasure I) (I.buyerLaw i) :=
    (measurePreserving_eval_infinitePi I.buyerLaw i).comp
      (measurePreserving_fst (μ := Measure.infinitePi I.buyerLaw) (ν := Measure.infinitePi I.sellerLaw))
  exact hp.quasiMeasurePreserving.ae ha

omit [Fintype B] [Fintype S] in
private theorem eval_ae' (I : Market B S) (hI : I.IsValid) {P : ℝ → Prop}
    (j : S) (ha : ∀ᵐ t ∂I.sellerLaw j, P t) : ∀ᵐ θ ∂typeMeasure I, P (θ.2 j) := by
  let : ∀ i, IsProbabilityMeasure (I.buyerLaw i) := hI.buyerLaw_prob
  let : ∀ j, IsProbabilityMeasure (I.sellerLaw j) := hI.sellerLaw_prob
  have hp : MeasurePreserving (fun θ : Profile B S => θ.2 j) (typeMeasure I) (I.sellerLaw j) :=
    (measurePreserving_eval_infinitePi I.sellerLaw j).comp
      (measurePreserving_snd (μ := Measure.infinitePi I.buyerLaw) (ν := Measure.infinitePi I.sellerLaw))
  exact hp.quasiMeasurePreserving.ae ha

end BilatProjection
open BilatProjection BilatMatch

/-- Monotone convergence of expected first best under nested clipping intervals. -/
theorem solution {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (L U : ℕ → ℝ) (hLU : ∀ n, L n ≤ U n) (hL : Antitone L) (hU : Monotone U)
    (hconv : ∀ u, ∀ᵐ t ∂(I.law u),
      Tendsto (fun n => proj (L n) (U n) t) atTop (𝓝 t)) :
    Monotone (fun n => FB (I.projected (L n) (U n))) ∧
      Tendsto (fun n => FB (I.projected (L n) (U n))) atTop (𝓝 (FB I)) := by
  classical
  let clip (n : ℕ) := @bmMapProfile B S (fun _ => proj (L n) (U n)) (fun _ => proj (L n) (U n))
  have hm (n : ℕ) : Measurable (proj (L n) (U n)) := by unfold proj; fun_prop
  have hp n : MeasurePreserving (clip n) (typeMeasure I) (typeMeasure (I.projected (L n) (U n))) :=
    bm_map_preserving I hI _ _ (fun _ => hm n) (fun _ => hm n)
  let F (n : ℕ) (θ : Profile B S) := best I (clip n θ)
  have hF (n : ℕ) : Measurable (F n) := (best_meas I).comp (hp n).measurable
  have hsum n : FB (I.projected (L n) (U n)) = ∫⁻ θ, F n θ ∂typeMeasure I :=
    ((hp n).lintegral_comp (best_meas I)).symm
  have hmono : Monotone F := by
    intro m n h θ
    refine iSup_mono fun M => iSup_mono fun _ => ENNReal.tsum_le_tsum fun e : M => ?_
    change ENNReal.ofReal (proj _ _ _ - proj _ _ _) ≤ ENNReal.ofReal (proj _ _ _ - proj _ _ _)
    rw [clipped_gap _ _ _ _ (hLU m), clipped_gap _ _ _ _ (hLU n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (min_le_min_right _ (hU h)) (max_le_max_right _ (hL h)))
  have hlim : ∀ᵐ θ ∂typeMeasure I, (⨆ n, F n θ) = best I θ := by
    have hb : ∀ᵐ θ ∂typeMeasure I, ∀ i : B, Tendsto (fun n => proj (L n) (U n) (θ.1 i)) atTop (𝓝 (θ.1 i)) :=
      ae_all_iff.mpr fun i => eval_ae I hI i (hconv (Sum.inl i))
    have hs : ∀ᵐ θ ∂typeMeasure I, ∀ j : S, Tendsto (fun n => proj (L n) (U n) (θ.2 j)) atTop (𝓝 (θ.2 j)) :=
      ae_all_iff.mpr fun j => eval_ae' I hI j (hconv (Sum.inr j))
    filter_upwards [hb, hs] with θ hb hs
    apply le_antisymm
    · refine iSup_le fun n => iSup_mono fun M => iSup_mono fun _ => ENNReal.tsum_le_tsum fun e : M => ?_
      change ENNReal.ofReal (proj _ _ _ - proj _ _ _) ≤ _
      rw [clipped_gap _ _ _ _ (hLU n)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub (min_le_right _ _) (le_max_right _ _))
    · refine iSup₂_le fun M hM => ?_
      let := Fintype.ofFinite M
      have hc : Tendsto (fun n => score (clip n θ) M) atTop (𝓝 (score θ M)) := by
        simp only [score, tsum_fintype]
        exact tendsto_finsetSum _ fun e _ => ENNReal.tendsto_ofReal ((hb e.val.1).sub (hs e.val.2))
      apply le_of_tendsto hc
      exact Eventually.of_forall fun n => (le_iSup₂_of_le M hM le_rfl : score (clip n θ) M ≤ F n θ).trans (le_iSup (fun n => F n θ) n)
  have monoFB : Monotone (fun n => FB (I.projected (L n) (U n))) := by
    intro m n h
    change FB (I.projected (L m) (U m)) ≤ FB (I.projected (L n) (U n))
    rw [hsum, hsum]
    exact lintegral_mono (hmono h)
  refine ⟨monoFB, ?_⟩
  have heq : (⨆ n, FB (I.projected (L n) (U n))) = FB I := by
    simp_rw [hsum]
    rw [← lintegral_iSup hF hmono]
    exact lintegral_congr_ae hlim
  rw [← heq]
  exact tendsto_atTop_iSup monoFB
