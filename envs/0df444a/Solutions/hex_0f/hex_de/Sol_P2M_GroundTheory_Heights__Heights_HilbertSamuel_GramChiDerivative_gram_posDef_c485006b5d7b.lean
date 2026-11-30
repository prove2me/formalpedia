-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_gram_posDef_c485006b5d7b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:42:46.406134+00:00
-- url     : https://prove2.me/submissions/17bbad95-2bf4-488a-812f-c06c7092a6bd

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
import Theorems.hex_17.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_integral_ptInner_sum_07cd54474ed1
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_7c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_7e.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralOfBergman_integral_ptInner_self_a661f0a447f4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
theorem _root_.solution (W : Weight L) (dV : SmoothVolume A) {n : ℕ}
    {V : Submodule ℂ (Fin A.n → X → ℂ)} (hV : V ≤ L.sections n) {m : ℕ}
    (e : Module.Basis (Fin m) ℂ V) :
    (gram W dV n (fun a ↦ (e a : Fin A.n → X → ℂ))).PosDef := by
  have := dV.isProb
  have hs : ∀ a, (e a : Fin A.n → X → ℂ) ∈ L.sections n := fun a ↦ hV (e a).2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, gram, Matrix.of_apply, Complex.star_def]
    rw [← integral_conj]
    congr 1
    funext x
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  · set v : V := ∑ a, conj (y a) • e a with hv
    have hv0 : v ≠ 0 := by
      intro h0
      have h := (Fintype.linearIndependent_iff.1 e.linearIndependent) (fun a ↦ conj (y a)) h0
      exact hy (funext fun a ↦ by simpa using h a)
    have hvs : (v : Fin A.n → X → ℂ) = ∑ a, conj (y a) • (e a : Fin A.n → X → ℂ) := by
      simp [hv]
    have hpos := sectionL2NormSq_pos W dV (hV v.2) (by simpa using hv0)
    have key : star y ⬝ᵥ (gram W dV n (fun a ↦ (e a : Fin A.n → X → ℂ)) *ᵥ y) =
        ((sectionL2NormSq W dV n v : ℝ) : ℂ) := by
      rw [← integral_ptInner_self, hvs]
      have h := integral_ptInner_sum W dV (fun _ ↦ 1) continuous_const (fun a ↦ conj (y a))
        (fun a ↦ conj (y a)) _ hs
      simp only [one_mul, Complex.conj_conj] at h
      rw [h]
      simp only [dotProduct, Matrix.mulVec, gram, Matrix.of_apply, Pi.star_apply,
        Complex.star_def, Finset.mul_sum, ptInner]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [key]
    exact Complex.zero_lt_real.2 hpos
end GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
