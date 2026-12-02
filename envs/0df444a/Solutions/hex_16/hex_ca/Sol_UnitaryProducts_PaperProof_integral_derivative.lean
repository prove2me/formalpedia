-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integral_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:37.945313+00:00
-- url     : https://prove2.me/submissions/0ec4d73d-b575-4717-879a-81704217bc9b

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_36.hex_63.Thm_UnitaryProducts_Prose_hasDerivAt_log_denominator
public import Theorems.hex_03.hex_41.Thm_UnitaryProducts_Prose_log_product_rule_eq_sandwich
public import Theorems.hex_80.hex_1a.Thm_UnitaryProducts_continuousOn_walkLogResolvent
public import Theorems.hex_46.hex_e1.Thm_UnitaryProducts_hasDerivAt_integral_compact_rectangle
public import Theorems.hex_33.hex_78.Thm_UnitaryProducts_hasDerivWithinAt_ringInverse_path
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution {V D : ℝ → 𝕄} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hV : ContinuousOn V (Icc a b))
    (hD : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt V (D x) x)
    (hu : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (V x - 1))) :
    HasDerivAt (fun x ↦ walkLogIntegral (V x))
      (∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * D s * walkLogResolvent (V s) t) s := by
  have hZ := continuousOn_walkLogResolvent hV hu
  have hv : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hV.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  have hd' : ContinuousOn (fun p : ℝ × ℝ ↦ D p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hD.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
  apply hasDerivAt_integral_compact_rectangle
    (F := fun x t ↦ (V x - 1) * walkLogResolvent (V x) t)
    (F' := fun x t ↦ walkLogResolvent (V x) t * D x * walkLogResolvent (V x) t)
    hs ((hv.sub continuousOn_const).mul hZ)
    ((hZ.mul hd').mul hZ)
  intro x hx t ht
  have hden := hasDerivAt_log_denominator (u := t) (hd x hx)
  have hinv := hasDerivWithinAt_ringInverse_path (S := Set.univ)
    hden.hasDerivWithinAt (hu x ⟨hx.1.le, hx.2.le⟩ t ht)
  have hres : HasDerivAt (fun y ↦ walkLogResolvent (V y) t)
      (-t • (walkLogResolvent (V x) t * D x * walkLogResolvent (V x) t)) x := by
    simpa only [walkLogResolvent, mul_smul_comm, smul_mul_assoc, neg_smul] using
      hinv.hasDerivAt (by simp)
  refine ((((hd x hx).sub_const 1).mul hres).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [log_product_rule_eq_sandwich (V x) (D x) t (hu x ⟨hx.1.le, hx.2.le⟩ t ht)]
end UnitaryProducts.PaperProof
