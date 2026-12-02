-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_jumpSegment_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:34.326164+00:00
-- url     : https://prove2.me/submissions/db1df4b5-3ed1-4874-b859-71e136af6024

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A B : 𝕄} {M s : ℝ}
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (hs : s ∈ J) : ‖jumpSegment A B s‖ ≤ M := by
  calc
    _ ≤ ‖(1 - s) • A‖ + ‖s • B‖ := norm_add_le _ _
    _ = (1 - s) * ‖A‖ + s * ‖B‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
    _ ≤ (1 - s) * M + s * M := add_le_add
      (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left hB hs.1)
    _ = M := by ring
end UnitaryProducts.PaperProof
