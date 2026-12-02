-- Prove2me | Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
-- name    : UnitaryProducts_PaperProof_UnifiedJumpsSupport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:32:46.614946+00:00
-- url     : https://prove2.me/theorems/4406c43f-43f1-55bb-ad44-22fe724caa92
-- title:
--   Unified Jumps Support
-- statement:
--   Definitions and structural lemmas for Unified Jumps Support, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedJumpsSupport.lean

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul

set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
def jumpSegment (A B : 𝕄) (s : ℝ) : 𝕄 := (1 - s) • A + s • B
theorem isHermitian_jumpSegment {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : ℝ) : (jumpSegment A B s).IsHermitian :=
  (Separation.isHermitian_real_smul hA (1 - s)).add
    (Separation.isHermitian_real_smul hB s)
end UnitaryProducts.PaperProof


