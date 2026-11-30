-- Prove2me | Definitions.hex_22.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepRangeInc
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepRangeInc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:35:03.245138+00:00
-- url     : https://prove2.me/theorems/225c7ed7-a0ed-50b7-b454-6d28c4df3c40
-- title:
--   ISup Indep Range Inc
-- statement:
--   Definitions and structural lemmas for ISup Indep Range Inc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ISupIndepRangeInc.lean

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerRealizeEqZero
import Definitions.hex_8c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGramComp
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalMulVecApply
import Definitions.hex_0a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegAddLeDegOfIdealSmulLe
import Definitions.hex_49.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramFrameEmbeddingMatrixNormOfVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
namespace GlobalTheory.SumSlope
variable {K : Type} [Field K] [NumberField K] {O : Type} [Fintype O] [DecidableEq O] {ι : O → Type}
  [∀ o, Fintype (ι o)] [∀ o, DecidableEq (ι o)]
def sumNorm (Y : ∀ o, (K →+* ℂ) → Matrix (ι o) (ι o) ℂ) (σ : K →+* ℂ) (x : ∀ o, ι o → K) : ℝ :=
  Real.sqrt (∑ o, matNorm (Y o) σ (x o) ^ 2)
abbrev inc (o : O) : (ι o → K) →ₗ[K] (∀ o, ι o → K) := LinearMap.single K (fun o => ι o → K) o
variable (Y : ∀ o, (K →+* ℂ) → Matrix (ι o) (ι o) ℂ)
end GlobalTheory.SumSlope
end


