-- Prove2me | Definitions.hex_9c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductMulVecEqTransposeMulVec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotProductMulVecEqTransposeMulVec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:56:53.529595+00:00
-- url     : https://prove2.me/theorems/9c13d79c-b3f1-5bc4-bf74-8abcb0878c55
-- title:
--   Dot Product Mul Vec Eq Transpose Mul Vec
-- statement:
--   Definitions and structural lemmas for Dot Product Mul Vec Eq Transpose Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DotProductMulVecEqTransposeMulVec.lean

import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
namespace GlobalTheory.MBLow.Cl.Exp
variable {N : NumD ℂ} {g' r g : ℕ} {bX : Module.Basis (Fin r) ℤ N.X}
def asm {A : Type} (σ : Fin g ≃ Fin g' ⊕ Fin r) (u : Fin g' → A) (w : Fin r → A) : Fin g → A := fun j => Sum.elim u w (σ j)
end GlobalTheory.MBLow.Cl.Exp
end
noncomputable section
namespace GlobalTheory.MBLow.Cl.Exp
variable {N : NumD ℂ} {g' r g : ℕ} {bX : Module.Basis (Fin r) ℤ N.X}
variable (d : CD N g' r bX) (σ : Fin g ≃ Fin g' ⊕ Fin r)
end GlobalTheory.MBLow.Cl.Exp
end
noncomputable section
namespace GlobalTheory.MBLow.Cl.Exp
variable {N : NumD ℂ} {g' r g : ℕ} {bX : Module.Basis (Fin r) ℤ N.X}
variable (d : CD N g' r bX) (σ : Fin g ≃ Fin g' ⊕ Fin r)
end GlobalTheory.MBLow.Cl.Exp
end
namespace GlobalTheory.MBLow.Cl
end GlobalTheory.MBLow.Cl


