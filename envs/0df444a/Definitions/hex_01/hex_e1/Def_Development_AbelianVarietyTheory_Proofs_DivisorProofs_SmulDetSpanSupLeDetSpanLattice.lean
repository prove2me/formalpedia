-- Prove2me | Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulDetSpanSupLeDetSpanLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulDetSpanSupLeDetSpanLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:53:17.723393+00:00
-- url     : https://prove2.me/theorems/01e14989-130f-5172-83f1-9c3d26a690c9
-- title:
--   Smul Det Span Sup Le Det Span Lattice
-- statement:
--   Definitions and structural lemmas for Smul Det Span Sup Le Det Span Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulDetSpanSupLeDetSpanLattice.lean

import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
namespace GlobalTheory.DetColon
variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module F V] [Module (𝓞 F) V]
  [IsScalarTower (𝓞 F) F V] {d : ℕ}
end GlobalTheory.DetColon


