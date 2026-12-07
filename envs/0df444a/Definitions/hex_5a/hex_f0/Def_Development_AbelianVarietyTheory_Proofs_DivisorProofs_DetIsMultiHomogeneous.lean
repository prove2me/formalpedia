-- Prove2me | Definitions.hex_5a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetIsMultiHomogeneous
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetIsMultiHomogeneous
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:52:07.261083+00:00
-- url     : https://prove2.me/theorems/5af0b20f-23e7-54db-a521-de74e3f3af88
-- title:
--   Det Is Multi Homogeneous
-- statement:
--   Definitions and structural lemmas for Det Is Multi Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetIsMultiHomogeneous.lean

import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HSShort.DetHom
section MH
variable {R : Type} [CommSemiring R] {B n : ℕ}
end MH
def cnt {B t : ℕ} (β : Fin t → Fin B) (b : Fin B) : ℕ := (Finset.univ.filter fun q => β q = b).card
end GlobalTheory.HSShort.DetHom


