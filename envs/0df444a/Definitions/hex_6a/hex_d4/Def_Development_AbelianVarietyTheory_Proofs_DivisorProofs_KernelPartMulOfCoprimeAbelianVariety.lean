-- Prove2me | Definitions.hex_6a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelPartMulOfCoprimeAbelianVariety
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelPartMulOfCoprimeAbelianVariety
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:13.643191+00:00
-- url     : https://prove2.me/theorems/6ad4d1bb-195b-50c6-94d0-f6b07a7a77d2
-- title:
--   Kernel Part Mul Of Coprime Abelian Variety
-- statement:
--   Definitions and structural lemmas for Kernel Part Mul Of Coprime Abelian Variety, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelPartMulOfCoprimeAbelianVariety.lean

import Mathlib
import Definitions.hex_af.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankQuotKerIdealDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.AV.KerPart
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped CategoryTheory.MonObj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AV.KerPart
variable {k : Type} [Field k] {A B : AbVar k}
def postHom {T : Over (Sp k)} (f : A ⟶ B) : (T ⟶ A.X) →* (T ⟶ B.X) :=
  MonoidHom.mk' (fun x => x ≫ f.hom) fun x y => MonObj.mul_comp x y f.hom
end GlobalTheory.AV.KerPart


