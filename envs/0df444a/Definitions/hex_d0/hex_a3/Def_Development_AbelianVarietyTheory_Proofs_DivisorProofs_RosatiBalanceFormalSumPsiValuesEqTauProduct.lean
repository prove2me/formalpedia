-- Prove2me | Definitions.hex_d0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumPsiValuesEqTauProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumPsiValuesEqTauProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:24:24.213999+00:00
-- url     : https://prove2.me/theorems/d0a36263-6154-579e-af33-a9c4555a9d24
-- title:
--   Rosati Balance Formal Sum Psi Values Eq Tau Product
-- statement:
--   Definitions and structural lemmas for Rosati Balance Formal Sum Psi Values Eq Tau Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiBalanceFormalSumPsiValuesEqTauProduct.lean

import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.TensBalLat
open GlobalTheory.TensBal
section Calc
variable {M : Type} [CommGroup M] {α : Type}
def logHom (f : α → M) : (α →₀ ℤ) →+ Additive M :=
  Finsupp.liftAddHom fun v => zmultiplesHom (Additive M) (Additive.ofMul (f v)⁻¹)
end Calc
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}
end GlobalTheory.TensBalLat


