-- Prove2me | Definitions.hex_c3.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsGenLev
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_IsGenLev
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T06:17:39.745007+00:00
-- url     : https://prove2.me/theorems/c30d6bb9-ec94-5dd9-821e-2eed32cb1e3a
-- title:
--   Is Gen Lev
-- statement:
--   Definitions and structural lemmas for Is Gen Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsGenLev.lean

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.D3
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.EtLev
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {V E κ : Type} [CommRing V] [Field E] [Field κ] [Algebra V E] {s : Sp V ⟶ Sp R}
def RedOne (ρ : V →+* κ) (o : Obj b N s) (g : Over.mk (spMap (algebraMap V E)) ⟶ o.A) : Prop :=
  ∃ g' : 𝟙_ (Over (Sp V)) ⟶ o.A, spMap (algebraMap V E) ≫ g'.left = g.left ∧
    spMap ρ ≫ g'.left = spMap ρ ≫ (1 : 𝟙_ (Over (Sp V)) ⟶ o.A).left
def IsGenLev (o : Obj b N s) (w : Ideal (𝓞 D.F)) (ℓ : D.La → (Over.mk (spMap (algebraMap V E)) ⟶ o.A)) : Prop :=
  (∀ x y, ℓ (x + y) = ℓ x * ℓ y) ∧ (∀ (c : D.O) x, ℓ (c • x) = ℓ x ≫ o.act.act c) ∧
    (∀ y, ℓ y = 1 ↔ y ∈ wSub D w 1) ∧
    ∀ g : Over.mk (spMap (algebraMap V E)) ⟶ o.A, KilledBy o w g → ∃ y, ℓ y = g
end UpperTheory.D3


