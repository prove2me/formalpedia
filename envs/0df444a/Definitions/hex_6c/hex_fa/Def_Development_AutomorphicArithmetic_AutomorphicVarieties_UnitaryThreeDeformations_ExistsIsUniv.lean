-- Prove2me | Definitions.hex_6c.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsIsUniv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsIsUniv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:30:01.800496+00:00
-- url     : https://prove2.me/theorems/6cfabf27-301b-5d83-8080-2a18a58b9126
-- title:
--   Exists Is Univ
-- statement:
--   Definitions and structural lemmas for Exists Is Univ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ExistsIsUniv.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_d4.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonMap
import Definitions.hex_6f.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_CanonEx
import Definitions.hex_57.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TriCanon
import Definitions.hex_21.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MapDiagonalRepMatrixEq
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_88.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnivEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia
section
variable {O : Type} [CommRing O] [IsLocalRing O] {R : Type} [CommRing R] [Algebra O R] [IsCO O R]
def Cut (O R : Type) [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R]
    (P : ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'], (R →ₐ[O] R') → Prop) : Prop :=
  ∃ I : Ideal R, ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f : R →ₐ[O] R'),
    P R' f ↔ ∀ x ∈ I, f x = 0
def Box {Γ : Type} [Group Γ] [TopologicalSpace Γ] (η : Γ →* ℤˣ) (Ψ : Γ →* Oˣ) (u : Γ →* GG 3 R) : Prop :=
  Red η Ψ u ∧ UnitaryThreeInertia.AdicCont (maximalIdeal R) u ∧
    ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (r : Γ →* GG 3 R'), Red η Ψ r →
      UnitaryThreeInertia.AdicCont (maximalIdeal R') r → ∃! f : R →ₐ[O] R', UnitaryThreeInertia.push f u = r
end
end UpperTheory.V.UnitaryThreeInertia


