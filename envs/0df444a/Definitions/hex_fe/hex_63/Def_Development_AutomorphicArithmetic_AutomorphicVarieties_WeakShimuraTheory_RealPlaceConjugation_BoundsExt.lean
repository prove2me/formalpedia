-- Prove2me | Definitions.hex_fe.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_BoundsExt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_BoundsExt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T12:43:56.793485+00:00
-- url     : https://prove2.me/theorems/fe63bb45-7722-5315-8344-8928b5b4203e
-- title:
--   Bounds Ext
-- statement:
--   Definitions and structural lemmas for Bounds Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RealPlaceConjugation/BoundsExt.lean

import Definitions.hex_56.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RbUVal
import Definitions.hex_6b.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_FerreroWashington
import Definitions.hex_ad.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RealPlaceConjugation_BaseCh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Two
open scoped Classical
def sigSub {ι R : Type} {X : ι → Type} [CommRing R] (p : ∀ v, Submodule R (X v → R)) :
    Submodule R ((Σ v, X v) → R) where
  carrier := {z | ∀ v, (fun s => z ⟨v, s⟩) ∈ p v}
  add_mem' ha hb v := (p v).add_mem (ha v) (hb v)
  zero_mem' v := (p v).zero_mem
  smul_mem' c _ ha v := (p v).smul_mem c (ha v)
def sigEquiv {ι R : Type} {X : ι → Type} [CommRing R] (p : ∀ v, Submodule R (X v → R)) :
    (∀ v, p v) ≃ₗ[R] sigSub p where
  toFun f := ⟨fun x => (f x.1).1 x.2, fun v => (f v).2⟩
  invFun z v := ⟨fun s => z.1 ⟨v, s⟩, z.2 v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl


