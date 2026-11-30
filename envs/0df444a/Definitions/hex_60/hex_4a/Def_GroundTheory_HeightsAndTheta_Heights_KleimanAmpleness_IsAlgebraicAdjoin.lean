-- Prove2me | Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAlgebraicAdjoin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:58:59.25712+00:00
-- url     : https://prove2.me/theorems/604a86e7-1839-50ae-bd99-7e1cac345ce3
-- title:
--   Is Algebraic Adjoin
-- statement:
--   Definitions and structural lemmas for Is Algebraic Adjoin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAlgebraicAdjoin.lean

import Mathlib
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
noncomputable section
namespace RatioDim
abbrev graphIdxFintype (N m : ℕ) : ∀ c, Fintype (graphIdx N m c)
  | Sum.inl () => inferInstanceAs (Fintype (Fin (N + 1)))
  | Sum.inr () => inferInstanceAs (Fintype (Fin m))
attribute [local instance] graphIdxFintype
variable {k : Type} [Field k] {N m : ℕ}
abbrev baseRen (k : Type) [Field k] (N m : ℕ) :
    Kleiman.Poly k N →ₐ[k] NumbersDVR.MRing (graphIdx N m) k :=
  rename fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ c, graphIdx N m c)
variable (W : Ideal (NumbersDVR.MRing (graphIdx N m) k))
def phi : Kleiman.Poly k N →ₐ[k] FractionRing (NumbersDVR.MRing (graphIdx N m) k ⧸ W) :=
  (IsScalarTower.toAlgHom k _ _).comp ((Ideal.Quotient.mkₐ k W).comp (baseRen k N m))
abbrev eta (b : Fin m) : FractionRing (NumbersDVR.MRing (graphIdx N m) k ⧸ W) :=
  algebraMap (NumbersDVR.MRing (graphIdx N m) k ⧸ W) _ (Ideal.Quotient.mk W (X ⟨Sum.inr (), b⟩))
abbrev bideg (d c : ℕ) : Unit ⊕ Unit → ℕ := Sum.elim (fun _ => d) (fun _ => c)
end RatioDim
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


