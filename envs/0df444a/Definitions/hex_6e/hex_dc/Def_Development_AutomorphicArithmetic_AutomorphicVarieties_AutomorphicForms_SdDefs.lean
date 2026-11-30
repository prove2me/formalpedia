-- Prove2me | Definitions.hex_6e.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SdDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SdDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:23:36.97426+00:00
-- url     : https://prove2.me/theorems/6edcfd2c-e0e1-4a2b-9157-bf91a9a3a60b
-- title:
--   Sd Defs
-- statement:
--   Definitions and structural lemmas for Sd Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SdDefs.lean

import Mathlib
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 GlobalTheory.CuspRep Formalism.L2.Host
namespace UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}
def IsInvTOf (π π' : TR.CuspSub F a) : Prop :=
  ∃ e : π.V ≃ₗ[ℂ] π'.V, (∀ k φ, π'.op (.fin k) (e φ) = e (π.op (.fin (invT a (Af F) k)) φ)) ∧
    (∀ k φ, π'.op (.cpt k) (e φ) = e (π.op (.cpt k) φ)) ∧
    ∀ X φ, π'.op (.lie X) (e φ) = e (π.op (.lie (TR.toL (-(Matrix.of X)ᵀ))) φ)
def IsTwistOf (π : TR.CuspSub F a) (χ : HChar F) (π' : TR.CuspSub F a) : Prop :=
  ∃ (e : π.V ≃ₗ[ℂ] π'.V) (d : TR.Rinf F →ₗ[ℝ] ℂ),
    (∀ (z : TR.Rinf F) (u : (TR.Rinf F)ˣ), (∀ v, u.val v = Real.exp (z v)) →
      ((χ.1 (TR.infId F u) : ℂˣ) : ℂ) = Complex.exp (d z)) ∧
    (∀ k φ, π'.op (.fin k) (e φ) = ((chiDet a χ (finGL F a k) : ℂˣ) : ℂ) • e (π.op (.fin k) φ)) ∧
    (∀ k φ, π'.op (.cpt k) (e φ) =
      ((chiDet a χ (TR.infGL F a (Unitary.toUnits k)) : ℂˣ) : ℂ) • e (π.op (.cpt k) φ)) ∧
    ∀ X φ, π'.op (.lie X) (e φ) = e (π.op (.lie X) φ) + d (Matrix.of X).trace • e φ
end UpperTheory.V.Af


