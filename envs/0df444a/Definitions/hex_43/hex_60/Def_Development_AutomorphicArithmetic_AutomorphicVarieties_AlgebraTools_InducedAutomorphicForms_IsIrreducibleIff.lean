-- Prove2me | Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:31:55.276708+00:00
-- url     : https://prove2.me/theorems/4360acbd-b6b5-4855-b6f1-d4871c2d2e1d
-- title:
--   Is Irreducible Iff
-- statement:
--   Definitions and structural lemmas for Is Irreducible Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/InducedAutomorphicForms/IsIrreducibleIff.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.AlgebraTools
section Irr
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
def StableOn (ρ : Representation k G V) (H : Subgroup G) (W : Submodule k V) : Prop :=
  ∀ h ∈ H, ∀ v ∈ W, ρ h v ∈ W
def IrrOn (ρ : Representation k G V) (H : Subgroup G) : Prop :=
  ∀ W : Submodule k V, StableOn ρ H W → W = ⊥ ∨ W = ⊤
def matRep {n : Type} [Fintype n] [DecidableEq n] (r : G →* GL n k) : Representation k G (n → k) where
  toFun g := Matrix.toLin' (r g : Matrix n n k)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]
end Irr
def subst {k n : Type} [CommRing k] [Fintype n] (A : Matrix n n k) : MvPolynomial n k →ₐ[k] MvPolynomial n k :=
  MvPolynomial.aeval fun i => ∑ j, A j i • MvPolynomial.X j
end UpperTheory.V.AlgebraTools


