-- Prove2me | Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
-- name    : Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:51:44.341378+00:00
-- url     : https://prove2.me/theorems/14d0ea0e-fc67-4ce5-958c-0db737363a84
-- title:
--   Adjoin Root Of Injective
-- statement:
--   Definitions and structural lemmas for Adjoin Root Of Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AdjoinRootExtension/AdjoinRootOfInjective.lean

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
open Polynomial
namespace LateralTheory.E.AICExtPf
universe u
def MonP (R : Type u) [CommRing R] : Type u := {p : R[X] // p.Monic ∧ 0 < p.natDegree}
variable (R : Type u) [CommRing R]
def stepIdeal : Ideal (MvPolynomial (MonP R) R) :=
  Ideal.span (Set.range fun p : MonP R => p.1.eval₂ MvPolynomial.C (MvPolynomial.X p))
abbrev StepRing : Type u := MvPolynomial (MonP R) R ⧸ stepIdeal R
def stepHom : R →+* StepRing R := algebraMap R (StepRing R)
end LateralTheory.E.AICExtPf


