-- Prove2me | Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:13.602218+00:00
-- url     : https://prove2.me/theorems/4331c715-fdea-59f9-965b-982c8a9abc07
-- title:
--   Snc Pts
-- statement:
--   Definitions and structural lemmas for Snc Pts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncPts.lean

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.GeoModel
open AlgebraicGeometry CategoryTheory
open GlobalTheory.CompanionTheory.Ar.SncBase
def SncPts {X : Scheme.{0}} {Ω : Type} [Field Ω] [Algebra ℚ Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (e : ℕ)
    (B : Set (Cpt ξ)) : Prop :=
  ∀ p, Char0 ξ p → ∃ (A : Subalgebra ℚ Ω) (z : Fin e → A) (n : ℕ) (q : Ideal A),
    IsSncPatch (Pts ξ) (regAt ξ '' B) e A z n ∧ q.IsPrime ∧ IsLocAt A q (regAt ξ p)
end GlobalTheory.CompanionTheory.Ar.GeoModel


