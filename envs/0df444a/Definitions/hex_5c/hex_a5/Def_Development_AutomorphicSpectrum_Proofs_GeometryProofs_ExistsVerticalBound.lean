-- Prove2me | Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:13.123001+00:00
-- url     : https://prove2.me/theorems/5ca51e8f-2340-569e-b160-05eccca001c0
-- title:
--   Exists Vertical Bound
-- statement:
--   Definitions and structural lemmas for Exists Vertical Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Vert
section Rings
variable {Ω : Type} [Field Ω]
def satQ (S : Subring Ω) : Subring Ω where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (n : Ω) * x ∈ S}
  mul_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have := S.mul_mem ha hb
    convert this using 1
    push_cast
    ring
  one_mem' := ⟨1, one_pos, by simpa using S.one_mem⟩
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
    have := S.add_mem (S.mul_mem (natCast_mem S m) ha) (S.mul_mem (natCast_mem S n) hb)
    convert this using 1
    push_cast
    ring
  zero_mem' := ⟨1, one_pos, by simpa using S.zero_mem⟩
  neg_mem' := by
    rintro a ⟨n, hn, ha⟩
    exact ⟨n, hn, by simpa using S.neg_mem ha⟩
end Rings
section Charts
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end Charts
end GlobalTheory.CompanionTheory.Ar.Vert


