-- Prove2me | Definitions.hex_a7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContrAtEqComapMap
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContrAtEqComapMap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:42:34.421431+00:00
-- url     : https://prove2.me/theorems/a77b4254-7e35-5ccd-b53c-01ee2681b210
-- title:
--   Contr At Eq Comap Map
-- statement:
--   Definitions and structural lemmas for Contr At Eq Comap Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ContrAtEqComapMap.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.LocalSaturationContraction
variable {B : Type*} [CommRing B]
def satAt (b : B) (P : Ideal B) [hP : P.IsPrime] : Ideal B where
  carrier := {x | ∃ s, s ∉ P ∧ s * x ∈ Ideal.span {b}}
  zero_mem' := ⟨1, (Ideal.ne_top_iff_one P).1 hP.ne_top, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hy)
  smul_mem' := by
    rintro c x ⟨s, hs, hx⟩
    refine ⟨s, hs, ?_⟩
    have : s * (c • x) = c * (s * x) := by rw [smul_eq_mul]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ hx
def contrAt (b : B) (P : Ideal B) [P.IsPrime] : Ideal B :=
  (Ideal.span {algebraMap B (Localization.AtPrime P) b}).comap
    (algebraMap B (Localization.AtPrime P))
variable (b : B) (P : Ideal B) [P.IsPrime]
end GlobalTheory.LocalSaturationContraction


