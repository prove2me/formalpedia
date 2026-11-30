-- Prove2me | Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:15:51.65233+00:00
-- url     : https://prove2.me/theorems/d1839952-4ec4-44db-9105-f4a6ec8907b5
-- title:
--   Semilinear Rank Comparison
-- statement:
--   Definitions and structural lemmas for Semilinear Rank Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearRankComparison.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
namespace GlobalTheory.HodgeConjLength
section General
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]
def torsMap (f : A →ₗ[R] B) : torsion R A →ₗ[R] torsion R B :=
  f.restrict fun x hx => by
    obtain ⟨r, hr⟩ := (mem_torsion_iff x).1 hx
    refine (mem_torsion_iff _).2 ⟨r, ?_⟩
    rw [Submonoid.smul_def] at hr ⊢
    rw [← map_smul, hr, map_zero]
end General
section Rank
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B] [Module.Finite R A]
end Rank
section Twist
variable {R : Type} [CommRing R] {σ : R →+* R} {A B : Type} [AddCommGroup A]
  [Module R A] [AddCommGroup B] [Module R B]
variable [IsDomain R] [IsDiscreteValuationRing R] [Module.Free R A] [Module.Finite R A]
end Twist
end GlobalTheory.HodgeConjLength


