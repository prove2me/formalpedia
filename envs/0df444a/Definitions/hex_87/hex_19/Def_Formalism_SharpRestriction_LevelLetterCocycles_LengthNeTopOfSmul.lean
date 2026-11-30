-- Prove2me | Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:37:57.774813+00:00
-- url     : https://prove2.me/theorems/87199c2d-4ed6-58dc-abec-5f472b8f974f
-- title:
--   Length Ne Top Of Smul
-- statement:
--   Definitions and structural lemmas for Length Ne Top Of Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LengthNeTopOfSmul.lean

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def satL {O R : Type} [CommRing O] [AddCommGroup R] [Module O R] (l : O) (R' : Submodule O R) : Submodule O R where
  carrier := {z | ∃ t : ℕ, l ^ t • z ∈ R'}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    rw [smul_add, pow_add]
    refine R'.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact R'.smul_mem _ hs
    · rw [mul_smul]; exact R'.smul_mem _ ht
  smul_mem' := by
    rintro c z ⟨t, ht⟩
    exact ⟨t, by rw [smul_comm]; exact R'.smul_mem c ht⟩
variable {R : Type} [AddCommGroup R] [Module O R]
abbrev Aq (O : Type) [CommRing O] (k : ℕ) := PowerSeries O ⧸ Ideal.span {(X : PowerSeries O) ^ k}
abbrev Aql (O : Type) [CommRing O] (k c : ℕ) (l : O) :=
  PowerSeries O ⧸ Ideal.span {(X : PowerSeries O) ^ k, C (l ^ c)}
theorem spanX_le (k c : ℕ) (l : O) :
    Ideal.span {(X : PowerSeries O) ^ k} ≤ Ideal.span {(X : PowerSeries O) ^ k, C (l ^ c)} :=
  Ideal.span_mono (by simp)
def red (k c : ℕ) (l : O) : Aq O k →ₐ[O] Aql O k c l := Ideal.Quotient.factorₐ O (spanX_le k c l)
section Main
variable [Module.Free O R] [Module.Finite O R]
end Main
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount


