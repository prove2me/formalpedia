-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagModel.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:28.230012+00:00
-- url     : https://prove2.me/submissions/e402d7e0-2145-4918-8d49-db550c2dda8f

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_e2.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsGenericFlagSelf
import Theorems.hex_8f.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_FlagModel_gr_isGenAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.FlagModel
theorem _root_.solution {r : ℕ} (L : Lat ξ E) (T : Set (Cpt ξ)) (b₀ : Fin r → E) (h : L.IsFlagVBOn T b₀)
    (p : Cpt ξ) (hp : p ∈ T) (i : Fin r) : ∃ c, (L.gr b₀ i).IsGenAt p c := by
  obtain ⟨U, hpU, b, hF, hfr⟩ := h p hp
  have hL := hfr p hp hpU
  have hmem : b i ∈ flagStep Ω b₀ ((i : ℕ) + 1) := by
    rw [← hF]
    exact Submodule.subset_span ⟨i, Nat.lt_add_one _, rfl⟩
  have hsub : b₀ '' {k : Fin r | (k : ℕ) < (i : ℕ) + 1} ⊆
      insert (b₀ i) (b₀ '' {k : Fin r | (k : ℕ) < i}) := by
    rintro _ ⟨k, hk, rfl⟩
    rcases (Nat.lt_add_one_iff.mp hk).lt_or_eq with h' | h'
    · exact Set.mem_insert_of_mem _ ⟨k, h', rfl⟩
    · rw [Fin.ext h']
      exact Set.mem_insert _ _
  have hmem' : b i ∈ Submodule.span Ω (insert (b₀ i) (b₀ '' {k : Fin r | (k : ℕ) < i})) :=
    Submodule.span_mono hsub hmem
  rw [Submodule.span_insert] at hmem'
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨a, gr_isGenAt L b b₀ p hL hF i a ?_⟩
  rw [← hyz, add_sub_cancel_left]
  exact hz
end GlobalTheory.CompanionTheory.Ar.FlagModel
