-- Prove2me | Definitions.hex_a7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWordConjugatesLeviUnipotent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWordConjugatesLeviUnipotent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:25.518709+00:00
-- url     : https://prove2.me/theorems/a77eef99-835e-53fb-90aa-b830e3a7db5f
-- title:
--   Long Word Conjugates Levi Unipotent
-- statement:
--   Definitions and structural lemmas for Long Word Conjugates Levi Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LongWordConjugatesLeviUnipotent.lean

import Mathlib
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LongWConjApply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_SmGL_stdBlocks_val
import Theorems.hex_45.hex_99.Thm_GlobalTheory_WhitHered_longW_conj_apply
import Theorems.hex_b8.hex_09.Thm_GlobalTheory_WhitHered_revPlace_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.WhitHered Matrix
namespace GlobalTheory.WhitHered
theorem longW_conj_leviEmb_mem_unipB {k : Type} [Field k] {N c : ℕ} {m : Fin c → ℕ} (hN : ∑ a, m a = N)
    (t : Levi k fun a => Fin (m a)) (ht : ∀ a, t a ∈ unipB k (Fin (m a))) :
    (longW m hN k)⁻¹ * leviEmb k (stdBlocks m hN) t * longW m hN k ∈ unipB k (Fin N) := by
  set e' := stdBlocks (fun b => m (Fin.revPerm b)) (sum_rev_eq m hN) with he'
  have key : ∀ (b b' : Fin c) (i' : Fin (m (Fin.revPerm b))) (j' : Fin (m (Fin.revPerm b'))),
      (((longW m hN k)⁻¹ * leviEmb k (stdBlocks m hN) t * longW m hN k : GL (Fin N) k) :
        Matrix (Fin N) (Fin N) k) (e' ⟨b, i'⟩) (e' ⟨b', j'⟩) =
      (leviEmb k (stdBlocks m hN) t : Matrix (Fin N) (Fin N) k)
        (stdBlocks m hN ⟨Fin.revPerm b, i'⟩) (stdBlocks m hN ⟨Fin.revPerm b', j'⟩) := by
    intro b b' i' j'
    rw [longW_conj_apply, he', revPlace_apply, revPlace_apply]
  rw [mem_unipB]
  constructor
  · intro i j hji
    obtain ⟨⟨b, i'⟩, rfl⟩ := e'.surjective i
    obtain ⟨⟨b', j'⟩, rfl⟩ := e'.surjective j
    rw [key]
    by_cases hb : b = b'
    · subst hb
      rw [leviEmb_apply_same]
      have hlt : j' < i' := by
        have h1 := stdBlocks_val (fun b => m (Fin.revPerm b)) (sum_rev_eq m hN) b i'
        have h2 := stdBlocks_val (fun b => m (Fin.revPerm b)) (sum_rev_eq m hN) b j'
        have : ((e' ⟨b, j'⟩ : Fin N) : ℕ) < (e' ⟨b, i'⟩ : Fin N) := hji
        rw [he', h1, h2] at this
        exact Fin.lt_def.2 (by omega)
      exact ((mem_unipB k).1 (ht (Fin.revPerm b))).1 i' j' hlt
    · exact leviEmb_apply_ne k (stdBlocks m hN) t (fun h => hb (Fin.revPerm.injective h)) i' j'
  · intro i
    obtain ⟨⟨b, i'⟩, rfl⟩ := e'.surjective i
    rw [key, leviEmb_apply_same]
    exact ((mem_unipB k).1 (ht (Fin.revPerm b))).2 i'
example : ∀ {k : Type} [Field k] {N c : ℕ} {m : Fin c → ℕ} (hN : ∑ a, m a = N) (t : Levi k fun a => Fin (m a)), (∀ a, t a ∈ unipB k (Fin (m a))) → (longW m hN k)⁻¹ * leviEmb k (stdBlocks m hN) t * longW m hN k ∈ unipB k (Fin N) :=
  fun hN t ht => longW_conj_leviEmb_mem_unipB hN t ht
end GlobalTheory.WhitHered


