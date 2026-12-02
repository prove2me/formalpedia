-- Prove2me | solution 1 for SharpConsist.opt_independent_of_A
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:25.795521+00:00
-- url     : https://prove2.me/submissions/e827b90c-ff6e-4dd1-bc89-3db84788d1a2

import Definitions.hex_f7.hex_59.Def_SharpConsist_fA
import Definitions.hex_dc.hex_eb.Def_SharpConsist_OPTk

set_option autoImplicit false

open SharpConsist

theorem solution (T : ℝ) (hT : T ∈ Set.Icc (7 / 5 : ℝ) (3 / 2)) (m k n : ℕ)
    (hm : 32 ≤ m) (hk : 1 ≤ k) (hn : n = (m + 1) * k) (A A' : Finset (Fin n))
    (hA : A.card = k) (hA' : A'.card = k) :
    OPTk k (fA T m k A) = OPTk k (fA T m k A') := by
  classical
  have hle (B C : Finset (Fin n)) (hBC : B.card = C.card) :
      OPTk k (fA T m k B) ≤ OPTk k (fA T m k C) := by
    obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq B C hBC
    let e' : Equiv.Perm (Fin (n + 1)) := e.viaFintypeEmbedding Fin.castSuccEmb
    have he_last : e' (Fin.last n) = Fin.last n := by
      apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
      rintro ⟨a, ha⟩
      exact Fin.castSucc_ne_last a ha
    have he_last_symm : e'.symm (Fin.last n) = Fin.last n := by
      apply e'.injective
      simp only [Equiv.apply_symm_apply, he_last]
    have he_compl : Bᶜ.map e.toEmbedding = Cᶜ := by
      rw [← he]
      ext a
      simp
    have he_embed (S : Finset (Fin n)) :
        (embedX S).map e'.toEmbedding = embedX (S.map e.toEmbedding) := by
      unfold embedX
      rw [Finset.map_map, Finset.map_map]
      congr 1
      apply Function.Embedding.ext
      intro a
      exact Equiv.Perm.viaFintypeEmbedding_apply_image e Fin.castSuccEmb a
    have he_B : (embedX B).map e'.toEmbedding = embedX C := by
      rw [he_embed, he]
    have he_Bc : (embedX Bᶜ).map e'.toEmbedding = embedX Cᶜ := by
      rw [he_embed, he_compl]
    have hvalue (U : Finset (Fin (n + 1))) :
        fA T m k C (U.map e'.toEmbedding) = fA T m k B U := by
      have hl : Fin.last n ∈ U.map e'.toEmbedding ↔ Fin.last n ∈ U := by
        simp only [Finset.mem_map_equiv, he_last_symm]
      have hB : ((U.map e'.toEmbedding) ∩ embedX C).card =
          (U ∩ embedX B).card := by
        rw [← he_B, ← Finset.map_inter, Finset.card_map]
      have hBc : ((U.map e'.toEmbedding) ∩ embedX Cᶜ).card =
          (U ∩ embedX Bᶜ).card := by
        rw [← he_Bc, ← Finset.map_inter, Finset.card_map]
      simp only [fA, hl, hB, hBc]
    unfold OPTk
    apply Finset.sup'_le
    intro U hU
    rw [← hvalue U]
    apply Finset.le_sup'
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] using hU
  exact le_antisymm (hle A A' (hA.trans hA'.symm)) (hle A' A (hA'.trans hA.symm))
