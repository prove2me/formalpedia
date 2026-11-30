-- Prove2me | Definitions.hex_3c.hex_91.Def_KCF_Norm_K
-- name    : KCF_Norm_K
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:14:47.847046+00:00
-- url     : https://prove2.me/theorems/3c91b8fe-ec5b-4429-909f-2d6900946987
-- title:
--   Normalization program: facts about the final state and the output lists
-- statement:
--   The final state $t_{\mathrm{fin}}$ is reached from the initial state by steps of rule (ii), is terminal, and has lists contained in the original lists; and list-level facts about the output prefix and the per-vertex sorted lists.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_55.hex_e6.Def_KCF_Norm_J

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance)

theorem iter_facts (t0 : PropState I.n) (hsub0 : ∀ w, t0.L w ⊆ I.L w) : ∀ j, j ≤ R I t0 →
    PropReach I.G t0 j ((nxt I)^[j] t0) ∧ R I ((nxt I)^[j] t0) + j = R I t0 ∧
    ∀ w, ((nxt I)^[j] t0).L w ⊆ I.L w
  | 0, _ => ⟨rfl, by simp, hsub0⟩
  | j + 1, h => by
    obtain ⟨h1, h2, h3⟩ := iter_facts t0 hsub0 j (by omega)
    have hl : Live I ((nxt I)^[j] t0) := by
      by_contra hc; rw [R_dead I _ hc] at h2; omega
    rw [Function.iterate_succ_apply']
    refine ⟨⟨_, h1, nxt_step I _ hl⟩, by have := R_live I _ hl; omega, fun w => ?_⟩
    obtain ⟨c, _, hn⟩ := nxt_live I _ hl
    rw [hn]; exact (stepSt_sub I _ _ c w).trans (h3 w)

theorem runF_reach (t0 : PropState I.n) (hsub0 : ∀ w, t0.L w ⊆ I.L w) :
    PropReach I.G t0 (R I t0) (runF I t0) := (iter_facts I t0 hsub0 _ le_rfl).1

theorem runF_terminal (t0 : PropState I.n) (hsub0 : ∀ w, t0.L w ⊆ I.L w) : (runF I t0).IsTerminal := by
  have h := (iter_facts I t0 hsub0 _ le_rfl).2.1
  rw [terminal_iff]; intro hl
  have := R_live I _ hl; unfold runF at this; omega

theorem runF_sub (t0 : PropState I.n) (hsub0 : ∀ w, t0.L w ⊆ I.L w) : ∀ w, (runF I t0).L w ⊆ I.L w :=
  (iter_facts I t0 hsub0 _ le_rfl).2.2

theorem tfin_reach : PropReach I.G (PropState.init I.L) (R I (PropState.init I.L)) (tfin I) :=
  runF_reach I _ (fun _ => le_rfl)

theorem tfin_terminal : (tfin I).IsTerminal := runF_terminal I _ (fun _ => le_rfl)

theorem tfin_sub : ∀ w, (tfin I).L w ⊆ I.L w := runF_sub I _ (fun _ => le_rfl)

noncomputable def tLN (t : PropState I.n) (v : ℕ) : Finset ℕ := if h : v < I.n then t.L ⟨v, h⟩ else ∅

noncomputable def blkN (t : PropState I.n) (v : ℕ) : List ℤ :=
  if h : v < I.n then (if (⟨v, h⟩ : Fin I.n) ∈ t.S then 1 :: encFinset (t.L ⟨v, h⟩) else [0]) else []

noncomputable def pref (t : PropState I.n) (j : ℕ) : List ℤ := 1 :: (List.range j).flatMap (blkN I t)

noncomputable def EL (t : PropState I.n) (v k : ℕ) : List ℤ :=
  ((List.range k).filter (fun i => colN I v i ∈ tLN I t v)).map (fun i => ((colN I v i : ℕ) : ℤ))

theorem pref_succ (t : PropState I.n) (j : ℕ) : pref I t (j + 1) = pref I t j ++ blkN I t j := by
  simp [pref, List.range_succ, List.flatMap_append]

theorem pref_n (t : PropState I.n) (h : ¬ t.HasEmpty) : pref I t I.n = encOutcome t := by
  unfold pref encOutcome
  rw [if_neg h]; congr 1
  rw [← flatMap_finRange]
  congr 1; funext v; simp [blkN, v.isLt]

theorem EL_succ (t : PropState I.n) (v k : ℕ) :
    EL I t v (k + 1) = EL I t v k ++
      (if colN I v k ∈ tLN I t v then [((colN I v k : ℕ) : ℤ)] else []) := by
  unfold EL
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : colN I v k ∈ tLN I t v <;> simp [h]

theorem EL_len (t : PropState I.n) (v k : ℕ) : (EL I t v k).length ≤ k := by
  unfold EL; rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem range_map_colN (v : ℕ) : (List.range (szN I v)).map (colN I v) = (LN I v).sort (· ≤ ·) := by
  apply List.ext_getElem
  · simp [szN]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, colN]
    rw [List.getD_eq_getElem]

theorem EL_full (t : PropState I.n) (v : ℕ) (hv : v < I.n) (hsub : t.L ⟨v, hv⟩ ⊆ I.L ⟨v, hv⟩) :
    EL I t v (szN I v) = ((t.L ⟨v, hv⟩).sort (· ≤ ·)).map (fun x => ((x : ℕ) : ℤ)) := by
  unfold EL
  have htl : tLN I t v = t.L ⟨v, hv⟩ := by simp [tLN, hv]
  have e1 : ((List.range (szN I v)).filter (fun i => colN I v i ∈ tLN I t v)).map (colN I v) =
      ((LN I v).sort (· ≤ ·)).filter (fun x => x ∈ tLN I t v) := by
    rw [← range_map_colN, List.filter_map]; rfl
  have e2 : ((LN I v).sort (· ≤ ·)).filter (fun x => x ∈ tLN I t v) = (t.L ⟨v, hv⟩).sort (· ≤ ·) := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    · exact ((Finset.sortedLT_sort _).pairwise).filter _
    · exact (Finset.sortedLT_sort _).pairwise
    · intro a
      simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq, htl]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [LN_val I v hv]; exact hsub h, h⟩
  rw [show (fun i => ((colN I v i : ℕ) : ℤ)) = (fun x : ℕ => (x : ℤ)) ∘ colN I v from rfl,
    ← List.map_map, e1, e2]

theorem blkN_len (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w) (v : ℕ) :
    (blkN I t v).length ≤ 2 + szN I v := by
  unfold blkN; split_ifs with h1 h2
  · rw [List.length_cons, length_encFinset]
    have := Finset.card_le_card (hsub ⟨v, h1⟩)
    rw [szN, LN_val I v h1]; omega
  · simp only [List.length_singleton]; omega
  · simp

theorem pref_len (t : PropState I.n) (hsub : ∀ w, t.L w ⊆ I.L w) :
    ∀ j, (pref I t j).length + offN I 0 ≤ 1 + j + offN I j
  | 0 => by simp [pref]
  | j + 1 => by
    rw [pref_succ, List.length_append, offN_succ]
    have := pref_len t hsub j
    have := blkN_len I t hsub j
    omega

end KColoringFaster.ListBootstrap.Norm


