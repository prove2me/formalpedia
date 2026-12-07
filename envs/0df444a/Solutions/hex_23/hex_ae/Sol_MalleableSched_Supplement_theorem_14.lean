-- Prove2me | solution 1 for MalleableSched.Supplement.theorem_14
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:54:27.534654+00:00
-- url     : https://prove2.me/submissions/72374011-af3e-430e-939b-f6a9621f4439

import Mathlib
import Definitions.hex_27.hex_b8.Def_MalleableSched_Model
import Definitions.hex_9b.hex_a0.Def_MalleableSched_Supplement_ScaledMatroid

open scoped ENNReal

open MalleableSched
open MalleableSched.Supplement

/-- **Theorem 14 (Step 3b: a well-structured assignment with maximum load at most 5C).**
Fotakis, Matuschke & Papadigenopoulos, *Assigning and Scheduling Generalized Malleable Jobs under
Subadditive or Submodular Processing Speeds*, arXiv:2111.06225v2, Theorem 14, p.13: "If the
algorithm reaches Step 3b, it constructs a well-structured assignment with maximum machine load at
most 5C."

Setting as in Theorem 13 (§3, pp.10–11): matroids `F_j`, quotas `q_j > 0`, speeds
`g_j = r_j/q_j`, target `C > 0`, `t_j = ⌈q_j/C⌉`, `J1 = {t_j = 1}`, `J2 = J \ J1`, Step 1's `S¹`
and Step 2's `B`. Step 3b (p.12) orients the multigraph on `J2` with one edge
`e_i = {j : (i, j) ∈ B}` per machine `i` with `e_i ≠ ∅` so that every `j ∈ J2` has in-degree at
least `⌊t_j/2⌋`, and returns `S¹` on `J1` and `S̄²_j = {i : e_i ≠ ∅, head of e_i = j}` on `J2`.

The statement has two parts:
1. such an orientation exists;
2. for every such orientation, the returned assignment is an assignment, is well-structured, and
   has maximum load at most `5C`.

**Formalization Note.** An orientation is an optional head map `h : Fin m → Option (Fin n)` with
`h i = some j` for a `j ∈ e_i` whenever `e_i` is non-empty (`IsStep3bOrientation`). This directly
encodes that the paper chooses heads only for non-empty edges and includes the empty job set. Loads
are in `ℝ≥0∞` with `f_j(S) = q_j / r_j(S)` (`∞` when `r_j(S) = 0`); `q_j > 0` is assumed as in
Theorem 13. -/
theorem solution {n m : ℕ} (F : Fin n → Finset (Finset (Fin m))) (hF : ∀ j, IsMatroid (F j))
    (q : Fin n → ℝ) (hq : ∀ j, 0 < q j) (C : ℝ) (hC : 0 < C)
    (i1 : Fin n → Fin m) (h1 : IsStep1Output (matroidSpeed F q) (quotaCount q C) i1 C)
    (B : Finset (Fin m × Fin n)) (hB : IsStep2Output F (quotaCount q C) B) :
    (∃ h : Fin m → Option (Fin n), IsStep3bOrientation (quotaCount q C) B h) ∧
      ∀ h : Fin m → Option (Fin n), IsStep3bOrientation (quotaCount q C) B h →
        IsAssignment (step3bAssignment (quotaCount q C) i1 B h) ∧
          WellStructured (step3bAssignment (quotaCount q C) i1 B h) ∧
          maxLoad (matroidSpeed F q) (step3bAssignment (quotaCount q C) i1 B h) ≤
            ENNReal.ofReal (5 * C) := by
              classical
              set t := quotaCount q C with ht_def
              have memJS : ∀ i j, i ∈ jobSlice B j ↔ (i, j) ∈ B := by
                intro i j
                simp only [jobSlice, Finset.mem_image, Finset.mem_filter]
                constructor
                · rintro ⟨p, ⟨hp, hp2⟩, hp1⟩
                  subst hp1; subst hp2; simpa using hp
                · intro hij; exact ⟨(i, j), ⟨hij, rfl⟩, rfl⟩
              have memME : ∀ i j, j ∈ machineEdge B i ↔ (i, j) ∈ B := by
                intro i j
                simp only [machineEdge, Finset.mem_image, Finset.mem_filter]
                constructor
                · rintro ⟨p, ⟨hp, hp2⟩, hp1⟩
                  subst hp1; subst hp2; simpa using hp
                · intro hij; exact ⟨(i, j), ⟨hij, rfl⟩, rfl⟩
              have tpos : ∀ j, 1 ≤ t j := by
                intro j
                have : 0 < t j := Nat.ceil_pos.2 (div_pos (hq j) hC)
                omega
              have qle : ∀ j, q j ≤ C * t j := by
                intro j
                have h0 : q j / C ≤ (t j : ℝ) := Nat.le_ceil _
                rw [div_le_iff₀ hC] at h0
                linarith
              have sliceCard : ∀ j, (jobSlice B j).card = (B.filter (fun p => p.2 = j)).card := by
                intro j
                unfold jobSlice
                apply Finset.card_image_of_injOn
                intro x hx y hy hxy
                have hx' := (Finset.mem_filter.1 hx).2
                have hy' := (Finset.mem_filter.1 hy).2
                exact Prod.ext hxy (hx'.trans hy'.symm)
              have edgeCard : ∀ i, (machineEdge B i).card = (B.filter (fun p => p.1 = i)).card := by
                intro i
                unfold machineEdge
                apply Finset.card_image_of_injOn
                intro x hx y hy hxy
                have hx' := (Finset.mem_filter.1 hx).2
                have hy' := (Finset.mem_filter.1 hy).2
                exact Prod.ext (hx'.trans hy'.symm) hxy
              have sumSlice : ∀ X : Finset (Fin n),
                  ∑ j ∈ X, (jobSlice B j).card = (B.filter (fun p => p.2 ∈ X)).card := by
                intro X
                rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := X)]
                · apply Finset.sum_congr rfl
                  intro j hj
                  rw [sliceCard, Finset.filter_filter]
                  congr 1
                  apply Finset.filter_congr
                  intro p _
                  constructor
                  · intro h; exact ⟨h ▸ hj, h⟩
                  · intro h; exact h.2
                · intro p hp
                  exact (Finset.mem_filter.1 hp).2
              obtain ⟨hB1, hB2, hB3, hB4⟩ := hB
              have sliceEq : ∀ j, t j ≠ 1 → (jobSlice B j).card = t j := by
                have hsum : ∑ j ∈ Finset.univ.filter (fun j => t j ≠ 1), (jobSlice B j).card
                    = ∑ j ∈ Finset.univ.filter (fun j => t j ≠ 1), t j := by
                  rw [sumSlice, ← hB4]
                  congr 1
                  apply Finset.filter_true_of_mem
                  intro p hp
                  simpa using hB1 p hp
                have := (Finset.sum_eq_sum_iff_of_le (fun j hj => (hB2 j (Finset.mem_filter.1 hj).2).2)).1 hsum
                intro j hj
                exact this j (by simpa using hj)
              have sliceJ1 : ∀ j, t j = 1 → jobSlice B j = ∅ := by
                intro j hj
                apply Finset.eq_empty_of_forall_notMem
                intro i hi
                exact hB1 _ ((memJS i j).1 hi) hj
              -- Part 1 via Hall
              have part1 : ∃ h : Fin m → Option (Fin n), IsStep3bOrientation t B h := by
                let tt : (Σ j : Fin n, Fin (t j / 2)) → Finset (Fin m) := fun x => jobSlice B x.1
                have hall : ∀ s : Finset (Σ j : Fin n, Fin (t j / 2)), s.card ≤ (s.biUnion tt).card := by
                  intro s
                  set X := s.image Sigma.fst with hX
                  have h1 : s.card ≤ ∑ j ∈ X, t j / 2 := by
                    have hsub : s ⊆ X.sigma (fun j => (Finset.univ : Finset (Fin (t j / 2)))) := by
                      intro x hx
                      rw [Finset.mem_sigma]
                      exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
                    refine (Finset.card_le_card hsub).trans ?_
                    rw [Finset.card_sigma]
                    simp
                  have h2 : ∑ j ∈ X, 2 * (t j / 2) ≤ ∑ j ∈ X, (jobSlice B j).card := by
                    apply Finset.sum_le_sum
                    intro j _
                    by_cases hj : t j = 1
                    · simp [hj]
                    · rw [sliceEq j hj]; omega
                  have hU : s.biUnion tt = X.biUnion (jobSlice B) := by
                    ext i
                    simp only [Finset.mem_biUnion, hX, Finset.mem_image, tt]
                    constructor
                    · rintro ⟨x, hx, hi⟩; exact ⟨x.1, ⟨x, hx, rfl⟩, hi⟩
                    · rintro ⟨j, ⟨x, hx, rfl⟩, hi⟩; exact ⟨x, hx, hi⟩
                  have h3 : (B.filter (fun p => p.2 ∈ X)).card ≤ 2 * (X.biUnion (jobSlice B)).card := by
                    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := X.biUnion (jobSlice B))]
                    · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
                      apply Finset.sum_le_sum
                      intro i _
                      refine le_trans ?_ (hB3 i)
                      rw [edgeCard, Finset.filter_filter]
                      apply Finset.card_le_card
                      intro p hp
                      simp only [Finset.mem_filter] at hp ⊢
                      exact ⟨hp.1, hp.2.2⟩
                    · intro p hp
                      have hp' := Finset.mem_filter.1 hp
                      exact Finset.mem_biUnion.2 ⟨p.2, hp'.2, (memJS p.1 p.2).2 hp'.1⟩
                  rw [← Finset.mul_sum, sumSlice] at h2
                  rw [hU]
                  omega
                obtain ⟨f, finj, fmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tt).1 hall
                let h : Fin m → Option (Fin n) := fun i =>
                  if hx : ∃ x, f x = i then some hx.choose.1
                  else if he : (machineEdge B i).Nonempty then some he.choose else none
                refine ⟨h, ?_, ?_⟩
                · intro i he
                  by_cases hx : ∃ x, f x = i
                  · refine ⟨hx.choose.1, ?_, by simp only [h, dif_pos hx]⟩
                    rw [memME, ← memJS]
                    have := fmem hx.choose
                    rw [hx.choose_spec] at this
                    exact this
                  · exact ⟨he.choose, he.choose_spec, by simp only [h, dif_neg hx, dif_pos he]⟩
                · intro j _
                  have hinj : Function.Injective (fun k : Fin (t j / 2) => f ⟨j, k⟩) := by
                    intro a b hab
                    have := finj hab
                    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
                    exact this
                  calc t j / 2 = ((Finset.univ : Finset (Fin (t j / 2))).image (fun k => f ⟨j, k⟩)).card := by
                        rw [Finset.card_image_of_injective _ hinj]; simp
                    _ ≤ _ := by
                        apply Finset.card_le_card
                        intro i hi
                        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
                        obtain ⟨k, rfl⟩ := hi
                        have hx : ∃ x, f x = f ⟨j, k⟩ := ⟨_, rfl⟩
                        have hm : f ⟨j, k⟩ ∈ jobSlice B j := fmem ⟨j, k⟩
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        refine ⟨⟨j, (memME _ _).2 ((memJS _ _).1 hm)⟩, ?_⟩
                        simp only [h, dif_pos hx]
                        have := finj hx.choose_spec
                        rw [this]
              refine ⟨part1, ?_⟩
              intro h hh
              obtain ⟨hh1, hh2⟩ := hh
              set S := step3bAssignment t i1 B h with hS
              have SJ2 : ∀ j, t j ≠ 1 → S j = Finset.univ.filter (fun i => (machineEdge B i).Nonempty ∧ h i = some j) := by
                intro j hj
                simp only [hS, step3bAssignment, if_neg hj]
              have SJ1 : ∀ j, t j = 1 → S j = {i1 j} := by
                intro j hj
                simp only [hS, step3bAssignment, if_pos hj]
              have SJ2sub : ∀ j, t j ≠ 1 → S j ⊆ jobSlice B j := by
                intro j hj i hi
                rw [SJ2 j hj] at hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                obtain ⟨j', hj', hj'e⟩ := hh1 i hi.1
                rw [hi.2] at hj'e
                cases hj'e
                exact (memJS _ _).2 ((memME _ _).1 hj')
              have SJ2card : ∀ j, t j ≠ 1 → t j / 2 ≤ (S j).card := by
                intro j hj
                rw [SJ2 j hj]; exact hh2 j hj
              refine ⟨?_, ?_, ?_⟩
              · intro j
                by_cases hj : t j = 1
                · rw [SJ1 j hj]; exact Finset.singleton_nonempty _
                · have := SJ2card j hj
                  have := tpos j
                  apply Finset.card_pos.1
                  omega
              · intro i j j' hi hc hi' hc'
                have hj : t j ≠ 1 := by
                  intro hj; rw [SJ1 j hj] at hc; simp at hc
                have hj' : t j' ≠ 1 := by
                  intro hj; rw [SJ1 j' hj] at hc'; simp at hc'
                rw [SJ2 j hj] at hi
                rw [SJ2 j' hj'] at hi'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
                have := hi.2.symm.trans hi'.2
                exact Option.some_injective _ this
              · have bound2 : ∀ j, t j ≠ 1 → procTime (matroidSpeed F q) j (S j) ≤ ENNReal.ofReal (3 * C) := by
                  intro j hj
                  have hmem : S j ∈ F j := (hF j).2.1 _ (hB2 j hj).1 _ (SJ2sub j hj)
                  have hr : (S j).card ≤ rank (F j) (S j) := by
                    unfold rank
                    exact Finset.le_sup (f := Finset.card)
                      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (subset_refl _), hmem⟩)
                  have hc := SJ2card j hj
                  have ht := tpos j
                  have h3 : t j ≤ 3 * rank (F j) (S j) := by omega
                  have hrpos : 0 < rank (F j) (S j) := by omega
                  have hrR : (0 : ℝ) < rank (F j) (S j) := by exact_mod_cast hrpos
                  have h3R : (t j : ℝ) ≤ 3 * rank (F j) (S j) := by exact_mod_cast h3
                  unfold procTime matroidSpeed
                  have hpos : 0 < (rank (F j) (S j) : ℝ) / q j := div_pos hrR (hq j)
                  rw [← ENNReal.ofReal_inv_of_pos hpos, inv_div]
                  apply ENNReal.ofReal_le_ofReal
                  rw [div_le_iff₀ hrR]
                  nlinarith [qle j]
                unfold maxLoad
                apply iSup_le
                intro i
                rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => t j = 1), Finset.filter_filter,
                  Finset.filter_filter]
                have e1 : ∑ j ∈ Finset.univ.filter (fun j => i ∈ S j ∧ t j = 1), procTime (matroidSpeed F q) j (S j)
                    = ∑ j ∈ Finset.univ.filter (fun j => t j = 1 ∧ i1 j = i), procTime (matroidSpeed F q) j {i} := by
                  apply Finset.sum_congr
                  · apply Finset.filter_congr
                    intro j _
                    constructor
                    · rintro ⟨hi, hj⟩
                      rw [SJ1 j hj, Finset.mem_singleton] at hi
                      exact ⟨hj, hi.symm⟩
                    · rintro ⟨hj, hi⟩
                      rw [SJ1 j hj, Finset.mem_singleton]
                      exact ⟨hi.symm, hj⟩
                  · intro j hj
                    have hj' := (Finset.mem_filter.1 hj).2
                    rw [SJ1 j hj'.1, hj'.2]
                have e2 : ∑ j ∈ Finset.univ.filter (fun j => i ∈ S j ∧ ¬ t j = 1), procTime (matroidSpeed F q) j (S j)
                    ≤ ENNReal.ofReal (3 * C) := by
                  set A := Finset.univ.filter (fun j => i ∈ S j ∧ ¬ t j = 1) with hA
                  have hA1 : A.card ≤ 1 := by
                    apply Finset.card_le_one.2
                    intro a ha b hb
                    rw [hA, Finset.mem_filter] at ha hb
                    have ha2 := ha.2
                    have hb2 := hb.2
                    rw [SJ2 a ha2.2] at ha2
                    rw [SJ2 b hb2.2] at hb2
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha2 hb2
                    exact Option.some_injective _ (ha2.1.2.symm.trans hb2.1.2)
                  calc ∑ j ∈ A, procTime (matroidSpeed F q) j (S j) ≤ ∑ j ∈ A, ENNReal.ofReal (3 * C) := by
                        apply Finset.sum_le_sum
                        intro j hj
                        exact bound2 j (Finset.mem_filter.1 hj).2.2
                    _ = A.card * ENNReal.ofReal (3 * C) := by rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ 1 * ENNReal.ofReal (3 * C) := by
                        gcongr
                        exact_mod_cast hA1
                    _ = ENNReal.ofReal (3 * C) := one_mul _
                rw [e1]
                calc _ ≤ ENNReal.ofReal (2 * C) + ENNReal.ofReal (3 * C) := add_le_add (h1 i) e2
                  _ = ENNReal.ofReal (5 * C) := by
                    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
                    ring_nf
