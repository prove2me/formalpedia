-- Prove2me | solution 1 for QMaxCutBeyond.TwoQubit.eq_27
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:11:43.794094+00:00
-- url     : https://prove2.me/submissions/4ec09eaa-4708-43ab-9988-a626ced2b668

import Definitions.hex_1a.hex_95.Def_QMaxCutBeyond_TwoQubit_Setting
import Theorems.hex_d4.hex_ac.Thm_QMaxCutBeyond_TwoQubit_eq_25
import Theorems.hex_c1.hex_0b.Thm_QMaxCutBeyond_TwoQubit_eq_26
import Theorems.hex_5f.hex_85.Thm_QMaxCutBeyond_TwoQubit_eq_24
import Theorems.hex_d4.hex_6d.Thm_QMaxCutBeyond_TwoQubit_weighted_eq_15

open QMaxCutBeyond.TwoQubit
noncomputable section
set_option maxHeartbeats 800000

private lemma basis_product {n : ℕ} (s : Config n) : IsOneTwoProduct (basisState s) := by
  refine ⟨id, (fun i t => if t = s i then 1 else 0), fun _ _ _ => 0,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro i _; obtain h|h := (show s i = 0 ∨ s i = 1 by omega) <;> simp [h]
  · simp
  · funext x
    by_cases h : x = s
    · simp [h, basisState, blockState]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      simp only [basisState, if_neg h, blockState, id_eq, if_true]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {M : Finset (Sym2 (Fin n))}

private lemma partner_mem (M : Finset (Sym2 (Fin n))) (i : Fin n)
    (h : matchPartner M i ≠ i) : s(i, matchPartner M i) ∈ M := by
  unfold matchPartner at *
  split
  · exact (Classical.choose_spec ‹∃ j, j ≠ i ∧ s(i, j) ∈ M›).2
  · simp_all

private lemma partner_eq (hM : IsEdgeMatching M) {i j : Fin n} (h : i ≠ j)
    (hm : s(i,j) ∈ M) : matchPartner M i = j := by
  have hx : ∃ k, k ≠ i ∧ s(i,k) ∈ M := ⟨j, h.symm, hm⟩
  have he : s(i, hx.choose) = s(i, j) := by
    by_contra hn
    exact hM _ hx.choose_spec.2 _ hm hn i (by simp) (by simp)
  rw [matchPartner, dif_pos hx]
  exact (Sym2.eq_iff.mp he).elim (fun e => e.2) (fun e => False.elim (h e.1))

private lemma partner_inv (hM : IsEdgeMatching M) (i : Fin n) :
    matchPartner M (matchPartner M i) = i := by
  by_cases h : matchPartner M i = i
  · rw [h,h]
  · exact partner_eq hM h (by rw [Sym2.eq_swap]; exact partner_mem M i h)

private lemma fixed_free (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    (i : Fin n) (hi : matchPartner M i = i) : i ∈ uncovered M := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro e he hi'
  induction e using Sym2.ind with
  | _ a b =>
    have h := G.ne_of_adj (G.mem_edgeFinset.mp (hMG he))
    rcases Sym2.mem_iff.mp hi' with h' | h'
    · subst i; exact h (hi.symm.trans (partner_eq hM h he))
    · subst i; exact h.symm (hi.symm.trans (partner_eq hM h.symm (by rw [Sym2.eq_swap]; exact he)))

private lemma sing_norm (u v : Fin 2) :
    ‖singletAmp u v‖ ^ 2 = if u = v then 0 else (1/2:ℝ) := by
  fin_cases u <;> fin_cases v <;>
    norm_num [singletAmp, inv_pow, Real.sq_sqrt, sq_abs, one_div]

private lemma matching_product (hMG : M ⊆ G.edgeFinset) (hM : IsEdgeMatching M)
    (z : ↥(uncovered M) → Fin 2) : IsOneTwoProduct (matchingState M z) := by
  refine ⟨matchPartner M, (fun i s => if h : i ∈ uncovered M then
    (if s = z ⟨i,h⟩ then 1 else 0) else 0), fun _ => singletAmp, partner_inv hM, ?_, ?_, rfl⟩
  · intro i hi
    have hiu := fixed_free hMG hM i hi
    simp only [dif_pos hiu]
    obtain h|h := (show z ⟨i,hiu⟩ = 0 ∨ z ⟨i,hiu⟩ = 1 by omega) <;> simp [h]
  · intro i _
    norm_num [Fin.sum_univ_two, sing_norm]

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (hw : ∀ e, 0 ≤ w e)
    (M F : Finset (Sym2 (Fin n))) (hMG : M ⊆ G.edgeFinset) (hFG : F ⊆ G.edgeFinset)
    (hM : IsEdgeMatching M) (hF : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).IsAcyclic)
    (hsum : ∑ v, maxIncident G w v = ∑ e ∈ M, w e + ∑ e ∈ F, w e) :
    ∃ φ : Config n → ℂ, IsOneTwoProduct φ ∧ ∀ ψ : Config n → ℂ, IsUnitState ψ →
      max (2 * ∑ e ∈ F, w e)
          (max (3 * ∑ e ∈ M, w e + totalWeight G w)
            ((4 * totalWeight G w + ∑ e ∈ F, w e + ∑ e ∈ M, w e) / 3)) *
          energy (hamiltonian G w) ψ ≤
        (2 * totalWeight G w + ∑ e ∈ F, w e + ∑ e ∈ M, w e) * energy (hamiltonian G w) φ := by
  let m := ∑ e ∈ M, w e
  let f := ∑ e ∈ F, w e
  let W := totalWeight G w
  let D := 2 * W + f + m
  let E := energy (hamiltonian G w)
  have hm : 0 ≤ m := Finset.sum_nonneg fun e _ => hw e
  have hf : 0 ≤ f := Finset.sum_nonneg fun e _ => hw e
  have hW : 0 ≤ W := Finset.sum_nonneg fun e _ => hw e
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have upper (ψ : Config n → ℂ) (hψ : IsUnitState ψ) : 2 * E ψ ≤ D := by
    have hu := weighted_eq_15 G w hw ψ hψ
    rw [hsum] at hu
    change E ψ ≤ W + _ * (m + f) at hu
    dsimp only [D]; linarith
  have ha : ∃ z, 3/2 * m + 1/2 * W ≤ E (matchingState M z) := by
    have hav := eq_25 G w hw M hMG hM
    obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ
      (fun z => E (matchingState M z)) Finset.univ_nonempty
    refine ⟨z, ?_⟩
    change 3/2 * (∑ e ∈ M, w e) + 1/2 * totalWeight G w ≤ _
    rw [← hav, div_le_iff₀ (by positivity)]
    apply le_trans (Finset.sum_le_sum hz)
    simp [mul_comm]
  rcases max_choice (2 * f) (max (3 * m + W) ((4 * W + f + m) / 3)) with h1|h1
  · obtain ⟨z,hz⟩ := eq_26 G w hw F hFG hF
    refine ⟨_, basis_product z, ?_⟩
    intro ψ hψ
    rw [h1]
    change _ ≤ D * _
    linarith only [mul_le_mul_of_nonneg_right (upper ψ hψ) hf,
      mul_le_mul_of_nonneg_left hz hD]
  · rcases max_choice (3 * m + W) ((4 * W + f + m) / 3) with h2|h2
    · obtain ⟨z,hz⟩ := ha
      refine ⟨_, matching_product hMG hM z, ?_⟩
      intro ψ hψ
      rw [h1, h2]
      change _ * E ψ ≤ D * E (matchingState M z)
      linarith only [mul_le_mul_of_nonneg_right (upper ψ hψ)
        (show 0 ≤ 3 * m + W by positivity), mul_le_mul_of_nonneg_left hz hD]
    · obtain ⟨z,hz⟩ := eq_24 G w hw
      refine ⟨_, basis_product z, ?_⟩
      intro ψ hψ
      rw [h1, h2]
      specialize hz ψ hψ
      rw [hsum] at hz
      dsimp only [m,f,W]
      linarith only [hz]

