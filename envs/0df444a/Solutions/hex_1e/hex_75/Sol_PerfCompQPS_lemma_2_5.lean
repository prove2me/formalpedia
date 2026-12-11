-- Prove2me | solution 1 for PerfCompQPS.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-11T16:39:28.715325+00:00
-- url     : https://prove2.me/submissions/c4b74374-4ac1-4f36-bf64-82f175a0cddd

import Definitions.hex_81.hex_a8.Def_PerfCompQPS_Interactive

open Matrix PerfCompQPS QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PolyTimeComputable)

namespace Calibration

variable {ι P : Type}

private def branches (x y : ι × P → ℂ) (a : ι × (P × Bool)) : ℂ :=
  (if a.2.2 then y else x) (a.1, a.2.1)

private def blocks (A B : Matrix (ι × P) (ι × P) ℂ) :
    Matrix (ι × (P × Bool)) (ι × (P × Bool)) ℂ :=
  Matrix.of fun a b => if a.2.2 = b.2.2 then
    (if a.2.2 then B else A) (a.1, a.2.1) (b.1, b.2.1) else 0

private theorem blocks_mul [Fintype ι] [Fintype P] (A B C D : Matrix (ι × P) (ι × P) ℂ) :
    blocks A B * blocks C D = blocks (A * C) (B * D) := by
  ext ⟨i,p,b⟩ ⟨j,q,c⟩
  cases b <;> cases c <;> simp [blocks, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]

private theorem blocks_star (A B : Matrix (ι × P) (ι × P) ℂ) :
    (blocks A B)ᴴ = blocks Aᴴ Bᴴ := by
  ext ⟨i,p,b⟩ ⟨j,q,c⟩
  cases b <;> cases c <;> simp [blocks, Matrix.conjTranspose_apply]

private theorem blocks_vec [Fintype ι] [Fintype P] (A B : Matrix (ι × P) (ι × P) ℂ)
    (x y : ι × P → ℂ) :
    blocks A B *ᵥ branches x y = branches (A *ᵥ x) (B *ᵥ y) := by
  funext a
  obtain ⟨i, p, b⟩ := a
  cases b <;> simp [blocks, branches, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_bool]

variable {G : GateSet} {V : IPVerifier G} [Fintype P] [DecidableEq P]

private noncomputable def flagged (pr : Prover V P) (u v : ℂ) (huv : ‖u‖^2 + ‖v‖^2 = 1) :
    Prover V (P × Bool) where
  init p := (if p.2 then u else v) * pr.init p.1
  init_unit := by
    calc
      _ = ∑ p, (‖u‖^2 + ‖v‖^2) * ‖pr.init p‖^2 := by
        simp [Fintype.sum_prod_type, Fintype.sum_bool, norm_mul, mul_pow, add_mul]
      _ = 1 := by simp [huv, pr.init_unit]
  action j := blocks 0 (pr.action j)
  partialIsometry j := by rw [blocks_star, blocks_mul, blocks_mul, pr.partialIsometry]; simp

private theorem flag_verifier (U : Matrix V.Wire V.Wire ℂ) :
    V.liftV (P × Bool) U = blocks (V.liftV P U) (V.liftV P U) := by
  ext ⟨i,p,b⟩ ⟨j,q,c⟩
  cases b <;> cases c <;> simp [IPVerifier.liftV, blocks]

private theorem flag_prover (A : Matrix (V.Msg × P) (V.Msg × P) ℂ) :
    V.liftP (blocks 0 A) = blocks 0 (V.liftP A) := by
  ext ⟨i,p,b⟩ ⟨j,q,c⟩
  cases b <;> cases c <;> simp [IPVerifier.liftP, blocks]

private theorem flagged_state (pr : Prover V P) (u v : ℂ) (huv : ‖u‖^2 + ‖v‖^2 = 1)
    (j : ℕ) (hj : j ≤ V.rounds) :
    (flagged pr u v huv).stateBefore j =
      branches (if j = 0 then v • pr.stateBefore j else 0) (u • pr.stateBefore j) := by
  induction j with
  | zero =>
    funext a
    obtain ⟨w, p, b⟩ := a
    cases b <;> by_cases hw : w = (fun _ => false) <;>
      simp [Prover.stateBefore, flagged, branches, hw]
  | succ j ih =>
    have hj' : j < V.rounds := by omega
    simp only [Prover.stateBefore, dif_pos hj', Nat.succ_ne_zero, if_false]
    rw [ih (by omega), flag_verifier, blocks_vec]
    change V.liftP (blocks 0 (pr.action _)) *ᵥ _ = _
    rw [flag_prover, blocks_vec, Matrix.zero_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]

private theorem flagged_prob (pr : Prover V P) (u v : ℂ) (huv : ‖u‖^2 + ‖v‖^2 = 1)
    (hr : 1 ≤ V.rounds) : (flagged pr u v huv).acceptProb = ‖u‖ ^ 2 * pr.acceptProb := by
  have ht : (flagged pr u v huv).terminalState = branches 0 (u • pr.terminalState) := by
    unfold Prover.terminalState Prover.preFinalState
    rw [flagged_state _ _ _ _ _ le_rfl, if_neg (by omega), flag_verifier, blocks_vec,
      Matrix.mulVec_zero, Matrix.mulVec_smul]
  unfold Prover.acceptProb
  rw [ht]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hw : w V.output = true <;> simp [branches, hw, norm_mul, mul_pow]

theorem exact_half (hround : 1 ≤ V.rounds) (hy : V.AcceptsWith (2 / 3)) :
    V.AcceptsExactly (1 / 2) := by
  obtain ⟨P, instF, instD, pr, hp⟩ := hy
  let t : ℝ := (1 / 2) / pr.acceptProb
  have hp0 : 0 < pr.acceptProb := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by norm_num) hp0.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
  let u : ℂ := Real.sqrt t
  let v : ℂ := Real.sqrt (1-t)
  have hu : ‖u‖ ^ 2 = t := by simp [u, Real.sq_sqrt ht0]
  have hv : ‖v‖ ^ 2 = 1-t := by simp [v, Real.sq_sqrt (sub_nonneg.mpr ht1)]
  have huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by rw [hu, hv]; ring
  refine ⟨P × Bool, inferInstance, inferInstance, flagged pr u v huv, ?_⟩
  rw [flagged_prob _ _ _ _ hround, hu]
  exact div_mul_cancel₀ _ hp0.ne'

end Calibration

theorem solution (G : GateSet) (hG : IsAdmissibleGateSet G) :
    ∃ (T : Str → Str) (f : IPVerifier G → IPVerifier G),
      PolyTimeComputable T ∧ (∀ V, T V.encode = (f V).encode) ∧
      ∀ V : IPVerifier G, 1 ≤ V.rounds →
        (f V).rounds = V.rounds ∧
        (V.AcceptsWith (2 / 3) → (f V).AcceptsExactly (1 / 2)) ∧
        (V.AcceptsAllAtMost (1 / 3) → (f V).AcceptsAllAtMost (1 / 3)) := by
  exact ⟨id, id, ⟨Turing.idComputableInPolyTime id⟩, fun _ => rfl,
    fun _ hr => ⟨rfl, Calibration.exact_half hr, id⟩⟩
