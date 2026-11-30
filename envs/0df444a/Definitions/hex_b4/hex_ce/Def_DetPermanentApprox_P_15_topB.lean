-- Prove2me | Definitions.hex_b4.hex_ce.Def_DetPermanentApprox_P_15_topB
-- name    : DetPermanentApprox_P_15_topB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:57:11.550804+00:00
-- url     : https://prove2.me/theorems/b4ce3b7b-1a76-5dfb-9513-39420b7d534a
-- title:
--   Top-level real-RAM program, part 2: time and bit-length bounds
-- statement:
--   Side conditions for the top-level program: bit-length bounds for every value written along a run on rational input (polynomial in the input length for fixed $s$), the trace bound, and the running-time bound $T\le\max(2,n)^{c\,\varepsilon^{-2}\log(2/\varepsilon)^3}$ for $s=s(\varepsilon)$.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Mathlib
import Definitions.hex_49.hex_09.Def_DetPermanentApprox_P_14_topA
import Definitions.hex_ee.hex_a9.Def_DetPermanentApprox_P_13_optmath
set_option maxHeartbeats 1000000

-- ===== Sol_RAMTOP_side =====
section

/-!
RAMTOP: the phase-B side conditions for the concrete subprograms `BG.evalSub s`, `BG.expSub s`,
and the instantiation of `top_exec` with `okR = okP = True` (correctness and step count).
-/

namespace DetPermanentApprox.RAM

open SmaleNinth Stmt Function DetPermanentApprox.Main

noncomputable section

variable {n : ℕ}

/-- A nonnegative dyadic rational `N / 2^D` bounded by `2^M` is a `DyEntry e F`. -/
theorem dyEntry_of {q : ℚ} {D M e F : ℕ} (hq : Dyadic D q) (h0 : 0 ≤ q) (h1 : q ≤ 2 ^ M)
    (hD : D ≤ e) (hF : M + e ≤ F) : EV.DyEntry e F q := by
  obtain ⟨N, rfl⟩ := hq
  have he : (2 : ℚ) ^ e = 2 ^ D * 2 ^ (e - D) := by rw [← pow_add]; congr 1; omega
  refine ⟨N * 2 ^ (e - D), ?_, ?_, ?_⟩
  · push_cast; rw [he]; field_simp
  · have : (0 : ℚ) ≤ N := by
      have hpos : (0 : ℚ) < 2 ^ D := by positivity
      exact (div_nonneg_iff.1 h0).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hpos))
    have : (0 : ℤ) ≤ N := by exact_mod_cast this
    positivity
  · have hpos : (0 : ℚ) < 2 ^ D := by positivity
    rw [div_le_iff₀ hpos] at h1
    have : ((N * 2 ^ (e - D) : ℤ) : ℚ) ≤ 2 ^ F := by
      push_cast
      calc (N : ℚ) * 2 ^ (e - D) ≤ 2 ^ M * 2 ^ D * 2 ^ (e - D) := by gcongr
        _ = 2 ^ (M + e) := by rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ F := pow_le_pow_right₀ (by norm_num) hF
    exact_mod_cast this

/-- Common dyadic exponents for `C` and all iterates. -/
def eE (n p s : ℕ) : ℕ := BT.EX n p s + p
def eF (n p s : ℕ) : ℕ := BT.XF n p s + p

theorem C_dyEntry {C : Matrix (Fin n) (Fin n) ℚ} {p s : ℕ} (hC : RoundedData C p) (i j : Fin n) :
    EV.DyEntry (eE n p s) (eF n p s) (C i j) := by
  obtain ⟨k, hk⟩ := hC.2.1 i j
  refine dyEntry_of (D := p) (M := 0) ⟨k, by rw [hk]; push_cast; rfl⟩ (hC.1 i j).1
    (by simpa using (hC.1 i j).2) (by unfold eE; omega) (by unfold eF eE BT.XF; omega)

theorem x_dyEntry (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) (hk : k ≤ Alg.rounds n p s)
    (z : Vertex n) : EV.DyEntry (eE n p s) (eF n p s) ((trajectory C p s k).x z) := by
  have hd := trajectory_x_dyadic C p s k z
  obtain ⟨-, h2⟩ := trajectory_x_box C p s k z
  have := Nat.mul_le_mul_right (Alg.stepExp n p s + Alg.gradPrec n p s) hk
  exact dyEntry_of hd (trajectory_x_pos C p s k z).le h2 (by unfold eE BT.EX; omega)
    (by unfold eF eE BT.XF; omega)

/-- `PhaseBSide` for the concrete subprograms. -/
theorem phaseBSide_concrete {okR : ℝ → Prop} {okP : ℤ → Prop}
    (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) {PB : ℕ} {GB : ℝ}
    (hn : 1 ≤ n) (hCpos : ∀ i j, 0 < C i j) (hC : RoundedData C p)
    (hR : ∀ q : ℚ, rationalLength q ≤ BG.LB n s (eE n p s) (eF n p s) → okR q)
    (hPB : 64 * (n * n + 4 * n) + 70 ≤ PB) (hPBe : BG.PBe n (matrixDegree s) ≤ PB)
    (hP : ∀ z : ℤ, -(PB : ℤ) ≤ z → z ≤ PB → okP z)
    (hOK : ∀ k < Alg.rounds n p s, RoundOK okR C p s (trajectory C p s k) GB)
    (hRc : ∀ k ≤ Alg.rounds n p s, okR ((Alg.rounds n p s - k : ℕ) : ℝ))
    (hRv : okR (Alg.optValue C p s : ℝ))
    (hRk : okR ((3 * degreeCutoff s / 8 : ℚ) : ℝ)) (hRt : okR ((targetMarginal s : ℚ) : ℝ)) :
    PhaseBSide okR okP s (BG.evalSub s) (BG.expSub s) C p (BG.evalCost n s) (BG.expCost n s) GB := by
  have hCd := C_dyEntry (s := s) hC
  have hPz : ∀ z : ℤ, |z| ≤ PB → okP z := fun z hz => hP z (abs_le.1 hz).1 (abs_le.1 hz).2
  refine ⟨fun x => ∀ v, EV.DyEntry (eE n p s) (eF n p s) (x v), PB, ?_, ?_, hPB, hP,
    fun k hk v => x_dyEntry C p s k hk.le v, hOK, hRc, hRv, hRk, hRt⟩
  · exact BG.evalSub_spec C s hn hCpos hCd (fun q hq => hR q (by unfold BG.LB; omega))
      (fun z hz => hPz z (hz.trans hPBe))
  · exact BG.expSub_spec C s _ (BG.LU n s (eE n p s) (eF n p s))
      (fun x hx => BG.surrogate_len C s x hn hCpos hCd hx)
      (fun q hq => hR q (by unfold BG.LB; omega))
      (fun z h0 h1 => hP z (by omega) (by nlinarith)) hn

/-- A pointer bound covering phase B and the subprograms. -/
def PBn (n s : ℕ) : ℕ := 64 * (n * n + 4 * n) + 70 + (64 * (n + 8 * matrixDegree s + 26) ^ 2 + 200)

theorem PBn_ge (n s : ℕ) : 64 * (n * n + 4 * n) + 70 ≤ PBn n s := by unfold PBn; omega

theorem PBe_le (n s : ℕ) : BG.PBe n (matrixDegree s) ≤ (PBn n s : ℤ) := by
  unfold PBn BG.PBe; push_cast; nlinarith

/-! ### The instantiation `okR = okP = True` -/

/-- The gradient bound used for the step count. -/
def GBf (s n : ℕ) : ℝ := 2 ^ Alg.gradPrec n (Alg.precision n s) s

theorem roundOK_true (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hC : RoundedData C p) (k : ℕ) :
    RoundOK (fun _ => True) C p s (trajectory C p s k) (2 ^ Alg.gradPrec n p s) := by
  have I : Alg.OPT.Inst n p s C := ⟨hn, hs, hC⟩
  refine ⟨trivial, trivial, fun _ _ _ => ?_, fun _ => ⟨trivial, trivial⟩, fun _ _ _ _ _ _ => ?_,
    fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun z => ?_,
    fun _ _ _ => trivial⟩
  · simp [DegOK]
  · simp [CorrOK]
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Alg.gradPrec n p s)]
    have := Alg.OPT.grad_bound I (trajectory C p s k).x (trajectory_x_pos C p s k) z
    have h2 : (0 : ℝ) < 2 ^ Alg.gradPrec n p s := by positivity
    nlinarith [abs_nonneg ((Alg.gradientQ C s (trajectory C p s k).x z : ℚ) : ℝ)]

theorem valOK_true {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) :
    SC.ValOK (fun _ => True) A s := by
  refine ⟨fun M => ?_, trivial, trivial, fun M k _ => ?_, fun _ _ => trivial, fun _ _ => trivial,
    ?_, fun X Y _ i j => ?_, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  all_goals (repeat' (first | constructor | intro))

theorem topOK_true (s : ℕ) (hs : 2 ≤ s) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) :
    TopOK (fun _ => True) (fun _ => True) s (BG.evalSub s) (BG.expSub s)
      (fun n => BG.evalCost n s) (fun n => BG.expCost n s) (GBf s) A := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, fun _ _ => ⟨trivial, trivial⟩,
    fun _ _ => trivial, trivial, trivial, fun X Y hn hXY => ⟨fun _ _ => trivial, ?_⟩⟩
  obtain ⟨-, -, -, hC, hCpos, -⟩ := Alg.phaseA_correct A hA0 s |>.2 X Y hXY
  refine phaseBSide_concrete (PB := PBn n s)
    _ _ _ (by omega) hCpos hC (fun _ _ => trivial) (PBn_ge n s) (PBe_le n s) (fun _ _ _ => trivial)
    (fun k _ => roundOK_true _ _ _ hn hs hC k) (fun _ _ => trivial) trivial trivial trivial

/-- The concrete top-level program for precision parameter `s`. -/
def topS (s : ℕ) : Stmt := topProg s (phA s) (BG.evalSub s) (BG.expSub s)

/-- Its explicit step count (for `n ≥ 2`). -/
def topCostS (s n : ℕ) : ℕ :=
  topCost s (phACost s) (fun n => BG.evalCost n s) (fun n => BG.expCost n s) (GBf s) n

/-- **Correctness on the real RAM.** -/
theorem topS_exec (s : ℕ) (hs : 2 ≤ s) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) :
    ∃ σ' t, Exec (RegBound (fun _ => True) (fun _ => True)) (topS s) (initSt (matrixInput A)) σ' t ∧
      σ'.mem (-1) = Alg.algOut s A ∧ t ≤ 20 + (if 2 ≤ n then topCostS s n else 0) :=
  top_exec s (phA_spec s) (regFree_evalSub s) (regFree_expSub s) A hA0
    (fun _ => ⟨valOK_true A s, fun _ _ => trivial, fun _ _ => trivial⟩) (topOK_true s hs A hA0)

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_btround =====
section
-- RAMTOP copy of Sol_BTRACE_round.lean, re-pointed at the BGLUE copies of the RAMOPT chain.

/-!
BTRACE: the value conditions `RoundOK` of every round of phase B hold for the trace
predicate `LenLe B` (i.e. `okR` of `TraceOK B`) once `B ≥ BB n p s LG LE`, where `LG` bounds the
lengths of the gradients and `LE` the lengths of the exponential estimates in the
non-correction rounds (supplied by the evaluation subprograms).
-/

namespace DetPermanentApprox.RAM.BT
open DetPermanentApprox.Main DetPermanentApprox.RAM

noncomputable section

variable {n : ℕ}

def Lk (s : ℕ) : ℕ := rationalLength (3 * degreeCutoff s / 8 : ℚ)
def Lt (s : ℕ) : ℕ := rationalLength (targetMarginal s : ℚ)

/-- Length bound for gradients (both branches). -/
def Lg (n p s LG : ℕ) : ℕ := 2 * LD n p s + LG + 2

/-- Global length bound for the values written during the rounds of phase B. -/
def BB (n p s LG LE : ℕ) : ℕ :=
  updBound (Lg n p s LG) (Lx n p s) (Alg.gradPrec n p s) (Alg.stepExp n p s) (Alg.boxInt n p s) +
    4 * (LE + LP n p s) + 4 * LD n p s + 2 * Lk s + 2 * Lt s + 10

theorem x_dy' (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) (hk : k ≤ Alg.rounds n p s) :
    ∀ z, DyB (EX n p s) (XF n p s) ((trajectory C p s k).x z : ℝ) := x_dy C p s k hk

theorem len_x (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) (hk : k ≤ Alg.rounds n p s) (z : Vertex n) :
    LenLe (Lx n p s) ((trajectory C p s k).x z : ℝ) := by
  have := (x_dy C p s k hk z).len; unfold Lx; exact this

theorem len_deg {C : Matrix (Fin n) (Fin n) ℚ} {p s k : ℕ} (hC : RoundedData C p)
    (hk : k ≤ Alg.rounds n p s) (z : Vertex n) :
    LenLe (LD n p s) (Alg.degreeQ C (trajectory C p s k).x z : ℝ) := by
  have := (deg_dy hC (x_dy' C p s k hk) z).len
  unfold LD; exact this.mono (by omega)

theorem len_prodx (C : Matrix (Fin n) (Fin n) ℚ) (p s k : ℕ) (hk : k ≤ Alg.rounds n p s) :
    LenLe (LP n p s) ((∏ z, (trajectory C p s k).x z : ℚ) : ℝ) := by
  have := (prodx_dy (x_dy' C p s k hk)).len
  unfold LP; exact this.mono (by omega)

/-- The correction-branch gradient. -/
theorem len_grad_corr {C : Matrix (Fin n) (Fin n) ℚ} {p s k : ℕ} (hC : RoundedData C p)
    (hk : k ≤ Alg.rounds n p s) {v : Vertex n}
    (hv : Alg.correction C s (trajectory C p s k).x = some v) (z : Vertex n) :
    LenLe (2 * LD n p s) (Alg.gradientQ C s (trajectory C p s k).x z : ℝ) := by
  unfold Alg.gradientQ; rw [hv]; simp only
  split_ifs
  · simp only [Rat.cast_one]; exact LenLe.one.mono (by unfold LD; omega)
  · push_cast
    have h1 := (pairWeight_dy hC (x_dy' C p s k hk) v z).len
    have h2 := len_deg (k := k) hC hk v
    exact (h1.div h2).mono (by unfold LD at h2 ⊢; omega)

theorem len_grad {C : Matrix (Fin n) (Fin n) ℚ} {p s k LG : ℕ} (hC : RoundedData C p)
    (hk : k ≤ Alg.rounds n p s)
    (hLG : Alg.correction C s (trajectory C p s k).x = none →
      ∀ z, LenLe LG (Alg.gradientQ C s (trajectory C p s k).x z : ℝ)) (z : Vertex n) :
    LenLe (Lg n p s LG) (Alg.gradientQ C s (trajectory C p s k).x z : ℝ) := by
  cases h : Alg.correction C s (trajectory C p s k).x with
  | none => exact (hLG h z).mono (by unfold Lg; omega)
  | some v => exact (len_grad_corr hC hk h z).mono (by unfold Lg; omega)

/-- The degree stage. -/
theorem degOK {C : Matrix (Fin n) (Fin n) ℚ} {p s k B : ℕ} (hC : RoundedData C p)
    (hk : k ≤ Alg.rounds n p s) (hB : LD n p s ≤ B) {m : ℤ → ℝ}
    (hm : CRep n 0 1 C m) (hX : XRep n 2 (trajectory C p s k).x m) : DegOK (LenLe B) n m := by
  have hx := x_dy' C p s k hk
  have mx : ∀ {k'}, k' < 2 * n → DyB (EX n p s) (XF n p s) (m (addr 2 k')) :=
    fun hk' => memX hx hX hk'
  unfold LD at hB
  refine ⟨fun i hi j hj => ⟨?_, ?_, ?_⟩, fun i hi j hj => ⟨?_, ?_, ?_⟩⟩
  · exact (((memC0 hC hm hi hj).mul (mx (by omega))).len).mono (by omega)
  · exact ((((memC0 hC hm hi hj).mul (mx (by omega))).mul (mx (by omega))).len).mono (by omega)
  · unfold rowPart
    have := DyB.sum _ (j + 1) fun j' hj' =>
      ((memC0 hC hm hi (show j' < n by omega)).mul (mx (show 0 + i < 2 * n by omega))).mul
        (mx (show n + j' < 2 * n by omega))
    exact this.len.mono (by omega)
  · exact (((memC1 hC hm hi hj).mul (mx (by omega))).len).mono (by omega)
  · exact ((((memC1 hC hm hi hj).mul (mx (by omega))).mul (mx (by omega))).len).mono (by omega)
  · unfold rowPart
    have := DyB.sum _ (j + 1) fun j' hj' =>
      ((memC1 hC hm hi (show j' < n by omega)).mul (mx (show n + i < 2 * n by omega))).mul
        (mx (show 0 + j' < 2 * n by omega))
    exact this.len.mono (by omega)

theorem LenLe.two_le {L : ℕ} {v : ℝ} (h : LenLe L v) : 2 ≤ L := by
  obtain ⟨q, -, hq⟩ := h
  have : 2 ≤ rationalLength q := by
    unfold rationalLength; have := le_max_left 1 q.num.natAbs.size
    have := le_max_left 1 q.den.size; omega
  omega

theorem bVal_len {m : ℤ → ℝ} {v : ℕ} {dv : ℝ} {L1 L2 : ℕ} {k : ℕ}
    (h1 : LenLe L1 (m (addr 2 k))) (h2 : LenLe L2 dv) : LenLe (L1 + L2) (bVal m 2 v dv k) := by
  unfold bVal; split_ifs
  · exact h1.div h2
  · have := h1.two_le; exact LenLe.zero.mono (by omega)

theorem bVal_ne {m : ℤ → ℝ} {v : ℕ} {dv : ℝ} {k : ℕ} (h : bVal m 2 v dv k ≠ 0) : k = v := by
  unfold bVal at h; split_ifs at h with hk
  · exact hk
  · exact absurd rfl h

/-- The correction stage. -/
theorem corrOK {C : Matrix (Fin n) (Fin n) ℚ} {p s k B : ℕ} (hC : RoundedData C p)
    (hk : k ≤ Alg.rounds n p s) (hB : 4 * LD n p s ≤ B) {m : ℤ → ℝ}
    (hm : CRep n 0 1 C m) (hX : XRep n 2 (trajectory C p s k).x m) (v : ℕ) (hv : v < 2 * n) :
    CorrOK (LenLe B) n m v (Alg.degreeQ C (trajectory C p s k).x (vtx n v hv) : ℝ) := by
  have hx := x_dy' C p s k hk
  have mx : ∀ {k'}, k' < 2 * n → DyB (EX n p s) (XF n p s) (m (addr 2 k')) :=
    fun hk' => memX hx hX hk'
  have hd := len_deg (k := k) hC hk (vtx n v hv)
  have mxl : ∀ {k'}, k' < 2 * n → LenLe (Lx n p s) (m (addr 2 k')) := fun hk' => by
    have := (mx hk').len; unfold Lx; exact this
  have hLx : Lx n p s ≤ LD n p s := by unfold Lx LD; omega
  refine ⟨fun k' hk' => ⟨(mxl hk').mono (by omega), ((mxl hk').div hd).mono (by omega)⟩,
    fun i hi j hj => ⟨?_, ?_, ?_⟩, fun i hi j hj => ⟨?_, ?_, ?_⟩⟩
  · exact (((memC0 hC hm hi hj).mul (mx (by omega))).len).mono (by unfold LD at hB; omega)
  · have := (((memC0 hC hm hi hj).mul (mx (show 0 + i < 2 * n by omega))).len).mul
      (bVal_len (v := v) (mxl (show n + j < 2 * n by omega)) hd)
    exact this.mono (by unfold LD Lx at *; omega)
  · unfold rowPart
    refine (LenLe.sum_sparse _ (j + 1) (L := B) (by unfold LD at hB; omega) (fun j' hj' => ?_)
      (fun a ha b hb h1 h2 => ?_))
    · have := (((memC0 hC hm hi (show j' < n by omega)).mul (mx (show 0 + i < 2 * n by omega))).len).mul
        (bVal_len (v := v) (mxl (show n + j' < 2 * n by omega)) hd)
      exact this.mono (by unfold LD Lx at *; omega)
    · have e1 := bVal_ne (right_ne_zero_of_mul h1)
      have e2 := bVal_ne (right_ne_zero_of_mul h2)
      omega
  · exact (((memC1 hC hm hi hj).mul (mx (by omega))).len).mono (by unfold LD at hB; omega)
  · have := (((memC1 hC hm hi hj).mul (mx (show n + i < 2 * n by omega))).len).mul
      (bVal_len (v := v) (mxl (show 0 + j < 2 * n by omega)) hd)
    exact this.mono (by unfold LD Lx at *; omega)
  · unfold rowPart
    refine (LenLe.sum_sparse _ (j + 1) (L := B) (by unfold LD at hB; omega) (fun j' hj' => ?_)
      (fun a ha b hb h1 h2 => ?_))
    · have := (((memC1 hC hm hi (show j' < n by omega)).mul (mx (show n + i < 2 * n by omega))).len).mul
        (bVal_len (v := v) (mxl (show 0 + j' < 2 * n by omega)) hd)
      exact this.mono (by unfold LD Lx at *; omega)
    · have e1 := bVal_ne (right_ne_zero_of_mul h1)
      have e2 := bVal_ne (right_ne_zero_of_mul h2)
      omega

/-- The estimate recorded in a non-correction round. -/
def recV (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ) : ℝ :=
  (Alg.expUpper n s (Alg.surrogateValue C s (Alg.edgeW C x)) : ℝ) / ((∏ z, x z : ℚ) : ℝ)

/-- Hypothesis on the length of the exponential estimates (supplied by the `expSub` analysis). -/
def ExpLenOK (C : Matrix (Fin n) (Fin n) ℚ) (p s LE : ℕ) : Prop :=
  ∀ k < Alg.rounds n p s, Alg.correction C s (trajectory C p s k).x = none →
    LenLe LE (Alg.expUpper n s (Alg.surrogateValue C s (Alg.edgeW C (trajectory C p s k).x)) : ℝ)

/-- Hypothesis on the length of the gradients in non-correction rounds (from `evalSub`). -/
def GradLenOK (C : Matrix (Fin n) (Fin n) ℚ) (p s LG : ℕ) : Prop :=
  ∀ k < Alg.rounds n p s, Alg.correction C s (trajectory C p s k).x = none →
    ∀ z, LenLe LG (Alg.gradientQ C s (trajectory C p s k).x z : ℝ)

theorem len_recV (C : Matrix (Fin n) (Fin n) ℚ) {p s LE k : ℕ} (hk : k < Alg.rounds n p s)
    (hE : ExpLenOK C p s LE) (hc : Alg.correction C s (trajectory C p s k).x = none) :
    LenLe (LE + LP n p s) (recV C s (trajectory C p s k).x) :=
  (hE k hk hc).div (len_prodx C p s k hk.le)

/-- All recorded values have length at most `LE + LP`. -/
theorem len_best (C : Matrix (Fin n) (Fin n) ℚ) {p s LE : ℕ} (hE : ExpLenOK C p s LE) :
    ∀ k ≤ Alg.rounds n p s, ∀ b, (trajectory C p s k).best = some b →
      LenLe (LE + LP n p s) (b : ℝ) := by
  intro k
  induction k with
  | zero => intro _ b hb; simp [trajectory] at hb
  | succ k ih =>
    intro hk b hb
    rw [trajectory_succ] at hb
    cases hc : Alg.correction C s (trajectory C p s k).x with
    | some w => rw [optStep_best_some C p s _ hc] at hb; exact ih (by omega) b hb
    | none =>
      have h1 := optStep_best_none_cast C p s _ hc
      rw [hb] at h1
      have h2 : (b : ℝ) = newBest ((trajectory C p s k).best.map (fun b => (b : ℝ)))
          (recV C s (trajectory C p s k).x) := Option.some.inj h1
      rw [h2]
      have hV := len_recV C (show k < Alg.rounds n p s by omega) hE hc
      cases hb' : (trajectory C p s k).best with
      | none => exact hV
      | some b' => exact (ih (by omega) b' hb').min' hV

theorem len_best_getD (C : Matrix (Fin n) (Fin n) ℚ) {p s LE k : ℕ} (hE : ExpLenOK C p s LE)
    (hk : k ≤ Alg.rounds n p s) :
    LenLe (LE + LP n p s) (((trajectory C p s k).best.map (fun b => (b : ℝ))).getD 0) := by
  cases hb : (trajectory C p s k).best with
  | none => exact LenLe.zero.mono (by unfold LP; omega)
  | some b => exact len_best C hE k hk b hb

/-- **Every round of phase B satisfies `RoundOK` for `okR = LenLe B`, `GB = 2^gradPrec`.** -/
theorem roundOK_len {C : Matrix (Fin n) (Fin n) ℚ} {p s LG LE B : ℕ} (hC : RoundedData C p)
    (hG1 : ∀ k < Alg.rounds n p s, ∀ z, |(Alg.gradientQ C s (trajectory C p s k).x z : ℝ)| ≤ 1)
    (hLG : GradLenOK C p s LG) (hLE : ExpLenOK C p s LE) (hB : BB n p s LG LE ≤ B)
    (k : ℕ) (hk : k < Alg.rounds n p s) :
    RoundOK (LenLe B) C p s (trajectory C p s k) ((2 : ℝ) ^ Alg.gradPrec n p s) := by
  have hk' := hk.le
  have hLD : 4 * LD n p s ≤ B := by unfold BB at hB; omega
  have hLD1 : LD n p s ≤ B := by omega
  have hLP : LP n p s ≤ B := by unfold BB at hB; omega
  refine ⟨LenLe.zero.mono (by unfold LD at hLD1; omega), LenLe.one.mono (by unfold LD at hLD1; omega),
    fun m hm hX => degOK hC hk' hLD1 hm hX, fun z => ⟨(len_deg hC hk' z).mono hLD1, ?_⟩,
    fun m hm hX v hv _ => corrOK hC hk' hLD hm hX v hv,
    fun z => (len_grad hC hk' (hLG k hk) z).mono ?_, ?_, ?_, ?_, ?_⟩
  · have := (len_deg hC hk' z).sub (LenLe.rat (3 * degreeCutoff s / 8 : ℚ))
    exact this.mono (by unfold BB Lk at *; omega)
  · unfold BB updBound at hB; omega
  · intro m hX z hz
    have := (prefix_dy (x_dy' C p s k hk') hX hz).len
    have h1 : z * EX n p s ≤ 2 * n * EX n p s := Nat.mul_le_mul_right _ hz
    have h2 : z * XF n p s ≤ 2 * n * XF n p s := Nat.mul_le_mul_right _ hz
    exact this.mono (by unfold LP at hLP; omega)
  · intro hc v hv
    have hV := len_recV C hk hLE hc
    unfold recV at hV
    have hb := len_best_getD C hLE hk'
    have hBV : 4 * (LE + LP n p s) ≤ B := by unfold BB at hB; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact LenLe.zero.mono (by unfold LP at hBV; omega)
    · exact LenLe.one.mono (by unfold LP at hBV; omega)
    · exact hV.mono (by omega)
    · exact (hb.sub hV).mono (by omega)
  · intro z
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ Alg.gradPrec n p s)]
    have := hG1 k hk z
    have h2 : (0 : ℝ) < 2 ^ Alg.gradPrec n p s := by positivity
    nlinarith [abs_nonneg (Alg.gradientQ C s (trajectory C p s k).x z : ℝ)]
  · intro z v hv
    have := updVals_len (gp := Alg.gradPrec n p s) (se := Alg.stepExp n p s)
      (R := Alg.boxInt n p s) (len_grad hC hk' (hLG k hk) z) (len_x C p s k hk' z) v hv
    exact this.mono (by unfold BB at hB; omega)

end

end DetPermanentApprox.RAM.BT

end

-- ===== Sol_RAMTOP_btmain =====
section
-- RAMTOP copy of Sol_BTRACE_main.lean, re-pointed at the BGLUE copies of the RAMOPT chain.

/-!
BTRACE main: for `okR = LenLe B` (the register/memory predicate of `TraceOK B`) and
`okP z := z.natAbs.size ≤ B` (its pointer predicate), every side condition of
`RAM.phaseB_spec` other than those of `evalSub`/`expSub`, and the value conditions of
`paramProg_spec`, hold as soon as `B ≥ phaseBLen n p s LG LE`; and
`phaseBLen n p s LG LE ≤ 16 LG + 4 LE + (2^20 · 16 · 2^s · (s+1))^45 · (n+p+1)^45`.
-/

namespace DetPermanentApprox.RAM.BT
open DetPermanentApprox.Main DetPermanentApprox.RAM

noncomputable section

variable {n : ℕ}

theorem lenLe_eq (B : ℕ) : LenLe B = fun v => ∃ q : ℚ, v = (q : ℝ) ∧ rationalLength q ≤ B := rfl

theorem rl_of_len {q : ℚ} {L : ℕ} (h : LenLe L (q : ℝ)) : rationalLength q ≤ L := by
  obtain ⟨q', hq, hl⟩ := h
  have : q = q' := by exact_mod_cast hq
  rw [this]; exact hl

theorem Lk_le (s : ℕ) : Lk s ≤ 4 * s + 16 := by
  unfold Lk
  have he : ((3 * degreeCutoff s / 8 : ℚ) : ℝ) = ((3 * Dd s * Dd s : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
    have : (3 * degreeCutoff s / 8 : ℚ) = ((3 * Dd s * Dd s : ℕ) : ℚ) / 2 := by
      have h := delta_inv s
      unfold degreeCutoff
      have hd : delta s ≠ 0 := by unfold delta eta alpha; positivity
      rw [inv_eq_iff_eq_inv] at h
      rw [h]; push_cast; field_simp; ring
    rw [this]; push_cast; ring
  have hD := Dd_le s
  have h1 := LenLe.nat (N := 3 * Dd s * Dd s) (F := 2 + (4 + s + s) + (4 + s + s))
    (pw (pw (show 3 ≤ 2 ^ 2 by norm_num) hD) hD)
  have h2 := LenLe.nat (N := 2) (F := 1) (by norm_num)
  have := h1.div h2
  rw [← he] at this
  exact (rl_of_len this).trans (by omega)

theorem Lt_le (s : ℕ) : Lt s ≤ 4 * s + 20 := by
  unfold Lt
  have he : ((targetMarginal s : ℚ) : ℝ) = 1 - 1 / ((Dd s : ℕ) : ℝ) := by
    have : (targetMarginal s : ℚ) = 1 - 1 / (Dd s : ℚ) := by
      unfold targetMarginal; rw [← delta_inv, one_div, inv_inv]
    rw [this]; push_cast; ring
  have h1 := LenLe.nat (N := Dd s) (Dd_le s)
  have := LenLe.one.sub (LenLe.one.div h1)
  rw [← he] at this
  exact (rl_of_len this).trans (by omega)

/-- The pointer bound used by `phaseB_spec`. -/
def PBnd (n : ℕ) : ℕ := 64 * (n * n + 4 * n) + 70

/-- **The length bound of phase B.** `LG`: length bound of the gradients in non-correction
rounds; `LE`: length bound of the exponential estimates `expUpper(U)` (both from BGLUE). -/
def phaseBLen (n p s LG LE : ℕ) : ℕ := BB n p s LG LE + LParam n p s + PBnd n + 2

/-- **All side conditions of `phaseB_spec` (and of `paramProg_spec`) other than those of
`evalSub` / `expSub`**, for `okR = LenLe B` and `okP z := z.natAbs.size ≤ B`. -/
theorem phaseB_side {C : Matrix (Fin n) (Fin n) ℚ} {p s LG LE B : ℕ} (hC : RoundedData C p)
    (hG1 : ∀ k < Alg.rounds n p s, ∀ z, |(Alg.gradientQ C s (trajectory C p s k).x z : ℝ)| ≤ 1)
    (hLG : GradLenOK C p s LG) (hLE : ExpLenOK C p s LE) (hB : phaseBLen n p s LG LE ≤ B) :
    (∀ v ∈ ParamVals n p s, LenLe B v) ∧
    (∀ z : ℤ, -(PBnd n : ℤ) ≤ z → z ≤ PBnd n → z.natAbs.size ≤ B) ∧
    (∀ k < Alg.rounds n p s,
      RoundOK (LenLe B) C p s (trajectory C p s k) ((2 : ℝ) ^ Alg.gradPrec n p s)) ∧
    (∀ k ≤ Alg.rounds n p s, LenLe B ((Alg.rounds n p s - k : ℕ) : ℝ)) ∧
    LenLe B 0 ∧ LenLe B 1 ∧ LenLe B (Alg.optValue C p s : ℝ) ∧
    LenLe B ((3 * degreeCutoff s / 8 : ℚ) : ℝ) ∧ LenLe B ((targetMarginal s : ℚ) : ℝ) := by
  unfold phaseBLen at hB
  have hBB : BB n p s LG LE ≤ B := by omega
  have hLP : 4 * (LE + LP n p s) ≤ B := by unfold BB at hBB; omega
  have hLP2 : 2 ≤ LP n p s := by unfold LP; omega
  refine ⟨fun v hv => (paramVals_len n p s v hv).mono (by omega), ?_,
    fun k hk => roundOK_len hC hG1 hLG hLE hBB k hk, ?_, LenLe.zero.mono (by omega),
    LenLe.one.mono (by omega), ?_, ?_, ?_⟩
  · intro z h1 h2
    have : z.natAbs ≤ PBnd n := by omega
    have hs : z.natAbs.size ≤ z.natAbs := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  · intro k hk
    have h := rounds_le n p s
    have := LenLe.nat (N := Alg.rounds n p s - k) (h.trans' (Nat.sub_le _ _))
    exact this.mono (by unfold LParam at hB; omega)
  · have h := len_best_getD C hLE (le_refl (Alg.rounds n p s))
    rw [trajectory_rounds] at h
    unfold Alg.optValue
    cases hb : (Alg.optimize C p s).best with
    | none => rw [Option.getD_none, Rat.cast_zero]; exact LenLe.zero.mono (by omega)
    | some b =>
      rw [hb] at h
      show LenLe B (b : ℝ)
      exact (show LenLe (LE + LP n p s) (b : ℝ) from h).mono (by omega)
  · exact (LenLe.rat _).mono (by unfold BB Lk at hBB; omega)
  · exact (LenLe.rat _).mono (by unfold BB Lt at hBB; omega)

end

end DetPermanentApprox.RAM.BT

end

-- ===== Sol_RAMTOP_btpoly =====
section
-- RAMTOP copy of Sol_BTRACE_poly.lean, re-pointed at the BGLUE copies of the RAMOPT chain.

/-!
BTRACE: `phaseBLen` is polynomial in `n + p` with constants depending only on `s`:
`phaseBLen n p s LG LE ≤ 16 LG + 4 LE + (2^20 · Dd s)^45 · (n+p+1)^45`,
where `Dd s = 16 · 2^s · (s+1) = 1/δ(s)`.
-/

namespace DetPermanentApprox.RAM.BT
open DetPermanentApprox.Main DetPermanentApprox.RAM

noncomputable section

theorem qm {W a b i j : ℕ} (ha : a ≤ W ^ i) (hb : b ≤ W ^ j) : a * b ≤ W ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem qo {W a i k : ℕ} (hW : 1 ≤ W) (ha : a ≤ W ^ i) (hik : i ≤ k) : a ≤ W ^ k :=
  ha.trans (Nat.pow_le_pow_right hW hik)

theorem qs {W a b i j k : ℕ} (hW : 2 ≤ W) (ha : a ≤ W ^ i) (hb : b ≤ W ^ j) (hi : i < k)
    (hj : j < k) : a + b ≤ W ^ k := by
  have h1 := qo (by omega) ha (show i ≤ k - 1 by omega)
  have h2 := qo (by omega) hb (show j ≤ k - 1 by omega)
  have h3 : W ^ k = W ^ (k - 1) * W := by rw [← pow_succ]; congr 1; omega
  have h4 : W ^ (k - 1) * 2 ≤ W ^ (k - 1) * W := Nat.mul_le_mul_left _ hW
  omega

theorem pow_clog_le (N : ℕ) : 2 ^ Nat.clog 2 N ≤ 2 * N + 1 := by
  rcases Nat.lt_or_ge 1 N with hN | hN
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN
    have h2 : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) hN
    rw [Nat.pred_eq_sub_one] at h1
    have h3 : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h3]; omega
  · have : Nat.clog 2 N ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
    have h0 : Nat.clog 2 N = 0 := by omega
    rw [h0]; omega

/-- **Polynomial bound on the trace length of phase B.** -/
theorem phaseBLen_le (n p s LG LE : ℕ) :
    phaseBLen n p s LG LE ≤ 16 * LG + 4 * LE + (2 ^ 20 * Dd s) ^ 45 * (n + p + 1) ^ 45 := by
  set W := 2 ^ 20 * Dd s * (n + p + 1) with hWdef
  have h2D : 2 ^ s ≤ Dd s := by
    have : Dd s = 2 ^ s * (16 * (s + 1)) := by unfold Dd; ring
    rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hDd1 : 1 ≤ Dd s := le_trans Nat.one_le_two_pow h2D
  have hW20 : 2 ^ 20 ≤ W := by
    rw [hWdef, mul_assoc]; apply Nat.le_mul_of_pos_right; positivity
  have hW2 : 2 ≤ W := le_trans (by norm_num) hW20
  have hW1 : 1 ≤ W := by omega
  have hND : n + p + 1 ≤ W := by
    rw [hWdef]; apply Nat.le_mul_of_pos_left; positivity
  have hDW : Dd s ≤ W := by
    rw [hWdef, mul_comm (2 ^ 20) (Dd s), mul_assoc]; apply Nat.le_mul_of_pos_right; positivity
  have a1 : ∀ {a : ℕ}, a ≤ W → a ≤ W ^ 1 := fun h => by rwa [pow_one]
  have hc : ∀ {c : ℕ}, c ≤ 2 ^ 20 → c ≤ W ^ 1 := fun h => a1 (h.trans hW20)
  have hn : n ≤ W ^ 1 := a1 (by omega)
  have hnp : n + p ≤ W ^ 1 := a1 (by omega)
  have hD : Dd s ≤ W ^ 1 := a1 hDW
  have h2s : 2 ^ s ≤ W ^ 1 := a1 (h2D.trans hDW)
  have hs : s ≤ W ^ 1 := a1 ((Nat.lt_two_pow_self).le.trans (h2D.trans hDW))
  have hY : Y0 n p s ≤ W ^ 5 := by
    unfold Y0; exact qo hW1 (qm (qm (qm (qm (hc (by norm_num)) hn) hn) hnp) hD) (by norm_num)
  have hB : Alg.boxInt n p s ≤ W ^ 5 := by rw [boxInt_eq]; exact hY
  have hgr : nGrad n p s ≤ W ^ 8 := by
    unfold nGrad; exact qo hW1 (qm (qm (qm (hc (by norm_num)) h2s) hn) hB) (by norm_num)
  have hgp : Alg.gradPrec n p s ≤ W ^ 8 :=
    (Nat.clog_le_of_le_pow (self_le _)).trans hgr
  have hin : 108 * n * Alg.boxInt n p s + 32 * n ≤ W ^ 8 :=
    qs hW2 (qm (qm (hc (by norm_num)) hn) hB) (qm (hc (by norm_num)) hn) (by norm_num) (by norm_num)
  have hst : nStep n p s ≤ W ^ 10 := by
    unfold nStep; exact qo hW1 (qm (qm (hc (by norm_num)) h2s) hin) (by norm_num)
  have hse : Alg.stepExp n p s ≤ W ^ 10 :=
    (Nat.clog_le_of_le_pow (self_le _)).trans hst
  have h2se : 2 ^ Alg.stepExp n p s ≤ W ^ 12 := by
    have := pow_clog_le (nStep n p s)
    have h1 : 2 * nStep n p s + 1 ≤ W ^ 12 :=
      qs hW2 (qm (hc (by norm_num)) hst) (show 1 ≤ W ^ 0 by simp) (by norm_num) (by norm_num)
    exact this.trans h1
  have hyR : yRn n p s ≤ W ^ 26 := by
    unfold yRn
    exact qo hW1 (qm (qm (qm (qm (qm (hc (by norm_num)) hn) hY) hY) h2se)
      (qm (hc (by norm_num)) h2s)) (by norm_num)
  have hR : Alg.rounds n p s ≤ W ^ 27 := by
    rw [rounds_eq]; exact qs hW2 hyR (show 1 ≤ W ^ 0 by simp) (by norm_num) (by norm_num)
  have hsg : Alg.stepExp n p s + Alg.gradPrec n p s ≤ W ^ 11 :=
    qs hW2 hse hgp (by norm_num) (by norm_num)
  have h2B : 2 * Alg.boxInt n p s ≤ W ^ 6 := qm (hc (by norm_num)) hB
  have hEX : EX n p s ≤ W ^ 39 := by
    unfold EX; exact qs hW2 (qm hR hsg) h2B (by norm_num) (by norm_num)
  have hXF : XF n p s ≤ W ^ 40 := by
    unfold XF; exact qs hW2 hEX h2B (by norm_num) (by norm_num)
  set X := W ^ 44 with hX
  have toX : ∀ {a i : ℕ}, a ≤ W ^ i → i ≤ 44 → a ≤ X := fun h hi => qo hW1 h hi
  have xn := toX hn (by norm_num); have xnp := toX hnp (by norm_num)
  have xs := toX hs (by norm_num); have xY := toX hY (by norm_num)
  have xB := toX hB (by norm_num); have xgp := toX hgp (by norm_num)
  have xse := toX hse (by norm_num); have xEX := toX hEX (by norm_num)
  have xXF := toX hXF (by norm_num)
  have xnEX : n * EX n p s ≤ X := toX (qm hn hEX) (by norm_num)
  have xnXF : n * XF n p s ≤ X := toX (qm hn hXF) (by norm_num)
  have xnn : n * n ≤ X := toX (qm hn hn) (by norm_num)
  have hLP : LP n p s ≤ 4 * X + 2 := by
    unfold LP
    have e1 : 2 * n * EX n p s = 2 * (n * EX n p s) := by ring
    have e2 : 2 * n * XF n p s = 2 * (n * XF n p s) := by ring
    omega
  have hLk := Lk_le s; have hLt := Lt_le s
  have hfin : 2 ^ 20 * X ≤ W ^ 45 := by
    have : W ^ 45 = X * W := by rw [hX, ← pow_succ]
    rw [this, mul_comm X W]; exact Nat.mul_le_mul_right X hW20
  have hW45 : W ^ 45 = (2 ^ 20 * Dd s) ^ 45 * (n + p + 1) ^ 45 := by rw [hWdef, mul_pow]
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  rw [← hW45]
  unfold phaseBLen BB updBound Lg LParam E0 PBnd LD Lx
  omega

end

end DetPermanentApprox.RAM.BT

end

-- ===== Sol_RAMTOP_tlen =====
section

/-!
RAMTOP (trace, lengths): the length hypotheses `GradLenOK` / `ExpLenOK` of BTRACE's `phaseB_side`
for the BGLUE subprograms, with explicit bounds `LGt`, `LEt`.
-/

namespace DetPermanentApprox.RAM

open SmaleNinth Stmt Function DetPermanentApprox.Main DetPermanentApprox.Alg

noncomputable section

namespace TT

/-- Length bound on the vertex derivatives `D_z U` (synthetic run of RAMNUM's `numDer`). -/
theorem deriv_len {n e F : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ)
    (hn : 1 ≤ n) (hC : ∀ i j, 0 < C i j)
    (hCd : ∀ i c, EV.DyEntry e F (C i c)) (hxd : ∀ v, EV.DyEntry e F (x v)) (v : Vertex n) :
    rationalLength (surrogateDerivValue C s (edgeW C x) v) ≤ BG.LU n s e F := by
  set m := matrixDegree s
  set K := degreeCutoff s
  set M : ℕ → ℚ := fun j => enumSum C (edgeW C x) j 0 ∅
  set DM : ℕ → ℚ := fun j => enumCov C (edgeW C x) v j 0 ∅
  set DW : ℚ := degW C (edgeW C x) v
  have hm1 : 1 ≤ m := BG.one_le_matrixDegree s
  have hML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (M j) ≤ BG.Lev n m e F := fun j _ hj => by
    obtain ⟨⟨a, b, c⟩, -⟩ := BG.enum_written C x hCd hxd hj
    exact BG.len_of_written a b c
  have hDML : ∀ j, 1 ≤ j → j ≤ m → rationalLength (DM j) ≤ BG.Lev n m e F := fun j _ hj => by
    obtain ⟨-, h⟩ := BG.enum_written C x hCd hxd hj
    obtain ⟨a, b, c⟩ := h v
    exact BG.len_of_written a b c
  have hDWL : rationalLength DW ≤ BG.Lev n m e F := by
    have := hDML 1 le_rfl hm1
    simpa [DM, DW, EV.enumCov_one] using this
  let f : ℕ → ℝ := fun c => if c = Num.cDW then (DW : ℝ) else
    if c % 8 = 0 then (M (c / 8 - 1) : ℝ) else (DM (c / 8 - 1) : ℝ)
  let σ : St := ⟨fun _ => 0, fun _ => 0, fun a => f a.toNat⟩
  have hinj : Injective (fun c : ℕ => (c : ℤ)) := fun a b h => by simpa using h
  obtain ⟨-, -, -, -, -, hl, -⟩ := Num.numDer_exec (okR := fun _ => True) (okP := fun _ => True)
    (fun c : ℕ => (c : ℤ)) hinj (q := 0) (r1 := 0) (r2 := 1) (by decide) K m M DM DW
    (BG.Lev n m e F) (σ := σ) ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
    (fun j h1 _ => by
      have e1 : Num.cM j ≠ Num.cDW := by unfold Num.cM Num.cDW; omega
      have e3 : Num.cM j % 8 = 0 := by unfold Num.cM; omega
      have e2 : Num.cM j / 8 - 1 = j := by unfold Num.cM; omega
      simp only [σ, f, Int.toNat_natCast, if_neg e1, if_pos e3, e2])
    (fun j h1 _ => by
      have e1 : Num.cDM j ≠ Num.cDW := by unfold Num.cDM Num.cDW; omega
      have e3 : ¬ Num.cDM j % 8 = 0 := by unfold Num.cDM; omega
      have e2 : Num.cDM j / 8 - 1 = j := by unfold Num.cDM; omega
      simp only [σ, f, Int.toNat_natCast, if_neg e1, if_neg e3, e2])
    (by simp [σ, f]) hML hDML hDWL (fun _ _ => trivial) (fun _ _ => trivial)
  unfold surrogateDerivValue
  rw [BG.noEdgesQ_false C hn hC]
  exact hl

/-- The common bound `LU` at the exponents `eE`, `eF`. -/
def LUt (n s : ℕ) : ℕ := BG.LU n s (eE n (precision n s) s) (eF n (precision n s) s)

/-- Gradient length bound. -/
def LGt (n s : ℕ) : ℕ := 2 * LUt n s + 2 * rationalLength (targetMarginal s)

/-- Length bound of the exponential estimates. -/
def LEt (n s : ℕ) : ℕ := 2 * BG.expBoundL (expDegree n s) (LUt n s) (BG.csQ s)

theorem gradLenOK {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (hn : 1 ≤ n)
    (hCpos : ∀ i j, 0 < C i j) (hC : RoundedData C (precision n s)) :
    BT.GradLenOK C (precision n s) s (LGt n s) := by
  intro k hk hcorr z
  rw [gradientQ_none hcorr z, Rat.cast_sub]
  have h1 := deriv_len C s (trajectory C (precision n s) s k).x hn hCpos (C_dyEntry (s := s) hC)
    (x_dyEntry C _ s k hk.le) z
  exact BT.LenLe.sub ((BT.LenLe.rat _).mono h1) (BT.LenLe.rat _)

theorem expLenOK {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (hn : 1 ≤ n)
    (hCpos : ∀ i j, 0 < C i j) (hC : RoundedData C (precision n s)) :
    BT.ExpLenOK C (precision n s) s (LEt n s) := by
  intro k hk _
  have hU := BG.surrogate_len C s (trajectory C (precision n s) s k).x hn hCpos
    (C_dyEntry (s := s) hC) (x_dyEntry C _ s k hk.le)
  set u := surrogateValue C s (edgeW C (trajectory C (precision n s) s k).x)
  refine (BT.LenLe.rat _).mono ?_
  rw [← Num.expUp_expUpper n s u]
  have h1 := Num.len_final (expDegree n s) u (1 + 2 / 2 ^ (s + 5))
  have h2 := BG.expBound_le (N := expDegree n s) (u := u) (1 + 2 / 2 ^ (s + 5)) hU
  unfold LEt BG.csQ
  exact h1.trans (by unfold LUt; omega)

end TT

end

end DetPermanentApprox.RAM

end

-- ===== Sol_RAMTOP_trace =====
section

/-!
RAMTOP (trace): `topS s` runs under `TraceOK (Bt n N s)` on a nonnegative rational input matrix
whose entries have length at most `N` (with `n ≤ N`, `1 ≤ N`).
-/

namespace DetPermanentApprox.RAM

open SmaleNinth Stmt Function DetPermanentApprox.Main DetPermanentApprox.Alg

noncomputable section

namespace TT

/-- The slack added to the phase-A exponent bound so that one `Bnd` covers phase B. -/
def Kt (n s : ℕ) : ℕ :=
  BT.phaseBLen n (precision n s) s (LGt n s) (LEt n s) +
    BG.LB n s (eE n (precision n s) s) (eF n (precision n s) s) + PBn n s +
    64 * (n + 2) ^ 2 + n * n + 2 * n + 8

/-- The trace length bound. -/
def Bt (n N s : ℕ) : ℕ := if 2 ≤ n then SC.Bnd n N s (precision n s + Kt n s) else N + 64

theorem Bnd_add (n N s E K : ℕ) : SC.Bnd n N s (E + K) = SC.Bnd n N s E + 4 * K := by
  unfold SC.Bnd; ring

theorem N_le_Bnd (n N s E : ℕ) : N ≤ SC.Bnd n N s E := by
  have := SC.Bnd_K0 n N s E; nlinarith

theorem okP_size {B : ℕ} {z : ℤ} (h : z.natAbs ≤ B) : z.natAbs.size ≤ B :=
  (Nat.size_le.2 Nat.lt_two_pow_self).trans h

/-- BTRACE's phase-B side conditions for the rounded matrix of a successful scaling. -/
theorem side_of {n : ℕ} (s : ℕ) (hs : 2 ≤ s) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (X Y : Fin n → ℝ) (hXY : scaling A = some (X, Y)) {B : ℕ}
    (hB : BT.phaseBLen n (precision n s) s (LGt n s) (LEt n s) ≤ B) :
    let C := roundUp (scaleMatrix A X Y) (precision n s)
    (∀ i j, 0 < C i j) ∧ RoundedData C (precision n s) ∧
    (∀ v ∈ ParamVals n (precision n s) s, BT.LenLe B v) ∧
    (∀ z : ℤ, -(BT.PBnd n : ℤ) ≤ z → z ≤ BT.PBnd n → z.natAbs.size ≤ B) ∧
    (∀ k < rounds n (precision n s) s,
      RoundOK (BT.LenLe B) C (precision n s) s (trajectory C (precision n s) s k)
        ((2 : ℝ) ^ gradPrec n (precision n s) s)) ∧
    (∀ k ≤ rounds n (precision n s) s, BT.LenLe B ((rounds n (precision n s) s - k : ℕ) : ℝ)) ∧
    BT.LenLe B 0 ∧ BT.LenLe B 1 ∧ BT.LenLe B (optValue C (precision n s) s : ℝ) ∧
    BT.LenLe B ((3 * degreeCutoff s / 8 : ℚ) : ℝ) ∧ BT.LenLe B ((targetMarginal s : ℚ) : ℝ) := by
  intro C
  obtain ⟨-, -, -, hC, hCpos, -⟩ := phaseA_correct A hA0 s |>.2 X Y hXY
  have I : OPT.Inst n (precision n s) s C := ⟨hn, hs, hC⟩
  have hG1 : ∀ k < rounds n (precision n s) s, ∀ z,
      |(gradientQ C s (trajectory C (precision n s) s k).x z : ℝ)| ≤ 1 := fun k _ z =>
    OPT.grad_bound I _ (trajectory_x_pos C _ s k) z
  exact ⟨hCpos, hC, BT.phaseB_side hC hG1 (gradLenOK C s (by omega) hCpos hC)
    (expLenOK C s (by omega) hCpos hC) hB⟩

/-- All `TopOK` obligations with `okR = LenLe B`, `okP = (size ≤ B)`, for `n ≥ 2`. -/
theorem topOK_big (s : ℕ) (hs : 2 ≤ s) {n N : ℕ} (hn : 2 ≤ n) (Aq : Matrix (Fin n) (Fin n) ℚ)
    (hA0 : ∀ i j, 0 ≤ Aq i j) (hN1 : 1 ≤ N) (hAN : ∀ i j, rationalLength (Aq i j) ≤ N) :
    TopOK (BT.LenLe (SC.Bnd n N s (precision n s + Kt n s)))
      (fun z => z.natAbs.size ≤ SC.Bnd n N s (precision n s + Kt n s)) s
      (BG.evalSub s) (BG.expSub s) (fun n => BG.evalCost n s) (fun n => BG.expCost n s) (GBf s)
      (SC.Ar Aq) ∧
    PhAOK (BT.LenLe (SC.Bnd n N s (precision n s + Kt n s)))
      (fun z => z.natAbs.size ≤ SC.Bnd n N s (precision n s + Kt n s)) s (SC.Ar Aq) := by
  set K := Kt n s with hK
  set B := SC.Bnd n N s ((precision n s) + K) with hBdef
  have hBK : SC.Bnd n N s (precision n s) + 4 * K = B := (Bnd_add n N s (precision n s) K).symm
  have hNB : N ≤ B := N_le_Bnd n N s _
  have hK8 : n * n + 2 * n + 8 + 64 * (n + 2) ^ 2 + PBn n s ≤ K := by unfold Kt at hK; omega
  have hKL : BG.LB n s (eE n (precision n s) s) (eF n (precision n s) s) ≤ K := by unfold Kt at hK; omega
  have hKP : BT.phaseBLen n (precision n s) s (LGt n s) (LEt n s) ≤ K := by unfold Kt at hK; omega
  have hA0' : ∀ i j, 0 ≤ SC.Ar Aq i j := fun i j => by
    show (0 : ℝ) ≤ (Aq i j : ℝ); exact_mod_cast hA0 i j
  have hwt : ∀ i j, SC.wt (Aq i j) ≤ N := fun i j => (SC.wt_le_len _).trans (hAN i j)
  have hVal : ∀ E, (precision n s) ≤ E → SC.ValOK (SC.TR (SC.Bnd n N s E)) (SC.Ar Aq) s := fun E hE =>
    SC.valOK_TR Aq s E (by omega) hN1 hwt
      (fun X Y h i j => (ceilExp_le (SC.Ar Aq) hA0' s X Y h i j).trans hE)
  have hnat : ∀ k : ℕ, k ≤ n * n + 2 * n → BT.LenLe B (k : ℝ) := fun k hk =>
    (BT.LenLe.natSelf k).mono (by omega)
  have hB1 : 1 ≤ B := by omega
  refine ⟨⟨BT.LenLe.zero.mono (by omega), BT.LenLe.one.mono (by omega), by simp [hB1], by simp [hB1],
    by simp [hB1], fun k hk => ⟨hnat k (by nlinarith), okP_size (by simp; omega)⟩,
    fun i j => ⟨Aq i j, rfl, (hAN i j).trans hNB⟩, ?_, ?_, ?_⟩,
    hVal _ (by omega), fun z hz => okP_size (by
      have : z.natAbs ≤ 64 * (n + 2) ^ 2 := by
        have := abs_le.1 hz; omega
      omega), fun k hk => hnat k (by omega)⟩
  · have : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]; exact hnat _ (by omega)
  · rcases hsc : scaling (SC.Ar Aq) with _ | ⟨X, Y⟩
    · rw [algOut_none s hn _ hsc]; exact BT.LenLe.zero.mono (by omega)
    · rw [algOut_some s hn _ hsc]
      obtain ⟨-, -, -, -, -, -, -, -, hOpt, -, -⟩ := side_of s hs hn _ hA0' X Y hsc le_rfl
      have hS := (hVal (precision n s) le_rfl).sy X Y hsc n le_rfl
      rw [SC.pp_full, SC.pp_full] at hS
      exact (BT.LenLe.div hOpt hS).mono (by omega)
  · intro X Y _ hsc
    obtain ⟨hCpos, hC, hPar, -, hRound, hRc, -, -, hRv, hRk, hRt⟩ :=
      side_of s hs hn _ hA0' X Y hsc (B := B) (by omega)
    refine ⟨hPar, phaseBSide_concrete (PB := PBn n s) _ _ _ (by omega) hCpos hC
      (fun q hq => ⟨q, rfl, by omega⟩) (PBn_ge n s) (PBe_le n s)
      (fun z h1 h2 => okP_size (by omega)) hRound hRc hRv hRk hRt⟩

/-- `TopOK` for `n ≤ 1`. -/
theorem topOK_small (s : ℕ) {n N : ℕ} (hn : n ≤ 1) (Aq : Matrix (Fin n) (Fin n) ℚ)
    (hAN : ∀ i j, rationalLength (Aq i j) ≤ N) :
    TopOK (BT.LenLe (N + 64)) (fun z => z.natAbs.size ≤ N + 64) s
      (BG.evalSub s) (BG.expSub s) (fun n => BG.evalCost n s) (fun n => BG.expCost n s) (GBf s)
      (SC.Ar Aq) := by
  have hnat : ∀ k : ℕ, k ≤ 2 → BT.LenLe (N + 64) (k : ℝ) := fun k hk =>
    (BT.LenLe.natSelf k).mono (by omega)
  refine ⟨BT.LenLe.zero.mono (by omega), BT.LenLe.one.mono (by omega), by simp, by simp,
    by simp, fun k hk => ⟨hnat k (by omega), okP_size (by simp; omega)⟩,
    fun i j => ⟨Aq i j, rfl, (hAN i j).trans (by omega)⟩, ?_, ?_, fun _ _ h => by omega⟩
  · interval_cases n
    · rw [show ((((0 : ℕ) : ℝ) - 1)) = -((1 : ℕ) : ℝ) by simp]; exact (hnat 1 (by omega)).neg
    · rw [show ((((1 : ℕ) : ℝ) - 1)) = ((0 : ℕ) : ℝ) by simp]; exact hnat 0 (by omega)
  · interval_cases n
    · rw [algOut_zero]; exact BT.LenLe.one.mono (by omega)
    · rw [algOut_one]; exact ⟨Aq 0 0, rfl, (hAN 0 0).trans (by omega)⟩

/-- **Trace run.** -/
theorem trace_exec (s : ℕ) (hs : 2 ≤ s) {n N : ℕ} (Aq : Matrix (Fin n) (Fin n) ℚ)
    (hA0 : ∀ i j, 0 ≤ Aq i j) (hN1 : 1 ≤ N) (hAN : ∀ i j, rationalLength (Aq i j) ≤ N) :
    ∃ σ' t, Exec (TraceOK (Bt n N s)) (topS s) (initSt (matrixInput (SC.Ar Aq))) σ' t := by
  have hA0' : ∀ i j, 0 ≤ SC.Ar Aq i j := fun i j => by
    show (0 : ℝ) ≤ (Aq i j : ℝ); exact_mod_cast hA0 i j
  by_cases hn : 2 ≤ n
  · obtain ⟨hT, hP⟩ := topOK_big s hs hn Aq hA0 hN1 hAN
    obtain ⟨σ', t, e, -⟩ := top_exec s (phA_spec s) (regFree_evalSub s) (regFree_expSub s)
      (SC.Ar Aq) hA0' (fun _ => hP) hT
    refine ⟨σ', t, ?_⟩
    unfold Bt; rw [if_pos hn]; exact e
  · obtain ⟨σ', t, e, -⟩ := top_exec s (phA_spec s) (regFree_evalSub s) (regFree_expSub s)
      (SC.Ar Aq) hA0' (fun h => absurd h hn) (topOK_small s (n := n) (by omega) Aq hAN)
    refine ⟨σ', t, ?_⟩
    unfold Bt; rw [if_neg hn]; exact e

end TT

end

end DetPermanentApprox.RAM

end

-- ===== Sol_TOP_arith =====
section

namespace DetPermanentApprox.Alg.TOP

open DetPermanentApprox.Main

theorem sOf_spec {ε : ℝ} (hε : 0 < ε) :
    2 ≤ sOf ε ∧ (1 : ℝ) / 2 ^ sOf ε ≤ ε / 4 ∧ (sOf ε = 2 ∨ ε / 4 < (1 : ℝ) / 2 ^ (sOf ε - 1)) := by
  classical
  unfold sOf
  rw [dif_pos hε]
  generalize_proofs hex
  have hs := Nat.find_spec hex
  refine ⟨hs.1, hs.2, ?_⟩
  by_cases h2 : Nat.find hex = 2
  · exact Or.inl h2
  · right
    have hlt : Nat.find hex - 1 < Nat.find hex := by have := hs.1; omega
    have hn := Nat.find_min hex hlt
    simp only [not_and, not_le] at hn
    exact hn (by have := hs.1; omega)

/-- `2^s < 8/ε` for `s = sOf ε`, `0 < ε ≤ 1`. -/
theorem two_pow_sOf_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : (2 : ℝ) ^ sOf ε < 8 / ε := by
  obtain ⟨h2, -, h3⟩ := sOf_spec hε
  rcases h3 with h | h
  · rw [h, lt_div_iff₀ hε]; nlinarith
  · have hs : sOf ε = (sOf ε - 1) + 1 := by omega
    rw [hs, pow_succ]
    have hp : (0 : ℝ) < 2 ^ (sOf ε - 1) := by positivity
    rw [lt_div_iff₀ hp] at h
    rw [lt_div_iff₀ hε]; nlinarith

/-- The final accuracy chain. -/
theorem accuracy_chain {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s n : ℕ} (hs : (1 : ℝ) / 2 ^ s ≤ ε / 4)
    (hn : 2 ≤ n) :
    (1 + (eta s : ℝ)) * (1 + (1 : ℝ) / 2 ^ s) * Real.exp ((alpha s : ℝ) * n) ≤ (1 + ε) ^ n := by
  set a : ℝ := 1 / 2 ^ s with ha
  have ha0 : 0 ≤ a := by positivity
  have heta : (eta s : ℝ) = a / 16 := by simp [eta, alpha, ha]
  have halpha : (alpha s : ℝ) = a := by simp [alpha, ha]
  rw [heta, halpha]
  have h1 : 1 + a / 16 ≤ Real.exp (a / 16) := by have := Real.add_one_le_exp (a / 16); linarith
  have h2 : 1 + a ≤ Real.exp a := by have := Real.add_one_le_exp a; linarith
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc (1 + a / 16) * (1 + a) * Real.exp (a * n)
      ≤ Real.exp (a / 16) * Real.exp a * Real.exp (a * n) := by gcongr
    _ = Real.exp (a / 16 + a + a * n) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (n * (ε / 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
    _ = Real.exp (ε / 2) ^ n := by rw [← Real.exp_nat_mul]
    _ ≤ (1 + ε) ^ n := by
        gcongr
        rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + ε)]
        apply Real.exp_le_exp.mpr
        have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + ε)
        have h' : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
          rw [show 1 - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp; ring]
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
        linarith

/-- `s + 1 ≤ 6 log(2/ε)` for `s = sOf ε`. -/
theorem sOf_succ_le_log {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (sOf ε : ℝ) + 1 ≤ 6 * Real.log (2 / ε) := by
  have h8 := two_pow_sOf_lt hε hε1
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  -- s log 2 < log (8/ε) = 2 log 2 + log(2/ε)
  have hlog : (sOf ε : ℝ) * Real.log 2 < 2 * Real.log 2 + Real.log (2 / ε) := by
    have : Real.log ((2 : ℝ) ^ sOf ε) < Real.log (8 / ε) :=
      Real.log_lt_log (by positivity) h8
    rw [Real.log_pow] at this
    have e : Real.log (8 / ε) = 2 * Real.log 2 + Real.log (2 / ε) := by
      rw [show (8 : ℝ) / ε = 2 ^ 2 * (2 / ε) by ring, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]; push_cast; ring
    linarith
  have hle : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hs0 : (0 : ℝ) ≤ sOf ε := by positivity
  nlinarith

/-- `4^s (s+1)^3 ≤ 13824 ε⁻² log(2/ε)³` for `s = sOf ε`. -/
theorem four_pow_sOf_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (4 : ℝ) ^ sOf ε * ((sOf ε : ℝ) + 1) ^ 3 ≤ 13824 * (ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3) := by
  have h8 := two_pow_sOf_lt hε hε1
  have h4 : (4 : ℝ) ^ sOf ε ≤ 64 * ε⁻¹ ^ 2 := by
    have : (4 : ℝ) ^ sOf ε = (2 ^ sOf ε) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    have h0 : (0 : ℝ) ≤ 2 ^ sOf ε := by positivity
    calc ((2 : ℝ) ^ sOf ε) ^ 2 ≤ (8 / ε) ^ 2 := by gcongr
      _ = 64 * ε⁻¹ ^ 2 := by field_simp; norm_num
  have hs := sOf_succ_le_log hε hε1
  have hs0 : (0 : ℝ) ≤ (sOf ε : ℝ) + 1 := by positivity
  have h3 : ((sOf ε : ℝ) + 1) ^ 3 ≤ (6 * Real.log (2 / ε)) ^ 3 := by gcongr
  calc (4 : ℝ) ^ sOf ε * ((sOf ε : ℝ) + 1) ^ 3 ≤ (64 * ε⁻¹ ^ 2) * (6 * Real.log (2 / ε)) ^ 3 := by
        gcongr
    _ = 13824 * (ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3) := by ring

/-- `ε⁻² log(2/ε)³ ≥ 1/4` for `0 < ε ≤ 1`. -/
theorem quarter_le_exponent {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 / 4 ≤ ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3 := by
  have hl2 := Real.log_two_gt_d9
  have hle : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hi : 1 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε]; simpa using hε1
  have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hi
  have h2 : (0.69 : ℝ) ^ 3 ≤ Real.log (2 / ε) ^ 3 := by gcongr; linarith
  nlinarith

end DetPermanentApprox.Alg.TOP

end

-- ===== Sol_RAMTOP_time =====
section

/-!
RAMTOP: the step count of `topS s` is at most `n ^ (K · 4^s (s+1)^3)` for `n ≥ 2`.
Everything is bounded by powers of `n` using the elementary rules `x + y ≤ n^(a+b+1)`,
`x y ≤ n^(a+b)` (for `x ≤ n^a`, `y ≤ n^b`, `n ≥ 2`).
-/

namespace DetPermanentApprox.RAM.TM

open DetPermanentApprox.Main DetPermanentApprox.RAM

noncomputable section

/-! ### Power calculus -/

section pcalc
variable {n : ℕ} (hn : 2 ≤ n)
include hn

theorem pw_add {x y a b : ℕ} (hx : x ≤ n ^ a) (hy : y ≤ n ^ b) : x + y ≤ n ^ (a + b + 1) := by
  have h1 : n ^ a ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : n ^ b ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  nlinarith

omit hn in
theorem pw_mul {x y a b : ℕ} (hx : x ≤ n ^ a) (hy : y ≤ n ^ b) : x * y ≤ n ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem pw_mono {x a b : ℕ} (hx : x ≤ n ^ a) (hab : a ≤ b) : x ≤ n ^ b :=
  hx.trans (Nat.pow_le_pow_right (by omega) hab)

theorem pw_const (c : ℕ) : c ≤ n ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hn c)

theorem pw_two_pow (k : ℕ) : 2 ^ k ≤ n ^ k := Nat.pow_le_pow_left hn k

omit hn in
theorem pw_self : n ≤ n ^ 1 := by simp

omit hn in
theorem pw_pow {x a : ℕ} (hx : x ≤ n ^ a) (k : ℕ) : x ^ k ≤ n ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

end pcalc

/-! ### Closed forms of the parameters -/

theorem delta_inv (s : ℕ) : (delta s)⁻¹ = ((16 * 2 ^ s * (s + 1) : ℕ) : ℚ) := by
  simp only [delta, eta, alpha]; push_cast; field_simp

/-- `boxRadius` is the natural number `32 n² (n+p) 2^s (s+1)`. -/
def Rn (n p s : ℕ) : ℕ := 32 * n ^ 2 * (n + p) * 2 ^ s * (s + 1)

theorem boxRadius_eq (n p s : ℕ) : boxRadius n p s = (Rn n p s : ℚ) := by
  unfold boxRadius Rn
  rw [div_eq_mul_inv, delta_inv]; push_cast; ring

theorem boxInt_eq (n p s : ℕ) : Alg.boxInt n p s = Rn n p s := by
  unfold Alg.boxInt; rw [boxRadius_eq, Nat.ceil_natCast]

theorem rounds_eq (n p s : ℕ) :
    Alg.rounds n p s = 4 * n * Rn n p s ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s) + 1 := by
  unfold Alg.rounds; rw [boxRadius_eq]
  congr 1
  rw [show (4 * (n : ℚ) * (Rn n p s : ℚ) ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s)) =
    ((4 * n * Rn n p s ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s) : ℕ) : ℚ) by push_cast; ring]
  exact Nat.ceil_natCast _

theorem ceil_degreeCutoff (s : ℕ) : ⌈degreeCutoff s⌉₊ = 1024 * 4 ^ s * (s + 1) ^ 2 := by
  rw [Alg.TOP.degreeCutoff_eq]
  rw [show (1024 * 4 ^ s * ((s : ℚ) + 1) ^ 2) = ((1024 * 4 ^ s * (s + 1) ^ 2 : ℕ) : ℚ) by
    push_cast; ring]
  exact Nat.ceil_natCast _

theorem clog_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem two_pow_clog_le (x : ℕ) : 2 ^ Nat.clog 2 x ≤ 2 * x + 1 := by
  rcases Nat.lt_or_ge x 2 with h | h
  · interval_cases x <;> simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have hc : 1 ≤ Nat.clog 2 x := Nat.clog_pos (by norm_num) h
    have : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    omega

theorem precision_le (n s : ℕ) (hn : 1 ≤ n) : Alg.precision n s ≤ n * (n + 1) + s := by
  unfold Alg.precision
  have := Nat.clog_le_of_le_pow (SC.nfact_lt n hn).le
  omega

/-! ### Polynomial pieces -/

theorem small_costs (n : ℕ) (hn : 1 ≤ n) :
    initCost n + stageABCCost n + corrCost n + recCost (2 * n) + 300 * n + 300 ≤
      1000000 * n ^ 3 := by
  unfold initCost stageABCCost corrCost recCost degCost
  have h2 : n ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 2 ≤ n ^ 3 := by nlinarith
  nlinarith

theorem size_le_self (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

theorem updCB_GB (g : ℕ) : updCB ((2 : ℝ) ^ g) = 15 * (g + 1) + 50 := by
  unfold updCB
  rw [show ((2 : ℝ) ^ g) = ((2 ^ g : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast, Nat.size_pow]

theorem floor_yBox (n p s : ℕ) : ⌊yBox n p s⌋₊ = Rn n p s := by
  unfold yBox; rw [boxRadius_eq]; push_cast; exact Nat.floor_natCast _

theorem floor_yRounds (n p s : ℕ) :
    ⌊yRounds n p s⌋₊ = 4 * n * Rn n p s ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s) := by
  unfold yRounds; rw [boxRadius_eq]
  rw [show (((4 * (n : ℚ) * (Rn n p s : ℚ) ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s) : ℚ) : ℝ)) =
    ((4 * n * Rn n p s ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s) : ℕ) : ℝ) by push_cast; ring]
  exact Nat.floor_natCast _

theorem evalCost_le (n s : ℕ) :
    BG.evalCost n s ≤ 10000 * (n + 1) ^ 2 * (matrixDegree s + 1) ^ 2 +
      600 * (matrixDegree s + 1) ^ 2 * (n + 1) ^ (2 * matrixDegree s + 2) := by
  unfold BG.evalCost BG.vCost EV.evCost
  set m := matrixDegree s
  set X := (n + 1) ^ (2 * m + 2)
  have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
  have h3 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have h4 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.zero_le (n * m), Nat.zero_le ((n + 1) ^ 2 * (m + 1) ^ 2)]

/-- The size parameter `Q s = 4^s (s+1)^3`. -/
def Qs (s : ℕ) : ℕ := 4 ^ s * (s + 1) ^ 3

theorem one_le_Qs (s : ℕ) : 1 ≤ Qs s := Nat.one_le_iff_ne_zero.2 (by unfold Qs; positivity)

theorem s_le_Qs (s : ℕ) : s + 1 ≤ Qs s := by
  unfold Qs
  have : s + 1 ≤ (s + 1) ^ 3 := by
    calc s + 1 = (s + 1) ^ 1 := (pow_one _).symm
      _ ≤ (s + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

theorem matrixDegree_le_Qs (s : ℕ) : matrixDegree s ≤ 3000000 * Qs s := by
  have h := Alg.TOP.matrixDegree_le s
  have : ((matrixDegree s : ℕ) : ℝ) ≤ ((3000000 * Qs s : ℕ) : ℝ) := by
    unfold Qs; push_cast; linarith
  exact_mod_cast this

/-- All parameters of phase A/B are at most `n ^ (k Q)`. -/
theorem param_bounds (s n : ℕ) (hn : 2 ≤ n) :
    let Q := Qs s; let p := Alg.precision n s
    n ≤ n ^ Q ∧ 2 ^ s ≤ n ^ Q ∧ s + 1 ≤ n ^ Q ∧ p ≤ n ^ (5 * Q) ∧ Rn n p s ≤ n ^ (16 * Q) ∧
      Alg.gradPrec n p s ≤ n ^ (28 * Q) ∧ Alg.stepExp n p s ≤ n ^ (38 * Q) ∧
      2 ^ Alg.stepExp n p s ≤ n ^ (40 * Q) ∧ Alg.rounds n p s ≤ n ^ (81 * Q) := by
  intro Q p
  have hQ := one_le_Qs s
  have hsQ := s_le_Qs s
  have c : ∀ c k : ℕ, c ≤ 2 ^ k → c ≤ n ^ k := fun c k h => h.trans (pw_two_pow hn k)
  have hnQ : n ≤ n ^ Q := pw_mono hn (pw_self) hQ
  have h2s : 2 ^ s ≤ n ^ Q := (pw_two_pow hn s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hs1 : s + 1 ≤ n ^ Q := (Nat.lt_two_pow_self (n := s)).trans_le h2s
  have hp : p ≤ n ^ (5 * Q) := by
    have h1 := precision_le n s (by omega)
    have hn1 : n + 1 ≤ n ^ (2 * Q) := by
      have : n + 1 ≤ n ^ 2 := by nlinarith
      exact pw_mono hn this (by omega)
    have := pw_add hn (pw_mul hnQ hn1) (show s ≤ n ^ Q by omega)
    exact h1.trans (pw_mono hn this (by omega))
  have hR : Rn n p s ≤ n ^ (16 * Q) := by
    unfold Rn
    have hnp : n + p ≤ n ^ (7 * Q) := pw_mono hn (pw_add hn hnQ hp) (by omega)
    have := pw_mul (pw_mul (pw_mul (pw_mul (c 32 5 (by norm_num)) (pw_pow hnQ 2)) hnp) h2s) hs1
    exact pw_mono hn this (by nlinarith)
  have hg : Alg.gradPrec n p s ≤ n ^ (28 * Q) := by
    refine (clog_le_self _).trans ?_
    have := pw_mul (pw_mul (pw_mul (c 768 10 (by norm_num)) h2s) hnQ) (show Alg.boxInt n p s ≤ _ by rw [boxInt_eq]; exact hR)
    exact pw_mono hn this (by nlinarith)
  have hNS : 64 * 2 ^ s * (108 * n * Alg.boxInt n p s + 32 * n) ≤ n ^ (38 * Q) := by
    rw [boxInt_eq]
    have a1 := pw_mul (pw_mul (c 108 7 (by norm_num)) hnQ) hR
    have a2 := pw_mul (c 32 5 (by norm_num)) hnQ
    have a3 := pw_add hn a1 a2
    have := pw_mul (pw_mul (c 64 6 (by norm_num)) h2s) a3
    exact pw_mono hn this (by nlinarith)
  have hse : Alg.stepExp n p s ≤ n ^ (38 * Q) := (clog_le_self _).trans hNS
  have h2se : 2 ^ Alg.stepExp n p s ≤ n ^ (40 * Q) := by
    refine (two_pow_clog_le _).trans ?_
    have := pw_add hn (pw_mul (c 2 1 (by norm_num)) hNS) (show 1 ≤ n ^ 0 by simp)
    exact pw_mono hn this (by nlinarith)
  refine ⟨hnQ, h2s, hs1, hp, hR, hg, hse, h2se, ?_⟩
  rw [rounds_eq]
  have := pw_add hn (pw_mul (pw_mul (pw_mul (pw_mul (c 4 2 (by norm_num)) hnQ) (pw_pow hR 2)) h2se)
    (pw_mul (c 16 4 (by norm_num)) h2s)) (show 1 ≤ n ^ 0 by simp)
  exact pw_mono hn this (by nlinarith)

/-- **Step-count bound.** For `n ≥ 2`, `20 + topCostS s n ≤ n ^ (8 m + 300 Q)`. -/
theorem topCostS_le (s n : ℕ) (hn : 2 ≤ n) :
    20 + topCostS s n ≤ n ^ (8 * matrixDegree s + 300 * Qs s) := by
  obtain ⟨hnQ, h2s, hs1, hp, hR, hg, hse, h2se, hr⟩ := param_bounds s n hn
  set Q := Qs s
  set m := matrixDegree s
  set p := Alg.precision n s
  have hQ := one_le_Qs s
  have c : ∀ c k : ℕ, c ≤ 2 ^ k → c ≤ n ^ k := fun c k h => h.trans (pw_two_pow hn k)
  have hn2 : n + 1 ≤ n ^ 2 := by nlinarith
  have hm1 : m + 1 ≤ n ^ m :=
    (Nat.lt_two_pow_self (n := m)).trans_le (pw_two_pow hn m)
  have hone : ∀ k, 1 ≤ n ^ k := fun k => Nat.one_le_pow _ _ (by omega)
  -- phase A
  have hA : phACost s n ≤ n ^ (6 * Q + 50) := by
    unfold phACost
    have h1 := SC.costA_le (n := n) (by omega) p
    have b1 : 100000 * (n + 1) ^ 6 ≤ n ^ (17 + 2 * 6) :=
      pw_mul (c 100000 17 (by norm_num)) (pw_pow hn2 6)
    have b2 : 20 * n ^ 2 * p ≤ n ^ (5 + 2 + 5 * Q) :=
      pw_mul (pw_mul (c 20 5 (by norm_num)) (le_refl _)) hp
    have b3 : 3 + (4 * (n * n) + 5) + 2 + (n * n * 133 + 2) + 6 ≤ n ^ (8 + 2) := by
      have : 3 + (4 * (n * n) + 5) + 2 + (n * n * 133 + 2) + 6 ≤ 200 * n ^ 2 := by nlinarith
      exact this.trans (pw_mul (c 200 8 (by norm_num)) (le_refl _))
    have := pw_add hn (pw_add hn b1 b2) b3
    exact (Nat.add_le_add_right h1 _).trans (pw_mono hn this (by omega))
  -- set-up
  have hS : setupCost n p s ≤ n ^ (200 * Q) := by
    unfold setupCost paramCost
    rw [floor_yBox, floor_yRounds]
    have hrb : 4 * n * Rn n p s ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s) ≤ n ^ (81 * Q) := by
      rw [rounds_eq] at hr; omega
    have e1 := size_le_self (Rn n p s)
    have e2 := size_le_self (4 * n * Rn n p s ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s))
    have hbi : Alg.boxInt n p s ≤ n ^ (16 * Q) := by rw [boxInt_eq]; exact hR
    have a1 : Rn n p s ≤ n ^ (81 * Q) := pw_mono hn hR (by omega)
    have a2 : Alg.gradPrec n p s ≤ n ^ (81 * Q) := pw_mono hn hg (by omega)
    have a3 : Alg.stepExp n p s ≤ n ^ (81 * Q) := pw_mono hn hse (by omega)
    have a4 : Alg.boxInt n p s ≤ n ^ (81 * Q) := pw_mono hn hbi (by omega)
    have a5 : n ≤ n ^ (81 * Q) := pw_mono hn hnQ (by omega)
    have hsum : 2 + 2 + (15 * Nat.size (Rn n p s) +
        15 * Nat.size (4 * n * Rn n p s ^ 2 * 2 ^ Alg.stepExp n p s * (16 * 2 ^ s)) +
        9 * Alg.gradPrec n p s + 9 * Alg.stepExp n p s + 8 * Alg.boxInt n p s + 120) +
        (4 * n + 5) + 1 + (4 * (2 * n) + 5) ≤ 256 * n ^ (81 * Q) := by
      have := hone (81 * Q)
      omega
    exact hsum.trans ((pw_mul (c 256 8 (by norm_num)) (le_refl _)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  -- the subprograms
  have hE : BG.evalCost n s ≤ n ^ (8 * m + 40) := by
    refine (evalCost_le n s).trans ?_
    have b1 : 10000 * (n + 1) ^ 2 * (m + 1) ^ 2 ≤ n ^ (14 + 2 * 2 + m * 2) :=
      pw_mul (pw_mul (c 10000 14 (by norm_num)) (pw_pow hn2 2)) (pw_pow hm1 2)
    have b2 : 600 * (m + 1) ^ 2 * (n + 1) ^ (2 * m + 2) ≤ n ^ (10 + m * 2 + 2 * (2 * m + 2)) :=
      pw_mul (pw_mul (c 600 10 (by norm_num)) (pw_pow hm1 2)) (pw_pow hn2 _)
    exact pw_mono hn (pw_add hn b1 b2) (by nlinarith)
  have hX : BG.expCost n s ≤ n ^ (30 * Q) := by
    unfold BG.expCost Alg.expDegree
    rw [ceil_degreeCutoff]
    have h4s : 4 ^ s ≤ n ^ (2 * Q) := by
      rw [show (4 : ℕ) ^ s = (2 ^ s) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact (pw_pow h2s 2).trans (by rw [mul_comm])
    have d1 : 1024 * 4 ^ s ≤ n ^ (10 + 2 * Q) := pw_mul (c 1024 10 (by norm_num)) h4s
    have d2 : 1024 * 4 ^ s * (s + 1) ^ 2 ≤ n ^ (10 + 2 * Q + Q * 2) := pw_mul d1 (pw_pow hs1 2)
    have d3 : 1024 * 4 ^ s * (s + 1) ^ 2 + 1 ≤ n ^ (10 + 2 * Q + Q * 2 + 0 + 1) :=
      pw_add (a := 10 + 2 * Q + Q * 2) (b := 0) hn d2 (by simp)
    have d4 : n * (1024 * 4 ^ s * (s + 1) ^ 2 + 1) ≤ n ^ (1 + (10 + 2 * Q + Q * 2 + 0 + 1)) :=
      pw_mul (le_of_eq (pow_one n).symm) d3
    have d5 : 6 * (n * (1024 * 4 ^ s * (s + 1) ^ 2 + 1)) ≤
        n ^ (3 + (1 + (10 + 2 * Q + Q * 2 + 0 + 1))) := pw_mul (c 6 3 (by norm_num)) d4
    have : 2 + (n * (1 + 0 + 3) + 2) + 6 +
        (7 * (6 * (n * (1024 * 4 ^ s * (s + 1) ^ 2 + 1)) + (s + 5)) + 9) ≤
        64 * n ^ (4 * Q + 15) := by
      have a1 := pw_mono hn d5 (show 3 + (1 + (10 + 2 * Q + Q * 2 + 0 + 1)) ≤ 4 * Q + 15 by omega)
      have a2 : n ≤ n ^ (4 * Q + 15) := pw_mono hn hnQ (by omega)
      have a3 : s + 1 ≤ n ^ (4 * Q + 15) := pw_mono hn hs1 (by omega)
      have := hone (4 * Q + 15)
      omega
    exact this.trans ((pw_mul (c 64 6 (by norm_num)) (le_refl _)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  -- one round
  have hRC : roundCost n (BG.evalCost n s) (BG.expCost n s) (GBf s n) + 2 + 2 ≤
      n ^ (3 + (8 * m + 40 * Q)) := by
    unfold roundCost noneCost stageECost GBf
    rw [updCB_GB]
    have hsm := small_costs n (by omega)
    have hpoly : 1000000 * n ^ 3 ≤ n ^ (8 * m + 40 * Q) :=
      pw_mono hn (pw_mul (c 1000000 20 (by norm_num)) (le_refl _)) (by omega)
    have hgg : n * (15 * (Alg.gradPrec n p s + 1) + 50 + 64 * 2 + 4) ≤ n ^ (8 * m + 40 * Q) := by
      have : 15 * (Alg.gradPrec n p s + 1) + 50 + 64 * 2 + 4 ≤ 256 * n ^ (28 * Q) := by
        have := hone (28 * Q)
        omega
      have h2 := this.trans (pw_mul (c 256 8 (by norm_num)) (le_refl _))
      exact pw_mono hn (pw_mul (le_of_eq (pow_one n).symm) h2) (by omega)
    have a1 := pw_mono hn hE (show 8 * m + 40 ≤ 8 * m + 40 * Q by omega)
    have a2 := pw_mono hn hX (show 30 * Q ≤ 8 * m + 40 * Q by omega)
    have := hone (8 * m + 40 * Q)
    have h8 : 8 * n ^ (8 * m + 40 * Q) ≤ n ^ (3 + (8 * m + 40 * Q)) :=
      pw_mul (c 8 3 (by norm_num)) (le_refl _)
    have e : 2 * n * (15 * (Alg.gradPrec n p s + 1) + 50 + 64 * 2 + 4) =
      2 * (n * (15 * (Alg.gradPrec n p s + 1) + 50 + 64 * 2 + 4)) := by ring
    rw [e]
    omega
  -- phase B
  have hB : phaseBCost n p s (BG.evalCost n s) (BG.expCost n s) (GBf s n) ≤
      n ^ (8 * m + 200 * Q) := by
    unfold phaseBCost
    have hsm := small_costs n (by omega)
    have hpoly : 1000000 * n ^ 3 ≤ n ^ (8 * m + 197 * Q) :=
      pw_mono hn (pw_mul (c 1000000 20 (by norm_num)) (le_refl _)) (by omega)
    have hprod := Nat.mul_le_mul hr hRC
    rw [← pow_add] at hprod
    have hprod' := pw_mono hn hprod (show 81 * Q + (3 + (8 * m + 40 * Q)) ≤ 8 * m + 197 * Q by omega)
    have h8 : 8 ≤ n ^ (8 * m + 197 * Q) := (c 8 3 (by norm_num)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have h4 : 8 * n ^ (8 * m + 197 * Q) ≤ n ^ (8 * m + 200 * Q) := by
      have : n ^ (8 * m + 200 * Q) = n ^ (8 * m + 197 * Q) * n ^ (3 * Q) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      have : 8 ≤ n ^ (3 * Q) := (c 8 3 (by norm_num)).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      nlinarith
    omega
  show 20 + (20 + phACost s n + setupCost n p s +
    phaseBCost n p s (BG.evalCost n s) (BG.expCost n s) (GBf s n)) ≤ _
  have hE' : 8 ≤ n ^ (8 * m + 200 * Q) := (c 8 3 (by norm_num)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have a1 := pw_mono hn hA (show 6 * Q + 50 ≤ 8 * m + 200 * Q by omega)
  have a2 := pw_mono hn hS (show 200 * Q ≤ 8 * m + 200 * Q by omega)
  have h8 : 8 * n ^ (8 * m + 200 * Q) ≤ n ^ (8 * m + 300 * Q) := by
    have : n ^ (8 * m + 300 * Q) = n ^ (8 * m + 200 * Q) * n ^ (100 * Q) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    have : 8 ≤ n ^ (100 * Q) := (c 8 3 (by norm_num)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  omega

/-- The absolute exponent constant. -/
def cT : ℝ := 13824 * 24000300

theorem time_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (n t : ℕ)
    (ht : t ≤ 20 + (if 2 ≤ n then topCostS (Alg.sOf ε) n else 0)) :
    (t : ℝ) ≤ (max 2 (n : ℝ)) ^ (cT * ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3) := by
  set s := Alg.sOf ε
  set X := ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3 with hX
  have hX4 : 1 / 4 ≤ X := Alg.TOP.quarter_le_exponent hε hε1
  have hQX : ((Qs s : ℕ) : ℝ) ≤ 13824 * X := by
    have := Alg.TOP.four_pow_sOf_le hε hε1
    unfold Qs; push_cast; exact this
  have hcX : cT * ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3 = cT * X := by rw [hX]; ring
  rw [hcX]
  by_cases hn : 2 ≤ n
  · rw [if_pos hn] at ht
    have h1 := ht.trans (topCostS_le s n hn)
    have hE : 8 * matrixDegree s + 300 * Qs s ≤ 24000300 * Qs s := by
      have := matrixDegree_le_Qs s; omega
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [max_eq_right hn']
    have h2 : (t : ℝ) ≤ (n : ℝ) ^ ((8 * matrixDegree s + 300 * Qs s : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast h1
    refine h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    have : ((8 * matrixDegree s + 300 * Qs s : ℕ) : ℝ) ≤ 24000300 * ((Qs s : ℕ) : ℝ) := by
      exact_mod_cast hE
    unfold cT; nlinarith
  · rw [if_neg hn] at ht
    have hn' : (n : ℝ) ≤ 2 := by
      have : n ≤ 2 := by omega
      exact_mod_cast this
    rw [max_eq_left hn']
    have h20 : (t : ℝ) ≤ 20 := by exact_mod_cast (by omega : t ≤ 20)
    have h32 : (20 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_num
    refine h20.trans (h32.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
    unfold cT; push_cast; nlinarith

end

end DetPermanentApprox.RAM.TM
end

-- ===== Sol_RAMTOP_tpoly =====
section

/-!
RAMTOP (trace, polynomial bound): for fixed `s`, the trace bound `Bt n N s` is at most
`b · (N+1)^d` whenever `n ≤ N` and `1 ≤ N`.
-/

namespace DetPermanentApprox.RAM.TT

open DetPermanentApprox.Main DetPermanentApprox.RAM DetPermanentApprox.Alg

noncomputable section

/-- `f` is bounded by a fixed power of `n` for `n ≥ 2`. -/
def Pol (f : ℕ → ℕ) : Prop := ∃ D : ℕ, ∀ n, 2 ≤ n → f n ≤ n ^ D

theorem pol_le {f g : ℕ → ℕ} (h : ∀ n, 2 ≤ n → f n ≤ g n) (hg : Pol g) : Pol f := by
  obtain ⟨D, hD⟩ := hg; exact ⟨D, fun n hn => (h n hn).trans (hD n hn)⟩

theorem pol_add {f g : ℕ → ℕ} (hf : Pol f) (hg : Pol g) : Pol (fun n => f n + g n) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b + 1, fun n hn => TM.pw_add hn (ha n hn) (hb n hn)⟩

theorem pol_mul {f g : ℕ → ℕ} (hf : Pol f) (hg : Pol g) : Pol (fun n => f n * g n) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun n hn => TM.pw_mul (ha n hn) (hb n hn)⟩

theorem pol_pow {f : ℕ → ℕ} (hf : Pol f) (k : ℕ) : Pol (fun n => f n ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun n hn => TM.pw_pow (ha n hn) k⟩

theorem pol_const (c : ℕ) : Pol (fun _ => c) := ⟨c, fun n hn => TM.pw_const hn c⟩

theorem pol_id : Pol (fun n => n) := ⟨1, fun n _ => by simp⟩

theorem pol_size {f : ℕ → ℕ} (hf : Pol f) : Pol (fun n => (f n).size) :=
  pol_le (fun n _ => TM.size_le_self _) hf

section
variable (s : ℕ)

theorem pol_p : Pol (fun n => precision n s) :=
  ⟨5 * TM.Qs s, fun n hn => (TM.param_bounds s n hn).2.2.2.1⟩
theorem pol_box : Pol (fun n => boxInt n (precision n s) s) :=
  ⟨16 * TM.Qs s, fun n hn => by show boxInt n (precision n s) s ≤ _; rw [TM.boxInt_eq]; exact (TM.param_bounds s n hn).2.2.2.2.1⟩
theorem pol_grad : Pol (fun n => gradPrec n (precision n s) s) :=
  ⟨28 * TM.Qs s, fun n hn => (TM.param_bounds s n hn).2.2.2.2.2.1⟩
theorem pol_step : Pol (fun n => stepExp n (precision n s) s) :=
  ⟨38 * TM.Qs s, fun n hn => (TM.param_bounds s n hn).2.2.2.2.2.2.1⟩
theorem pol_rounds : Pol (fun n => rounds n (precision n s) s) :=
  ⟨81 * TM.Qs s, fun n hn => (TM.param_bounds s n hn).2.2.2.2.2.2.2.2⟩

theorem pol_EX : Pol (fun n => BT.EX n (precision n s) s) := by
  unfold BT.EX
  exact pol_add (pol_mul (pol_rounds s) (pol_add (pol_step s) (pol_grad s)))
    (pol_mul (pol_const 2) (pol_box s))

theorem pol_eE : Pol (fun n => eE n (precision n s) s) := by
  unfold eE; exact pol_add (pol_EX s) (pol_p s)

theorem pol_eF : Pol (fun n => eF n (precision n s) s) := by
  unfold eF BT.XF; exact pol_add (pol_add (pol_EX s) (pol_mul (pol_const 2) (pol_box s))) (pol_p s)

theorem pol_LU : Pol (fun n => LUt n s) := by
  unfold LUt BG.LU Num.numBound BG.Lev EV.evV EV.evE
  have he := pol_eE s; have hf := pol_eF s
  have c1 := pol_const (matrixDegree s + 1)
  have ev : Pol (fun n => (matrixDegree s + 1) * (2 * n.size + 3 * eF n (precision n s) s) +
      2 * matrixDegree s + 1) :=
    pol_add (pol_add (pol_mul c1 (pol_add (pol_mul (pol_const 2) (pol_size pol_id))
      (pol_mul (pol_const 3) hf))) (pol_const (2 * matrixDegree s))) (pol_const 1)
  have lev := pol_add (pol_add ev (pol_mul (pol_const 2) (pol_mul c1 (pol_mul (pol_const 3) he))))
    (pol_const 2)
  exact pol_mul (pol_const (4 ^ (40 * (matrixDegree s + 1) ^ 2)))
    (pol_add (pol_add (pol_const (Num.constLen (degreeCutoff s) (matrixDegree s))) lev)
      (pol_const 2))

theorem pol_N : Pol (fun n => expDegree n s) := by
  unfold expDegree
  exact pol_add (pol_mul (pol_const 6) (pol_mul pol_id (pol_const _))) (pol_const _)

theorem pol_expBoundL : Pol (fun n => BG.expBoundL (expDegree n s) (LUt n s) (BG.csQ s)) := by
  unfold BG.expBoundL
  have hN := pol_N s; have hL := pol_LU s
  exact pol_add (pol_add (pol_add (pol_add (pol_add (pol_add
    (pol_mul (pol_const 2) (pol_mul hN hL)) (pol_mul (pol_const 2) (pol_mul hN (pol_size hN))))
    (pol_mul (pol_const 4) hN)) (pol_mul (pol_const 2) hL)) (pol_mul (pol_const 2) (pol_size hN)))
    (pol_const 4)) (pol_const _)

theorem pol_LG : Pol (fun n => LGt n s) := by
  unfold LGt; exact pol_add (pol_mul (pol_const 2) (pol_LU s)) (pol_const _)

theorem pol_LE : Pol (fun n => LEt n s) := by
  unfold LEt; exact pol_mul (pol_const 2) (pol_expBoundL s)

theorem pol_LB : Pol (fun n => BG.LB n s (eE n (precision n s) s) (eF n (precision n s) s)) := by
  have : ∀ n, BG.LB n s (eE n (precision n s) s) (eF n (precision n s) s) =
      LUt n s + 2 * BG.expBoundL (expDegree n s) (LUt n s) (BG.csQ s) := fun n => rfl
  simp only [this]
  exact pol_add (pol_LU s) (pol_mul (pol_const 2) (pol_expBoundL s))

theorem pol_phaseBLen : Pol (fun n => BT.phaseBLen n (precision n s) s (LGt n s) (LEt n s)) := by
  refine pol_le (fun n _ => BT.phaseBLen_le n (precision n s) s (LGt n s) (LEt n s)) ?_
  exact pol_add (pol_add (pol_mul (pol_const 16) (pol_LG s)) (pol_mul (pol_const 4) (pol_LE s)))
    (pol_mul (pol_const _) (pol_pow (pol_add (pol_add pol_id (pol_p s)) (pol_const 1)) 45))

theorem pol_K : Pol (fun n => precision n s + Kt n s) := by
  unfold Kt PBn
  refine pol_add (pol_p s) (pol_add (pol_add (pol_add (pol_add (pol_add (pol_add (pol_phaseBLen s)
    (pol_LB s)) ?_) ?_) ?_) ?_) (pol_const 8))
  · exact pol_add (pol_add (pol_mul (pol_const 64) (pol_add (pol_mul pol_id pol_id)
      (pol_mul (pol_const 4) pol_id))) (pol_const 70)) (pol_add (pol_mul (pol_const 64)
      (pol_pow (pol_add (pol_add pol_id (pol_mul (pol_const 8) (pol_const _))) (pol_const 26)) 2))
      (pol_const 200))
  · exact pol_mul (pol_const 64) (pol_pow (pol_add pol_id (pol_const 2)) 2)
  · exact pol_mul pol_id pol_id
  · exact pol_mul (pol_const 2) pol_id

/-- **Polynomial trace bound.** -/
theorem Bt_poly : ∃ b d : ℕ, 0 < b ∧ ∀ n N : ℕ, n ≤ N → 1 ≤ N → Bt n N s ≤ b * (N + 1) ^ d := by
  obtain ⟨D, hD⟩ := pol_K s
  refine ⟨4 * s + 200, D + 3, by omega, fun n N hnN hN1 => ?_⟩
  have h1 : 1 ≤ (N + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have h3 : N + 1 ≤ (N + 1) ^ 3 := by
    calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hpow : (N + 1) ^ (D + 3) = (N + 1) ^ D * (N + 1) ^ 3 := pow_add _ _ _
  unfold Bt
  split_ifs with hn
  · have hB := SC.Bnd_le (n := n) (by omega) N s (precision n s + Kt n s)
    have hK : precision n s + Kt n s ≤ (N + 1) ^ D :=
      (hD n hn).trans (Nat.pow_le_pow_left (by omega) D)
    have hn2 : n ^ 2 * (N + 1) ≤ (N + 1) ^ 3 := by
      have : n ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc n ^ 2 * (N + 1) ≤ (N + 1) ^ 2 * (N + 1) := Nat.mul_le_mul_right _ this
        _ = (N + 1) ^ 3 := by ring
    have e1 : (N + 1) ^ 3 ≤ (N + 1) ^ (D + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : (N + 1) ^ D ≤ (N + 1) ^ (D + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : 1 ≤ (N + 1) ^ (D + 3) := Nat.one_le_pow _ _ (by omega)
    calc SC.Bnd n N s (precision n s + Kt n s)
        ≤ 48 * n ^ 2 * (N + 1) + 4 * s + 4 * (precision n s + Kt n s) + 64 := hB
      _ ≤ (4 * s + 200) * (N + 1) ^ (D + 3) := by nlinarith
  · have e3 : (N + 1) ≤ (N + 1) ^ (D + 3) := by
      calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith

end

end

end DetPermanentApprox.RAM.TT

end


