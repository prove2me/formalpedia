-- Prove2me | Definitions.hex_b0.hex_07.Def_WSR_PGL2
-- name    : WSR_PGL2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:10:25.771224+00:00
-- url     : https://prove2.me/theorems/b00716c9-9817-5d83-a7aa-424de0848db0
-- title:
--   Two-master roommates program verification unit WSR_PGL2
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_12.hex_21.Def_WSR_PGL1
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
theorem base_safe {lim : Limits} {N : ℕ} (hW : (2 ^ 20 * ((SPACE N : ℤ) + 1)) ≤ lim.word)
    (σ : State) (hB : BaseL N σ.loc) {o d1 d2 : ℕ} (ho : o < 2) (h1 : d1 < N + 2)
    (h2 : d2 < N + 2) (l10 : σ.loc 10 = o) (l11 : σ.loc 11 = d1) (l12 : σ.loc 12 = d2) :
    baseE.Safe lim σ ∧ baseE.val σ = ((((o * (N + 2) + d1) * (N + 2) + d2) * RB N : ℕ) : ℤ) := by
  obtain ⟨b0, -, -, -, -, b5, -⟩ := hB
  obtain ⟨-, hw3, hwG⟩ := word_N hW
  have hR := RB_pos N
  have n1 : o * (N + 2) + d1 < 2 * (N + 2) := by
    have : o * (N + 2) ≤ 1 * (N + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have n2 : (o * (N + 2) + d1) * (N + 2) + d2 < 2 * (N + 2) * (N + 2) := by
    have := Nat.mul_le_mul_right (N + 2) (show o * (N + 2) + d1 + 1 ≤ 2 * (N + 2) by omega)
    rw [Nat.add_mul] at this; omega
  have n3 : ((o * (N + 2) + d1) * (N + 2) + d2) * RB N < GSZ N := by
    rw [GSZ_eq]; exact Nat.mul_lt_mul_of_pos_right n2 hR
  have n4 : (o * (N + 2) + d1) * (N + 2) + d2 ≤ ((o * (N + 2) + d1) * (N + 2) + d2) * RB N :=
    Nat.le_mul_of_pos_right _ hR
  have n5 : o * (N + 2) ≤ (o * (N + 2) + d1) * (N + 2) :=
    le_trans (Nat.le_add_right _ d1) (Nat.le_mul_of_pos_right _ (by omega))
  have n6 : o * (N + 2) + d1 ≤ (o * (N + 2) + d1) * (N + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have z1 : ((o * (N + 2) : ℕ) : ℤ) ≤ GSZ N := by exact_mod_cast (by omega : o * (N + 2) ≤ GSZ N)
  have z2 : (((o * (N + 2) + d1) * (N + 2) : ℕ) : ℤ) ≤ GSZ N := by
    exact_mod_cast (by omega : (o * (N + 2) + d1) * (N + 2) ≤ GSZ N)
  have z3 : ((((o * (N + 2) + d1) * (N + 2) + d2) * RB N : ℕ) : ℤ) ≤ GSZ N := by
    exact_mod_cast n3.le
  have z4 : ((o * (N + 2) + d1 : ℕ) : ℤ) ≤ GSZ N := by
    exact_mod_cast (by omega : o * (N + 2) + d1 ≤ GSZ N)
  have z5 : (((o * (N + 2) + d1) * (N + 2) + d2 : ℕ) : ℤ) ≤ GSZ N := by
    exact_mod_cast (by omega : (o * (N + 2) + d1) * (N + 2) + d2 ≤ GSZ N)
  push_cast at z1 z2 z3 z4 z5
  have p1 : (0 : ℤ) ≤ (o : ℤ) * ((N : ℤ) + 2) := by positivity
  have p2 : (0 : ℤ) ≤ ((o : ℤ) * ((N : ℤ) + 2) + d1) * ((N : ℤ) + 2) := by positivity
  have p3 : (0 : ℤ) ≤ (((o : ℤ) * ((N : ℤ) + 2) + d1) * ((N : ℤ) + 2) + d2) * (RB N : ℤ) := by
    positivity
  have p4 : (0 : ℤ) ≤ (d1 : ℤ) := by positivity
  have p5 : (0 : ℤ) ≤ (d2 : ℤ) := by positivity
  simp only [baseE, Expr.Safe, Expr.val, Op.eval, l10, l11, l12, b0, b5, Nat.cast_ofNat, abs_le]
  refine ⟨?_, by push_cast; ring⟩
  constructorm* _ ∧ _
  all_goals first | exact True.intro | omega | linarith
theorem BaseL.of9 {N : ℕ} {l l' : ℕ → ℤ} (h : BaseL N l) (he : ∀ x, x < 9 → l' x = l x) :
    BaseL N l' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨by rw [he 0 (by omega)]; exact h0, by rw [he 1 (by omega)]; exact h1,
    by rw [he 2 (by omega)]; exact h2, by rw [he 3 (by omega)]; exact h3,
    by rw [he 4 (by omega)]; exact h4, by rw [he 5 (by omega)]; exact h5,
    by rw [he 6 (by omega)]; exact h6, by rw [he 7 (by omega)]; exact h7,
    by rw [he 8 (by omega)]; exact h8⟩
def TBlock (N : ℕ) : ℕ := RB N * (TRB N + 8) + 30
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem block_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P) (hok : OkL lim N d 5)
    (hN : 0 < N) {D : Instance ℤ N} (hD : DenseWF N D) {mem0 : ℕ → ℤ} (hDA0 : DenseArr mem0 N D)
    {L : ℤ} {o d1 d2 : ℕ} (ho : o < 2) (h1 : d1 < N + 2) (h2 : d2 < N + 2)
    (hL : L + 2 - d1 = d2) (σ : State) (hB : BaseL N σ.loc)
    (l10 : σ.loc 10 = o) (l11 : σ.loc 11 = d1) (l12 : σ.loc 12 = d2)
    (hM : MI mem0 D L ((o * (N + 2) + d1) * RB N) σ.mem) :
    Ends lim P d blockS σ (TBlock N) (fun σ' => (∀ x, x < 13 → σ'.loc x = σ.loc x) ∧
      MI mem0 D L ((o * (N + 2) + d1 + 1) * RB N) σ'.mem) := by
  obtain ⟨bs, bv⟩ := base_safe hok.word σ hB ho h1 h2 l10 l11 l12
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have hRG : (RB N : ℤ) ≤ GSZ N := by exact_mod_cast (sizes N).2.2.1
  have hRB := RB_pos N
  unfold blockS TBlock
  refine Ends.setB bs (by simp [baseE, Expr.cost]) ?_
  rw [bv]
  refine Ends.forL' (x := 13) 0 (RB N) (TRB N)
    (fun j σ' => (∀ x, x < 13 → σ'.loc x = σ.loc x) ∧
      σ'.loc 14 = ((((o * (N + 2) + d1) * (N + 2) + d2) * RB N : ℕ) : ℤ) ∧ σ'.loc 13 = j ∧
      MI mem0 D L ((o * (N + 2) + d1) * RB N + j) σ'.mem)
    (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => ?_, by simp [Function.update_apply], by simp, by simpa using hM⟩
    simp [Function.update_apply, show x ≠ 13 by omega, show x ≠ 14 by omega]
  · rintro j σ' - - ⟨e, f14, f13, -⟩
    refine ⟨f13, trivial, ?_⟩
    simp only [Expr.val]; rw [e 5 (by omega)]; exact hB.2.2.2.2.2.1
  · rintro j σ' - hj ⟨e, f14, f13, hm⟩
    refine Ends.mono (rbody_ok (r := j) hP hPu hok hN hD hDA0 ho h1 h2 hj hL σ'
      (hB.of9 (fun x hx => e x (by omega)))
      (by rw [e 10 (by omega)]; exact l10) (by rw [e 11 (by omega)]; exact l11)
      (by rw [e 12 (by omega)]; exact l12) f13 f14 hm) le_rfl ?_
    rintro σ'' ⟨hl, hm'⟩
    refine ⟨by rw [hl 13 (by omega)]; exact f13, fun x hx => ?_, ?_, by simp, ?_⟩
    · simp only [State.setv_loc, Function.update_apply, if_neg (show x ≠ 13 by omega)]
      rw [hl x (by omega)]; exact e x hx
    · simp only [State.setv_loc, Function.update_apply, if_neg (show (14 : ℕ) ≠ 13 by decide)]
      rw [hl 14 (by omega)]; exact f14
    · simp only [State.setv_mem]
      rw [show (o * (N + 2) + d1) * RB N + (j + 1) = (o * (N + 2) + d1) * RB N + j + 1 by omega]
      exact hm'
  · simp [forOv, Expr.cost, baseE]
    have : RB N * (8 + TRB N) = RB N * (TRB N + 8) := by ring
    omega
  · rintro σ' ⟨e, -, -, hm⟩
    refine ⟨e, ?_⟩
    rw [show (o * (N + 2) + d1 + 1) * RB N = (o * (N + 2) + d1) * RB N + RB N by ring]
    exact hm
end
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
def TD (N : ℕ) : ℕ := TBlock N + 20
def TDL (N : ℕ) : ℕ := (N + 2) * (TD N + 10) + 8
def TOL (N : ℕ) : ℕ := 2 * (TDL N + 8) + 6
def TLL (N : ℕ) : ℕ := (2 * N + 3) * (TOL N + 12) + 10
theorem word_4N {lim : Limits} {N : ℕ} (hW : (2 ^ 20 * ((SPACE N : ℤ) + 1)) ≤ lim.word) :
    4 * (N : ℤ) + 1000 ≤ lim.word := by
  have hw := word_facts hW
  obtain ⟨z1, z2, -⟩ := szZ N
  have : (0 : ℤ) ≤ GSZ N := by positivity
  linarith
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem dbody_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P) (hok : OkL lim N d 5)
    (hN : 0 < N) {D : Instance ℤ N} (hD : DenseWF N D) {mem0 : ℕ → ℤ} (hDA0 : DenseArr mem0 N D)
    {L' o d1 : ℕ} (hL' : L' < 2 * N + 3) (ho : o < 2) (h1 : d1 < N + 2) (σ : State)
    (hB : BaseL N σ.loc) (l9 : σ.loc 9 = L') (l10 : σ.loc 10 = o) (l11 : σ.loc 11 = d1)
    (hM : MI mem0 D ((L' : ℤ) - 2) ((o * (N + 2) + d1) * RB N) σ.mem) :
    Ends lim P d dBodyS σ (TD N) (fun σ' => (∀ x, x < 12 → σ'.loc x = σ.loc x) ∧
      MI mem0 D ((L' : ℤ) - 2) ((o * (N + 2) + d1 + 1) * RB N) σ'.mem) := by
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have hGT := (szZ N).2.1
  have hGS : (0 : ℤ) ≤ GSZ N := by positivity
  have b0 := hB.1
  have hskip : ∀ σ' : State, (∀ x, x < 12 → σ'.loc x = σ.loc x) → σ'.mem = σ.mem →
      ((L' : ℤ) - d1 < 0 ∨ (N : ℤ) + 2 ≤ (L' : ℤ) - d1) →
      (∀ x, x < 12 → σ'.loc x = σ.loc x) ∧
        MI mem0 D ((L' : ℤ) - 2) ((o * (N + 2) + d1 + 1) * RB N) σ'.mem := by
    intro σ' e m hd
    refine ⟨e, ?_, by rw [m]; exact hM.2⟩
    rw [m]
    exact gtab_congr (fun t _ => (cur_block_skip D (L := (L' : ℤ) - 2) ho h1
      (by rcases hd with h | h <;> [left; right] <;> omega) t).symm) hM.1
  have h4N := word_4N hok.word
  unfold dBodyS TD
  refine Ends.setB (by
      simp only [Expr.Safe, Expr.val, Op.eval, abs_le]; rw [l9, l11]
      exact ⟨trivial, trivial, by omega, by omega⟩)
    (by simp [Expr.cost]) ?_
  simp only [Expr.val, Op.eval, l9, l11]
  refine Ends.iteL (by simp [Cond.Safe, Expr.Safe]; omega) (by simp [Cond.cost, Expr.cost]) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, State.setv_loc, Function.update_self, Nat.cast_zero] at hc
    refine Ends.skip' (hskip _ (fun x hx => ?_) rfl (Or.inl hc))
    simp [Function.update_apply, show x ≠ 12 by omega]
  · intro hc
    simp only [Cond.Holds, Expr.val, State.setv_loc, Function.update_self, Nat.cast_zero] at hc
    refine Ends.iteL (by simp [Cond.Safe, Expr.Safe, Function.update_apply, b0, abs_le]; omega)
      (by simp [Cond.cost, Expr.cost]) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, State.setv_loc, Function.update_self,
        Function.update_apply, show (0 : ℕ) ≠ 12 by decide, if_false, b0,
        Nat.cast_ofNat] at hc2
      have h2 : ((L' : ℤ) - d1).toNat < N + 2 := by omega
      refine Ends.mono (block_ok (d2 := ((L' : ℤ) - d1).toNat) hP hPu hok hN hD hDA0 ho h1 h2
        (by omega) _ (hB.of9 (fun x hx => by simp [Function.update_apply, show x ≠ 12 by omega]))
        (by simp [Function.update_apply, l10]) (by simp [Function.update_apply, l11])
        (by simp; omega) hM) (by simp [Cond.cost, Expr.cost]) ?_
      rintro σ' ⟨e, hm⟩
      refine ⟨fun x hx => ?_, hm⟩
      rw [e x (by omega)]; simp [Function.update_apply, show x ≠ 12 by omega]
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, State.setv_loc, Function.update_self,
        Function.update_apply, show (0 : ℕ) ≠ 12 by decide, if_false, b0,
        Nat.cast_ofNat] at hc2
      refine Ends.skip' (hskip _ (fun x hx => ?_) rfl (Or.inr (by omega)))
      simp [Function.update_apply, show x ≠ 12 by omega]
theorem dloop_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P) (hok : OkL lim N d 5)
    (hN : 0 < N) {D : Instance ℤ N} (hD : DenseWF N D) {mem0 : ℕ → ℤ} (hDA0 : DenseArr mem0 N D)
    {L' o : ℕ} (hL' : L' < 2 * N + 3) (ho : o < 2) (σ : State)
    (hB : BaseL N σ.loc) (l9 : σ.loc 9 = L') (l10 : σ.loc 10 = o)
    (hM : MI mem0 D ((L' : ℤ) - 2) (o * (N + 2) * RB N) σ.mem) :
    Ends lim P d dLoopS σ (TDL N) (fun σ' => (∀ x, x < 11 → σ'.loc x = σ.loc x) ∧
      MI mem0 D ((L' : ℤ) - 2) ((o + 1) * (N + 2) * RB N) σ'.mem) := by
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have b0 := hB.1
  unfold dLoopS TDL
  refine Ends.forL' (x := 11) 0 (N + 2) (TD N)
    (fun j σ' => (∀ x, x < 11 → σ'.loc x = σ.loc x) ∧ σ'.loc 11 = j ∧
      MI mem0 D ((L' : ℤ) - 2) ((o * (N + 2) + j) * RB N) σ'.mem)
    (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (Nat.zero_le _) (by push_cast; omega)
    ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => ?_, by simp, by simpa using hM⟩
    simp [Function.update_apply, show x ≠ 11 by omega]
  · rintro j σ' - - ⟨e, f11, -⟩
    refine ⟨f11, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le]; rw [e 0 (by omega), b0]
      refine ⟨trivial, by push_cast; omega, by push_cast; omega, by push_cast; omega⟩
    · simp only [Expr.val, Op.eval]; rw [e 0 (by omega), b0]; push_cast; ring
  · rintro j σ' - hj ⟨e, f11, hm⟩
    refine Ends.mono (dbody_ok (d1 := j) hP hPu hok hN hD hDA0 hL' ho hj σ'
      (hB.of9 (fun x hx => e x (by omega))) (by rw [e 9 (by omega)]; exact l9)
      (by rw [e 10 (by omega)]; exact l10) f11 hm) le_rfl ?_
    rintro σ'' ⟨hl, hm'⟩
    refine ⟨by rw [hl 11 (by omega)]; exact f11, fun x hx => ?_, by simp, ?_⟩
    · simp only [State.setv_loc, Function.update_apply, if_neg (show x ≠ 11 by omega)]
      rw [hl x (by omega)]; exact e x hx
    · simp only [State.setv_mem]
      rw [show o * (N + 2) + (j + 1) = o * (N + 2) + j + 1 by omega]
      exact hm'
  · simp [forOv, Expr.cost]
    have : (N + 2) * (10 + TD N) = (N + 2) * (TD N + 10) := by ring
    omega
  · rintro σ' ⟨e, -, hm⟩
    refine ⟨e, ?_⟩
    rw [show (o + 1) * (N + 2) * RB N = (o * (N + 2) + (N + 2)) * RB N by ring]
    exact hm
theorem oloop_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P) (hok : OkL lim N d 5)
    (hN : 0 < N) {D : Instance ℤ N} (hD : DenseWF N D) {mem0 : ℕ → ℤ} (hDA0 : DenseArr mem0 N D)
    {L' : ℕ} (hL' : L' < 2 * N + 3) (σ : State)
    (hB : BaseL N σ.loc) (l9 : σ.loc 9 = L')
    (hM : MI mem0 D ((L' : ℤ) - 2) 0 σ.mem) :
    Ends lim P d oLoopS σ (TOL N) (fun σ' => (∀ x, x < 10 → σ'.loc x = σ.loc x) ∧
      MI mem0 D ((L' : ℤ) - 2 + 1) 0 σ'.mem) := by
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  unfold oLoopS TOL
  refine Ends.forL' (x := 10) 0 2 (TDL N)
    (fun j σ' => (∀ x, x < 10 → σ'.loc x = σ.loc x) ∧ σ'.loc 10 = j ∧
      MI mem0 D ((L' : ℤ) - 2) (j * (N + 2) * RB N) σ'.mem)
    (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (Nat.zero_le _) (by push_cast; omega)
    ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => ?_, by simp, by simpa using hM⟩
    simp [Function.update_apply, show x ≠ 10 by omega]
  · rintro j σ' - - ⟨e, f10, -⟩
    exact ⟨f10, by simp [Expr.Safe]; omega, by simp [Expr.val]⟩
  · rintro j σ' - hj ⟨e, f10, hm⟩
    refine Ends.mono (dloop_ok (o := j) hP hPu hok hN hD hDA0 hL' hj σ'
      (hB.of9 (fun x hx => e x (by omega))) (by rw [e 9 (by omega)]; exact l9) f10 hm) le_rfl ?_
    rintro σ'' ⟨hl, hm'⟩
    refine ⟨by rw [hl 10 (by omega)]; exact f10, fun x hx => ?_, by simp, ?_⟩
    · simp only [State.setv_loc, Function.update_apply, if_neg (show x ≠ 10 by omega)]
      rw [hl x (by omega)]; exact e x hx
    · simpa using hm'
  · simp [forOv, Expr.cost]
    omega
  · rintro σ' ⟨e, -, hm⟩
    refine ⟨e, ?_, hm.2⟩
    exact gtab_congr (fun t _ => cur_level D _ t) hm.1
theorem level_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P) (hok : OkL lim N d 5)
    (hN : 0 < N) {D : Instance ℤ N} (hD : DenseWF N D) {mem0 : ℕ → ℤ} (hDA0 : DenseArr mem0 N D)
    (σ : State) (hB : BaseL N σ.loc) (hM : MI mem0 D (-2) 0 σ.mem) :
    Ends lim P d levelS σ (TLL N) (fun σ' => (∀ x, x < 9 → σ'.loc x = σ.loc x) ∧
      MI mem0 D (2 * N + 1) 0 σ'.mem) := by
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have hGT := (szZ N).2.1
  have hGS : (0 : ℤ) ≤ GSZ N := by positivity
  have hb := (szZ N).2.2.2.2.2.2.2.2.2.2
  have b0 := hB.1
  unfold levelS TLL
  refine Ends.forL' (x := 9) 0 (2 * N + 3) (TOL N)
    (fun j σ' => (∀ x, x < 9 → σ'.loc x = σ.loc x) ∧ σ'.loc 9 = j ∧
      MI mem0 D ((j : ℤ) - 2) 0 σ'.mem)
    (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (Nat.zero_le _) (by push_cast; omega)
    ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => ?_, by simp, by simpa using hM⟩
    simp [Function.update_apply, show x ≠ 9 by omega]
  · rintro j σ' - - ⟨e, f9, -⟩
    refine ⟨f9, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, abs_le]; rw [e 0 (by omega), b0]
      push_cast
      have h4N := word_4N hok.word
      constructorm* _ ∧ _
      all_goals first | exact True.intro | omega
    · simp only [Expr.val, Op.eval]; rw [e 0 (by omega), b0]; push_cast; ring
  · rintro j σ' - hj ⟨e, f9, hm⟩
    refine Ends.mono (oloop_ok (L' := j) hP hPu hok hN hD hDA0 hj σ'
      (hB.of9 (fun x hx => e x hx)) f9 hm) le_rfl ?_
    rintro σ'' ⟨hl, hm'⟩
    refine ⟨by rw [hl 9 (by omega)]; exact f9, fun x hx => ?_, by simp, ?_⟩
    · simp only [State.setv_loc, Function.update_apply, if_neg (show x ≠ 9 by omega)]
      rw [hl x (by omega)]; exact e x hx
    · simp only [State.setv_mem]
      rw [show ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 2 + 1 by push_cast; ring]
      exact hm'
  · simp [forOv, Expr.cost]
    have : (2 * N + 3) * (12 + TOL N) = (2 * N + 3) * (TOL N + 12) := by ring
    omega
  · rintro σ' ⟨e, -, hm⟩
    refine ⟨e, ?_⟩
    rw [show (2 * (N : ℤ) + 1) = ((2 * N + 3 : ℕ) : ℤ) - 2 by push_cast; ring]
    exact hm
end
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
def AM (σ : State) : Expr → Prop
  | .const _ => True
  | .var x => 0 ≤ σ.loc x
  | .op .add a b => AM σ a ∧ AM σ b
  | .op .mul a b => AM σ a ∧ AM σ b ∧ 1 ≤ a.val σ ∧ 1 ≤ b.val σ
  | .op .sub _ _ => False
  | .load _ => False
theorem am_nonneg (σ : State) : ∀ e : Expr, AM σ e → 0 ≤ e.val σ
  | .const n, _ => by simp [Expr.val]
  | .var _, h => h
  | .op .add a b, h => by
    have := am_nonneg σ a h.1; have := am_nonneg σ b h.2
    simp only [Expr.val, Op.eval]; omega
  | .op .mul a b, h => by
    have h1 := h.2.2.1; have h2 := h.2.2.2
    simp only [Expr.val, Op.eval]; nlinarith
  | .op .sub _ _, h => h.elim
  | .load _, h => h.elim
theorem am_safe (lim : Limits) (σ : State) : ∀ e : Expr, AM σ e → e.val σ ≤ lim.word →
    e.Safe lim σ
  | .const n, _, hv => hv
  | .var _, _, _ => trivial
  | .op .add a b, h, hv => by
    have h1 := am_nonneg σ a h.1; have h2 := am_nonneg σ b h.2
    simp only [Expr.val, Op.eval] at hv
    exact ⟨am_safe lim σ a h.1 (by omega), am_safe lim σ b h.2 (by omega),
      by simp only [Expr.val, Op.eval]; rw [abs_le]; constructor <;> omega⟩
  | .op .mul a b, h, hv => by
    have h1 := h.2.2.1; have h2 := h.2.2.2
    simp only [Expr.val, Op.eval] at hv
    have e1 : a.val σ ≤ a.val σ * b.val σ := by nlinarith
    have e2 : b.val σ ≤ a.val σ * b.val σ := by nlinarith
    exact ⟨am_safe lim σ a h.1 (by omega), am_safe lim σ b h.2.1 (by omega),
      by simp only [Expr.val, Op.eval]; rw [abs_le]; constructor <;> nlinarith⟩
  | .op .sub _ _, h, _ => h.elim
  | .load _, h, _ => h.elim
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem setAM {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr} {s : Stmt} (a : ℤ)
    (hA : AM σ e) (hv : e.val σ = a) (hw : a ≤ lim.word) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x a) (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  setBv (am_safe _ _ _ hA (hv ▸ hw)) hv hT h
theorem gtE_facts {N : ℕ} (σ : State) (h0 : σ.loc 0 = N) (hN : 0 < N) :
    AM σ gtE ∧ gtE.val σ = GT N := by
  have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · simp only [gtE, AM, Expr.val, Op.eval, Nat.cast_ofNat]
    rw [h0]
    have p1 : (1 : ℤ) ≤ (3 * (N : ℤ) + 5) * (3 * (N : ℤ) + 5) := by nlinarith
    have p2 : (1 : ℤ) ≤ 8 * ((N : ℤ) + 4) := by nlinarith
    constructorm* _ ∧ _
    all_goals first | exact True.intro | omega | nlinarith | norm_num
  · simp only [gtE, Expr.val, Op.eval, Nat.cast_ofNat]; rw [h0, gt_eq]
theorem ecE_facts {N : ℕ} (σ : State) (h0 : σ.loc 0 = N) (hN : 0 < N) :
    AM σ (v 0 *' v 0 +' k 1) ∧ (v 0 *' v 0 +' k 1).val σ = EC N := by
  have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · simp only [AM, Expr.val]; rw [h0]; exact ⟨⟨by omega, by omega, hNZ, hNZ⟩, trivial⟩
  · simp only [Expr.val, Op.eval]; rw [h0]; unfold EC; push_cast; ring
theorem hcE_facts {N : ℕ} (σ : State) (h0 : σ.loc 0 = N) :
    AM σ ((v 0 +' k 1) *' (v 0 +' k 1)) ∧ ((v 0 +' k 1) *' (v 0 +' k 1)).val σ = HC N := by
  have hNZ : (0 : ℤ) ≤ N := by positivity
  refine ⟨?_, ?_⟩
  · simp only [AM, Expr.val, Op.eval]; rw [h0]
    exact ⟨⟨by omega, trivial⟩, ⟨by omega, trivial⟩, by push_cast; omega, by push_cast; omega⟩
  · simp only [Expr.val, Op.eval]; rw [h0]; unfold HC; push_cast; ring
theorem mulE_facts (σ : State) {x y a b : ℕ} (hx : σ.loc x = a) (hy : σ.loc y = b) (ha : 1 ≤ a)
    (hb : 1 ≤ b) : AM σ (v x *' v y) ∧ (v x *' v y).val σ = ((a * b : ℕ) : ℤ) := by
  refine ⟨?_, ?_⟩
  · simp only [AM, Expr.val]; rw [hx, hy]
    exact ⟨by positivity, by positivity, by exact_mod_cast ha, by exact_mod_cast hb⟩
  · simp only [Expr.val, Op.eval]; rw [hx, hy]; push_cast; ring
theorem rbE_facts {N : ℕ} (σ : State) (h0 : σ.loc 0 = N) (h6 : σ.loc 6 = S3 N) :
    AM σ ((v 0 +' k 1) *' v 6) ∧ ((v 0 +' k 1) *' v 6).val σ = RB N := by
  have p := S3_pos N
  refine ⟨?_, ?_⟩
  · simp only [AM, Expr.val, Op.eval]; rw [h0, h6]
    exact ⟨⟨by positivity, trivial⟩, by positivity, by push_cast; omega, by exact_mod_cast p⟩
  · simp only [Expr.val, Op.eval]; rw [h0, h6]; unfold RB; push_cast; ring
theorem gszE_facts {N : ℕ} (σ : State) (h0 : σ.loc 0 = N) (h5 : σ.loc 5 = RB N) :
    AM σ (k 2 *' (v 0 +' k 2) *' (v 0 +' k 2) *' v 5) ∧
      (k 2 *' (v 0 +' k 2) *' (v 0 +' k 2) *' v 5).val σ = GSZ N := by
  have p := RB_pos N
  have hNZ : (0 : ℤ) ≤ N := by positivity
  refine ⟨?_, ?_⟩
  · simp only [AM, Expr.val, Op.eval, Nat.cast_ofNat]; rw [h0, h5]
    refine ⟨⟨⟨trivial, ⟨by omega, trivial⟩, by norm_num, by omega⟩, ⟨by omega, trivial⟩,
      by nlinarith, by omega⟩, by positivity, by nlinarith, by exact_mod_cast p⟩
  · simp only [Expr.val, Op.eval, Nat.cast_ofNat]; rw [h0, h5, GSZ_eq]; push_cast; ring
theorem setup_ok {N : ℕ} (hW : (2 ^ 20 * ((SPACE N : ℤ) + 1)) ≤ lim.word) (hN : 0 < N)
    (σ : State) (h0 : σ.loc 0 = N) :
    Ends lim P d setupS σ 100 (fun σ' => BaseL N σ'.loc ∧ σ'.mem = σ.mem) := by
  obtain ⟨-, hw3, hwG⟩ := word_N hW
  obtain ⟨-, z2, z3, z4, z5, z6, z7, z8, z9, -⟩ := szZ N
  have hGS : (0 : ℤ) ≤ GSZ N := by positivity
  have hGT : (0 : ℤ) ≤ GT N := by positivity
  unfold setupS
  obtain ⟨a1, v1⟩ := gtE_facts σ h0 hN
  refine setAM (GT N) a1 v1 (by omega) (by simp [gtE, Expr.cost]) ?_
  obtain ⟨a3, v3⟩ := ecE_facts (σ.setv 1 (GT N)) (by simp [h0]) hN
  refine setAM (EC N) a3 v3 (by omega) (by simp [gtE, Expr.cost]) ?_
  obtain ⟨a4, v4⟩ := hcE_facts (N := N) ((σ.setv 1 (GT N)).setv 3 (EC N)) (by simp [h0])
  refine setAM (HC N) a4 v4 (by omega) (by simp [gtE, Expr.cost]) ?_
  obtain ⟨a8, v8⟩ := mulE_facts (x := 3) (y := 4) (((σ.setv 1 (GT N)).setv 3 (EC N)).setv 4 (HC N))
    (by simp) (by simp) (EC_pos N) (HC_pos N)
  refine setAM (S1 N) a8 (by rw [v8]; rfl) (by omega) (by simp [gtE, Expr.cost]) ?_
  obtain ⟨a7, v7⟩ := mulE_facts (x := 3) (y := 8)
    ((((σ.setv 1 (GT N)).setv 3 (EC N)).setv 4 (HC N)).setv 8 (S1 N))
    (by simp [Function.update_apply]) (by simp) (EC_pos N) (S1_pos N)
  refine setAM (S2 N) a7 (by rw [v7]; rfl) (by omega) (by simp [gtE, Expr.cost]) ?_
  obtain ⟨a6, v6⟩ := mulE_facts (x := 3) (y := 7)
    (((((σ.setv 1 (GT N)).setv 3 (EC N)).setv 4 (HC N)).setv 8 (S1 N)).setv 7 (S2 N))
    (by simp [Function.update_apply]) (by simp) (EC_pos N) (S2_pos N)
  refine setAM (S3 N) a6 (by rw [v6]; rfl) (by omega) (by simp [gtE, Expr.cost]) ?_
  obtain ⟨a5, v5⟩ := rbE_facts (N := N)
    ((((((σ.setv 1 (GT N)).setv 3 (EC N)).setv 4 (HC N)).setv 8 (S1 N)).setv 7 (S2 N)).setv 6
      (S3 N)) (by simp [Function.update_apply, h0]) (by simp)
  refine setAM (RB N) a5 v5 (by omega) (by simp [gtE, Expr.cost]) ?_
  obtain ⟨a2, v2⟩ := gszE_facts (N := N)
    (((((((σ.setv 1 (GT N)).setv 3 (EC N)).setv 4 (HC N)).setv 8 (S1 N)).setv 7 (S2 N)).setv 6
      (S3 N)).setv 5 (RB N)) (by simp [Function.update_apply, h0]) (by simp)
  refine setLv (a := (GSZ N : ℤ)) (am_safe _ _ _ a2 (by rw [v2]; omega)) v2
    (by simp [gtE, Expr.cost]) ?_
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp [Function.update_apply, h0]
def TClear (N : ℕ) : ℕ := GSZ N * 13 + 6
theorem clear_ok {N : ℕ} (hok : OkL lim N d 5) (σ : State) (hB : BaseL N σ.loc) :
    Ends lim P d clearS σ (TClear N) (fun σ' => (∀ x, x < 31 → σ'.loc x = σ.loc x) ∧
      (∀ a, a < GT N ∨ GT N + GSZ N ≤ a → σ'.mem a = σ.mem a) ∧
      (∀ a, GT N ≤ a → a < GT N + GSZ N → σ'.mem a = 0)) := by
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have hsp := hok.space
  have hGT := (szZ N).2.1
  have hGS : (0 : ℤ) ≤ GSZ N := by positivity
  have hSP : GT N + GSZ N + 8 = SPACE N := rfl
  have b1 := hB.2.1
  have b2 := hB.2.2.1
  unfold clearS TClear
  refine Ends.forL' (x := 31) 0 (GSZ N) 5
    (fun j σ' => (∀ x, x ≠ 31 → σ'.loc x = σ.loc x) ∧ σ'.loc 31 = j ∧
      (∀ a, a < GT N ∨ GT N + j ≤ a → σ'.mem a = σ.mem a) ∧
      (∀ a, GT N ≤ a → a < GT N + j → σ'.mem a = 0))
    (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (Nat.zero_le _) (by omega) ?_ ?_ ?_
    (by simp [forOv, Expr.cost]; omega) ?_
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], by simp, fun a _ => rfl,
      fun a h1 h2 => by omega⟩
  · rintro j σ' - - ⟨e, f, -⟩
    exact ⟨f, trivial, by simp only [Expr.val]; rw [e 2 (by decide), b2]⟩
  · rintro j σ' - hj ⟨e, f, m1, m2⟩
    have hv : (v 1 +' v 31).val σ' = ((GT N + j : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval]; rw [e 1 (by decide), b1, f]; push_cast; ring
    refine Ends.storeL ?_ (by simp [Expr.Safe]; omega) ?_ (by simp [Expr.cost]) ?_
    · refine ⟨trivial, trivial, ?_⟩
      show |(v 1 +' v 31).val σ'| ≤ lim.word
      rw [hv, abs_le]; push_cast; constructor <;> omega
    · rw [hv]; refine ⟨by positivity, ?_⟩
      have : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
      push_cast at this ⊢; omega
    · rw [hv, Int.toNat_natCast]
      refine ⟨f, fun x hx => ?_, by simp [Function.update_apply], fun a ha => ?_,
        fun a h1 h2 => ?_⟩
      · simp [Function.update_apply, hx, e x hx]
      · simp only [State.setv_mem, State.setm_mem, Function.update_apply]
        rw [if_neg (by omega)]; exact m1 a (by omega)
      · simp only [State.setv_mem, State.setm_mem, Function.update_apply]
        split_ifs with h
        · simp [Expr.val]
        · exact m2 a h1 (by omega)
  · rintro σ' ⟨e, -, m1, m2⟩
    exact ⟨fun x hx => e x (by omega), m1, m2⟩
end
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
theorem rcode_clean {N : ℕ} (o : Bool) (i j : ℤ) :
    rcode N (⟨o, i, j, 0, none, none, none, ∅⟩ : BatchState N) = N * (N + 1) + N := by
  simp [rcode, ecode, hcode, hc1, hc2]
theorem gidx_init {N : ℕ} (D : Instance ℤ N) :
    gidx N (init D) = (N + 2) * (N + 2) * RB N + (N * (N + 1) + N) := by
  rw [gidx_eq]
  have := rcode_clean (N := N) true (-1) (-1)
  simp only [init, oc] at this ⊢
  rw [this]; simp
theorem init_valid' {N : ℕ} (D : Instance ℤ N) : Valid N (init D) := init_valid D
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem init_ok {N : ℕ} (hok : OkL lim N d 5) (hN : 0 < N) (D : Instance ℤ N)
    (σ : State) (hB : BaseL N σ.loc) {mem0 : ℕ → ℤ}
    (hm1 : ∀ a, a < GT N ∨ GT N + GSZ N ≤ a → σ.mem a = mem0 a)
    (hm2 : ∀ a, GT N ≤ a → a < GT N + GSZ N → σ.mem a = 0) :
    Ends lim P d initS σ 30 (fun σ' => σ'.loc = σ.loc ∧ MI mem0 D (-2) 0 σ'.mem) := by
  obtain ⟨b0, b1, -, -, -, b5, -⟩ := hB
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have hsp := hok.space
  have hSP : GT N + GSZ N + 8 = SPACE N := rfl
  have hgl := gidx_lt (init_valid D)
  have hgi := gidx_init D
  have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hRB : (1 : ℤ) ≤ RB N := by exact_mod_cast RB_pos N
  have hAM : AM σ (v 1 +' initE) := by
    simp only [initE, AM, Expr.val, Op.eval, Nat.cast_ofNat]; rw [b0, b1, b5]
    constructorm* _ ∧ _
    all_goals first | exact True.intro | positivity | omega | nlinarith
  have hval : (v 1 +' initE).val σ = ((GT N + gidx N (init D) : ℕ) : ℤ) := by
    simp only [initE, Expr.val, Op.eval, Nat.cast_ofNat]; rw [b0, b1, b5, hgi]; push_cast; ring
  have hlt : GT N + gidx N (init D) < GT N + GSZ N := by omega
  have hltZ : ((GT N + gidx N (init D) : ℕ) : ℤ) < GT N + GSZ N := by exact_mod_cast hlt
  unfold initS
  refine Ends.storeL (am_safe _ _ _ hAM (by rw [hval]; omega)) (by simp [Expr.Safe]; omega) ?_
    (by simp [initE, Expr.cost]) ?_
  · rw [hval]; refine ⟨by positivity, ?_⟩
    have : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
    push_cast at this hltZ ⊢; omega
  · rw [hval, Int.toNat_natCast]
    refine ⟨rfl, ?_, ?_⟩
    · intro t ht
      have hgt := gidx_lt ht
      simp only [State.setm_mem, Function.update_apply]
      by_cases he : GT N + gidx N t = GT N + gidx N (init D)
      · have : t = init D := gidx_inj ht (init_valid D) (by omega)
        subst this
        simp [Expr.val, cur_init D ht]
      · rw [if_neg he, hm2 _ (by omega) (by omega), cur_init D ht]
        refine ⟨Or.inl rfl, by simp, fun h => ?_⟩
        exact absurd (by rw [h]) he
    · intro a ha
      have hr := ha (RG N) (by simp)
      simp only [RG] at hr
      simp only [State.setm_mem, Function.update_apply]
      rw [if_neg (by omega)]
      exact hm1 a hr
def TMax (N : ℕ) : ℕ := 28 * N + 8
theorem maxS_ok {N : ℕ} (hok : OkL lim N d 5) (hN : 0 < N) {x : ℕ} (hx : x ≠ 34) (hx0 : x ≠ 0)
    {arr : Expr} {A : ℕ} {f : Fin N → ℤ} (hf : ∀ w, 0 ≤ f w ∧ f w < N)
    (hA : A + N ≤ GT N) (harr : ∀ σ' : State, σ'.loc 0 = N → arr.Safe lim σ' ∧ arr.val σ' = A)
    (hac : arr.cost = 5) (σ : State) (h0 : σ.loc 0 = N)
    (hmem : ∀ w : Fin N, σ.mem (A + w) = f w) :
    Ends lim P d (maxS x arr) σ (TMax N) (fun σ' => σ'.loc x = maxRank f ∧
      (∀ y, y ≠ x → y ≠ 34 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem) := by
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have hsp := hok.space
  have hSP : GT N + GSZ N + 8 = SPACE N := rfl
  have hGS : (0 : ℤ) ≤ GSZ N := by positivity
  unfold maxS TMax
  refine Ends.setB (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
  refine Ends.forL' (x := 34) 0 N 20
    (fun j σ' => (∀ y, y ≠ x → y ≠ 34 → σ'.loc y = σ.loc y) ∧ σ'.loc 34 = j ∧ σ'.mem = σ.mem ∧
      0 ≤ σ'.loc x ∧ (∀ w : Fin N, (w : ℕ) < j → f w ≤ σ'.loc x) ∧
      (σ'.loc x = 0 ∨ ∃ w : Fin N, σ'.loc x = f w))
    (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (Nat.zero_le _) (by omega) ?_ ?_ ?_
    (by simp [forOv, Expr.cost]; omega) ?_
  · refine ⟨fun y h1 h2 => by simp [Function.update_apply, h1, h2], by simp, rfl, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hx, Expr.val]
    · intro w hw; omega
    · left; simp [Function.update_apply, hx, Expr.val]
  · rintro j σ' - - ⟨e, f34, -⟩
    exact ⟨f34, trivial, by simp only [Expr.val]; rw [e 0 (Ne.symm hx0) (by decide), h0]⟩
  · rintro j σ' - hj ⟨e, f34, fm, p0, p1, p2⟩
    have g0 : σ'.loc 0 = N := by rw [e 0 (Ne.symm hx0) (by decide), h0]
    obtain ⟨as, av⟩ := harr σ' g0
    have hld : (arr +' v 34).val σ' = ((A + j : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval]; rw [av, f34]; push_cast; ring
    have hAj : A + j < GT N := by omega
    have hsafe : (Expr.load (arr +' v 34)).Safe lim σ' := by
      refine ⟨⟨as, trivial, ?_⟩, ?_⟩
      · show |(arr +' v 34).val σ'| ≤ lim.word
        rw [hld, abs_le]; push_cast
        have : ((A + j : ℕ) : ℤ) < GT N := by exact_mod_cast hAj
        push_cast at this; constructor <;> omega
      · rw [hld]; refine ⟨by positivity, ?_⟩
        have : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
        have : ((A + j : ℕ) : ℤ) < GT N := by exact_mod_cast hAj
        push_cast at this ⊢; omega
    have hlv : (Expr.load (arr +' v 34)).val σ' = f ⟨j, hj⟩ := by
      simp only [Expr.val] at hld ⊢; rw [hld, Int.toNat_natCast, fm]; exact hmem ⟨j, hj⟩
    obtain ⟨fa, fb⟩ := hf ⟨j, hj⟩
    refine Ends.iteL ⟨trivial, hsafe⟩ (by simp [Cond.cost, Expr.cost, hac]) ?_ ?_
    · intro hc
      simp only [Cond.Holds] at hc
      rw [hlv] at hc
      change σ'.loc x < f ⟨j, hj⟩ at hc
      refine Ends.setL hsafe (by simp [Cond.cost, Expr.cost, hac]) ?_
      rw [hlv]
      refine ⟨by simp [Function.update_apply, Ne.symm hx, f34], fun y h1 h2 => ?_, by simp, by simp [fm],
        ?_, ?_, ?_⟩
      · simp [Function.update_apply, h1, h2, e y h1 h2]
      · simp [Function.update_apply, hx]; exact fa
      · intro w hw
        simp only [State.setv_loc, Function.update_apply, if_neg hx, ↓reduceIte]
        rcases Nat.lt_or_ge w j with h | h
        · have := p1 w h; omega
        · have : w = ⟨j, hj⟩ := Fin.ext (show (w : ℕ) = j by omega)
          rw [this]
      · right; refine ⟨⟨j, hj⟩, ?_⟩; simp [Function.update_apply, hx]
    · intro hc
      simp only [Cond.Holds] at hc
      rw [hlv] at hc
      change ¬ (σ'.loc x < f ⟨j, hj⟩) at hc
      refine Ends.skip' ⟨f34, fun y h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Function.update_apply, h1, h2, e y h1 h2]
      · simp [Function.update_apply]
      · simp [fm]
      · simp [Function.update_apply, hx]; exact p0
      · intro w hw
        simp only [State.setv_loc, Function.update_apply, if_neg hx]
        rcases Nat.lt_or_ge w j with h | h
        · exact p1 w h
        · have : w = ⟨j, hj⟩ := Fin.ext (show (w : ℕ) = j by omega)
          rw [this]; omega
      · simp only [State.setv_loc, Function.update_apply, if_neg hx]; exact p2
  · rintro σ' ⟨e, -, fm, p0, p1, p2⟩
    refine ⟨?_, e, fm⟩
    exact (maxRank_eq f _ hN (fun w => (hf w).1) p0 (fun w => p1 w w.isLt)
      (by rcases p2 with h | ⟨w, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨w, h⟩)).symm
end
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
noncomputable def accS {N : ℕ} (D : Instance ℤ N) (o : Bool) : BatchState N :=
  if o then ⟨true, maxRank D.a, maxRank D.b, 0, none, none, none, ∅⟩
  else ⟨false, maxRank D.b, maxRank D.a, 0, none, none, none, ∅⟩
theorem acc_iff {N : ℕ} (D : Instance ℤ N) (s : BatchState N) :
    Accepting D s ↔ s = accS D true ∨ s = accS D false := by
  obtain ⟨o, i, j, q, ea, eb, z, h⟩ := s
  cases o <;> simp [Accepting, localInstance, Instance.swap, accS]
theorem mr_range {N : ℕ} (hN : 0 < N) (f : Fin N → ℤ) (hf : ∀ w, 0 ≤ f w ∧ f w < N) :
    0 ≤ maxRank f ∧ maxRank f ≤ N - 1 := by
  refine ⟨le_trans (hf ⟨0, hN⟩).1 (le_maxRank f _), maxRank_le f _ (by omega) ?_⟩
  intro w; have := (hf w).2; omega
theorem flagIte {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {Q : State → Prop}
    {e : Expr} {s : Stmt} (c : ℤ) (hs : e.Safe lim σ) (hw : (1 : ℤ) ≤ lim.word)
    (hv : e.val σ = c)
    (h1 : c = 1 → Ends lim P d s (σ.setv 30 1) T Q) (h2 : c ≠ 1 → Ends lim P d s σ T Q) :
    Ends lim P d (.seq (.ite (.eq e (k 1)) (.set 30 (k 1)) .skip) s) σ (e.cost + 5 + T) Q := by
  refine Ends.iteB ⟨hs, by simpa [Expr.Safe] using hw⟩ (by simp [Cond.cost, Expr.cost]; omega)
    ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Nat.cast_one, hv] at hc
    refine Ends.setB (by simpa [Expr.Safe] using hw) (by simp [Cond.cost, Expr.cost]; omega) ?_
    simp only [Expr.val, Nat.cast_one]
    exact Ends.mono (h1 hc) (by simp [Cond.cost, Expr.cost]; omega) (fun _ h => h)
  · intro hc
    simp only [Cond.Holds, Expr.val, Nat.cast_one, hv] at hc
    exact Ends.skipB (Ends.mono (h2 hc) (by simp [Cond.cost, Expr.cost]; omega) (fun _ h => h))
theorem idx1_facts {N a b : ℕ} (hN : 0 < N) (σ : State) (h0 : σ.loc 0 = N)
    (h1 : σ.loc 1 = GT N) (h5 : σ.loc 5 = RB N) (h32 : σ.loc 32 = a) (h33 : σ.loc 33 = b) :
    AM σ (v 1 +' idx1E) ∧ (v 1 +' idx1E).val σ =
      ((GT N + (((N + 2 + a + 1) * (N + 2) + b + 1) * RB N + (N * (N + 1) + N)) : ℕ) : ℤ) := by
  have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hRB : (1 : ℤ) ≤ RB N := by exact_mod_cast RB_pos N
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  have hG : (0 : ℤ) ≤ GT N := by positivity
  refine ⟨?_, ?_⟩
  · simp only [idx1E, AM, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one]
    rw [h0, h1, h5, h32, h33]
    constructorm* _ ∧ _
    all_goals first | exact True.intro | omega | nlinarith
  · simp only [idx1E, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one]
    rw [h0, h1, h5, h32, h33]; push_cast; ring
theorem idx0_facts {N a b : ℕ} (hN : 0 < N) (σ : State) (h0 : σ.loc 0 = N)
    (h1 : σ.loc 1 = GT N) (h5 : σ.loc 5 = RB N) (h32 : σ.loc 32 = a) (h33 : σ.loc 33 = b) :
    AM σ (v 1 +' idx0E) ∧ (v 1 +' idx0E).val σ =
      ((GT N + (((b + 1) * (N + 2) + a + 1) * RB N + (N * (N + 1) + N)) : ℕ) : ℤ) := by
  have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hRB : (1 : ℤ) ≤ RB N := by exact_mod_cast RB_pos N
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  have hG : (0 : ℤ) ≤ GT N := by positivity
  refine ⟨?_, ?_⟩
  · simp only [idx0E, AM, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one]
    rw [h0, h1, h5, h32, h33]
    constructorm* _ ∧ _
    all_goals first | exact True.intro | omega | nlinarith
  · simp only [idx0E, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one]
    rw [h0, h1, h5, h32, h33]; push_cast; ring
def TAcc (N : ℕ) : ℕ := 2 * TMax N + 100
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem accept_ok {N : ℕ} (hok : OkL lim N d 5) (hN : 0 < N) {D : Instance ℤ N}
    (hD : DenseWF N D) (σ : State) (hB : BaseL N σ.loc) (hDA : DenseArr σ.mem N D)
    (hG : GTab σ.mem N (Cur D (2 * N + 1) 0)) :
    Ends lim P d acceptS σ (TAcc N) (fun σ' => (σ'.loc 0 = 0 ∨ σ'.loc 0 = 1) ∧
      (σ'.loc 0 = 1 ↔ ∃ s, Accepting D s ∧ Relation.ReflTransGen (BatchArc D) (init D) s) ∧
      σ'.mem = σ.mem) := by
  obtain ⟨b0, b1, -, -, -, b5, -⟩ := hB
  obtain ⟨-, hw3, hwG⟩ := word_N hok.word
  have h4N := word_4N hok.word
  have hsp := hok.space
  have hSP : GT N + GSZ N + 8 = SPACE N := rfl
  have hGTb := (sizes N).2.2.2.2.2.2.2.2.2
  have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN
  have hRB : (1 : ℤ) ≤ RB N := by exact_mod_cast RB_pos N
  obtain ⟨ra0, ra1⟩ := mr_range hN D.a hD.2.1
  obtain ⟨rb0, rb1⟩ := mr_range hN D.b hD.2.2.1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, maxRank D.a = a := ⟨(maxRank D.a).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, maxRank D.b = b := ⟨(maxRank D.b).toNat, by omega⟩
  have haN : a < N := by omega
  have hbN : b < N := by omega
  have hv1 : Valid N (accS D true) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [accS] <;> omega
  have hv0 : Valid N (accS D false) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [accS] <;> omega
  have hl1 : lev (accS D true) ≤ 2 * N + 1 := by simp [accS, lev]; omega
  have hl0 : lev (accS D false) ≤ 2 * N + 1 := by simp [accS, lev]; omega
  have hg1 : gidx N (accS D true) = ((N + 2 + a + 1) * (N + 2) + b + 1) * RB N + (N * (N + 1) + N) := by
    rw [gidx_eq]; simp only [accS, if_true]; rw [rcode_clean]; simp only [oc, if_true]
    rw [ha, hb]; simp only [show ((a : ℤ) + 1).toNat = a + 1 by omega,
      show ((b : ℤ) + 1).toNat = b + 1 by omega]; ring
  have hg0 : gidx N (accS D false) = ((b + 1) * (N + 2) + a + 1) * RB N + (N * (N + 1) + N) := by
    rw [gidx_eq]; simp only [accS, Bool.false_eq_true, ↓reduceIte]; rw [rcode_clean]; simp only [oc]
    rw [ha, hb]; simp only [show ((a : ℤ) + 1).toNat = a + 1 by omega,
      show ((b : ℤ) + 1).toNat = b + 1 by omega]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hgl1 := gidx_lt hv1
  have hgl0 := gidx_lt hv0
  have hreach : (∃ s, Accepting D s ∧ Relation.ReflTransGen (BatchArc D) (init D) s) ↔
      Reach D (accS D true) ∨ Reach D (accS D false) := by
    constructor
    · rintro ⟨s, hs, hr⟩
      rcases (acc_iff D s).1 hs with rfl | rfl
      · exact Or.inl hr
      · exact Or.inr hr
    · rintro (h | h)
      · exact ⟨_, (acc_iff D _).2 (Or.inl rfl), h⟩
      · exact ⟨_, (acc_iff D _).2 (Or.inr rfl), h⟩
  have hc1 := hG _ hv1
  have hc0 := hG _ hv0
  rw [cur_reach hD hv1 hl1] at hc1
  rw [cur_reach hD hv0 hl0] at hc0
  have hdaE : ∀ σ' : State, σ'.loc 0 = N → daE.Safe lim σ' ∧ daE.val σ' = DA N := by
    intro σ' h0
    refine ⟨?_, ?_⟩
    · simp only [daE, Expr.Safe, Expr.val, Op.eval, abs_le, Nat.cast_ofNat, h0]
      constructorm* _ ∧ _
      all_goals first | exact True.intro | omega
    · simp only [daE, Expr.val, Op.eval, Nat.cast_ofNat, h0]; unfold DA BASE; push_cast; ring
  have hdbE : ∀ σ' : State, σ'.loc 0 = N → dbE.Safe lim σ' ∧ dbE.val σ' = DB N := by
    intro σ' h0
    refine ⟨?_, ?_⟩
    · simp only [dbE, Expr.Safe, Expr.val, Op.eval, abs_le, Nat.cast_ofNat, h0]
      constructorm* _ ∧ _
      all_goals first | exact True.intro | omega
    · simp only [dbE, Expr.val, Op.eval, Nat.cast_ofNat, h0]; unfold DB BASE; push_cast; ring
  unfold acceptS TAcc
  refine Ends.seqB (T₁ := TMax N) (by omega) ?_
  refine Ends.mono (maxS_ok (x := 32) (arr := daE) (A := DA N) (f := D.a) hok hN (by decide)
    (by decide) hD.2.1 (by unfold DA BASE; omega)
    hdaE
    rfl σ b0 (fun w => (hDA w).2.1)) le_rfl ?_
  rintro σ1 ⟨m1, e1, me1⟩
  refine Ends.seqB (T₁ := TMax N) (by omega) ?_
  refine Ends.mono (maxS_ok (x := 33) (arr := dbE) (A := DB N) (f := D.b) hok hN (by decide)
    (by decide) hD.2.2.1 (by unfold DB BASE GT KMS KB; omega)
    hdbE
    rfl σ1 (by rw [e1 0 (by decide) (by decide)]; exact b0)
    (fun w => by rw [me1]; exact (hDA w).2.2.1)) le_rfl ?_
  rintro σ2 ⟨m2, e2, me2⟩
  have g : ∀ y, y ≠ 32 → y ≠ 33 → y ≠ 34 → σ2.loc y = σ.loc y := by
    intro y h1 h2 h3; rw [e2 y h2 h3, e1 y h1 h3]
  have g32 : σ2.loc 32 = a := by rw [e2 32 (by decide) (by decide), m1, ha]
  have g33 : σ2.loc 33 = b := by rw [m2, hb]
  have gm : σ2.mem = σ.mem := by rw [me2, me1]
  refine Ends.setB (by simp [Expr.Safe]; omega) (by simp [Expr.cost]; omega) ?_
  set σ3 := σ2.setv 30 (Expr.val σ2 (k 0)) with hσ3
  have l0 : σ3.loc 0 = N := by simp [σ3, Function.update_apply, g 0 (by decide) (by decide) (by decide), b0]
  have l1 : σ3.loc 1 = GT N := by simp [σ3, Function.update_apply, g 1 (by decide) (by decide) (by decide), b1]
  have l5 : σ3.loc 5 = RB N := by simp [σ3, Function.update_apply, g 5 (by decide) (by decide) (by decide), b5]
  have l32 : σ3.loc 32 = a := by simp [σ3, Function.update_apply, g32]
  have l33 : σ3.loc 33 = b := by simp [σ3, Function.update_apply, g33]
  have l30 : σ3.loc 30 = 0 := by simp [σ3, Expr.val]
  have lm : σ3.mem = σ.mem := by simp [σ3, gm]
  obtain ⟨am1, vv1⟩ := idx1_facts hN σ3 l0 l1 l5 l32 l33
  rw [← hg1] at vv1
  have hA1 : GT N + gidx N (accS D true) < SPACE N := by omega
  have hA1Z : ((GT N + gidx N (accS D true) : ℕ) : ℤ) < SPACE N := by exact_mod_cast hA1
  have hspZ : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have ls1 : (Expr.load (v 1 +' idx1E)).Safe lim σ3 :=
    ⟨am_safe _ _ _ am1 (by rw [vv1]; omega), by rw [vv1]; exact ⟨by positivity, by omega⟩⟩
  have lv1 : (Expr.load (v 1 +' idx1E)).val σ3 = σ.mem (GT N + gidx N (accS D true)) := by
    simp only [Expr.val] at vv1 ⊢; rw [vv1, Int.toNat_natCast, lm]
  have hcost1 : (Expr.load (v 1 +' idx1E)).cost = 28 := by simp [idx1E, Expr.cost]
  have hcost0 : (Expr.load (v 1 +' idx0E)).cost = 24 := by simp [idx0E, Expr.cost]
  have rest : ∀ σ4 : State, σ4.loc 0 = N → σ4.loc 1 = GT N → σ4.loc 5 = RB N →
      σ4.loc 32 = a → σ4.loc 33 = b → σ4.mem = σ.mem →
      (σ4.loc 30 = 0 ∨ σ4.loc 30 = 1) → (σ4.loc 30 = 1 ↔ Reach D (accS D true)) →
      Ends lim P d (.seq (.ite (.eq (.load (v 1 +' idx0E)) (k 1)) (.set 30 (k 1)) .skip)
        (.set 0 (v 30))) σ4 (24 + 5 + 2) (fun σ' => (σ'.loc 0 = 0 ∨ σ'.loc 0 = 1) ∧
          (σ'.loc 0 = 1 ↔ ∃ s, Accepting D s ∧ Relation.ReflTransGen (BatchArc D) (init D) s) ∧
          σ'.mem = σ.mem) := by
    intro σ4 k0 k1 k5 k32 k33 km k30 k30'
    obtain ⟨am0, vv0⟩ := idx0_facts hN σ4 k0 k1 k5 k32 k33
    rw [← hg0] at vv0
    have hA0 : GT N + gidx N (accS D false) < SPACE N := by omega
    have hA0Z : ((GT N + gidx N (accS D false) : ℕ) : ℤ) < SPACE N := by exact_mod_cast hA0
    have ls0 : (Expr.load (v 1 +' idx0E)).Safe lim σ4 :=
      ⟨am_safe _ _ _ am0 (by rw [vv0]; omega), by rw [vv0]; exact ⟨by positivity, by omega⟩⟩
    have lv0 : (Expr.load (v 1 +' idx0E)).val σ4 = σ.mem (GT N + gidx N (accS D false)) := by
      simp only [Expr.val] at vv0 ⊢; rw [vv0, Int.toNat_natCast, km]
    rw [← hcost0]
    refine flagIte _ ls0 (by omega) lv0 ?_ ?_
    · intro h1
      refine Ends.setL (by simp [Expr.Safe]) (by simp [Expr.cost]) ?_
      refine ⟨Or.inr (by simp [Expr.val]), ⟨fun _ => ?_, fun _ => by simp [Expr.val]⟩,
        by simp [km]⟩
      rw [hreach]; exact Or.inr (hc0.2.1 h1)
    · intro h1
      refine Ends.setL (by simp [Expr.Safe]) (by simp [Expr.cost]) ?_
      simp only [State.setv_loc, Function.update_self, Expr.val, State.setv_mem]
      refine ⟨k30, ⟨fun h => ?_, fun h => ?_⟩, km⟩
      · rw [hreach]; exact Or.inl (k30'.1 h)
      · rw [hreach] at h
        rcases h with h | h
        · exact k30'.2 h
        · exact absurd (hc0.2.2 h) h1
  refine Ends.mono (flagIte (T := 24 + 5 + 2) _ ls1 (by omega) lv1 ?_ ?_) (by
      rw [hcost1]; simp [Expr.cost]; omega) (fun _ h => h)
  · intro h1
    exact rest _ (by simp [Function.update_apply, l0]) (by simp [Function.update_apply, l1])
      (by simp [Function.update_apply, l5]) (by simp [Function.update_apply, l32])
      (by simp [Function.update_apply, l33]) (by simp [lm]) (Or.inr (by simp))
      ⟨fun _ => hc1.2.1 h1, fun _ => by simp⟩
  · intro h1
    exact rest _ l0 l1 l5 l32 l33 lm (Or.inl l30)
      ⟨fun h => by rw [l30] at h; exact absurd h (by norm_num), fun h => absurd (hc1.2.2 h) h1⟩
end
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
def TG (N : ℕ) : ℕ := 100 + (TClear N + (30 + (TLL N + TAcc N)))
theorem pw_le (N a b : ℕ) (h : a ≤ b) : (N + 1) ^ a ≤ (N + 1) ^ b :=
  Nat.pow_le_pow_right (by omega) h
theorem pw_pos (N a : ℕ) : 1 ≤ (N + 1) ^ a := Nat.one_le_pow _ _ (by omega)
theorem c_Bd (N : ℕ) : Bd N ≤ 3 * (N + 1) ^ 2 := by unfold Bd; nlinarith
theorem c_TRB (N : ℕ) : TRB N ≤ 2 ^ 53 * (N + 1) ^ 17 := by
  have a := c_Bd N
  have b := pw_le N 2 17 (by norm_num)
  have c := pw_pos N 17
  unfold TRB TDecS TTail TGo TPUSH
  omega
theorem c_RB (N : ℕ) : RB N ≤ (N + 1) ^ 9 := by
  have e : EC N ≤ (N + 1) ^ 2 := by unfold EC; nlinarith
  have h : HC N ≤ (N + 1) ^ 2 := by unfold HC; nlinarith
  unfold RB S3 S2 S1
  calc (N + 1) * (EC N * (EC N * (EC N * HC N)))
      ≤ (N + 1) * ((N + 1) ^ 2 * ((N + 1) ^ 2 * ((N + 1) ^ 2 * (N + 1) ^ 2))) :=
        Nat.mul_le_mul le_rfl (Nat.mul_le_mul e (Nat.mul_le_mul e (Nat.mul_le_mul e h)))
    _ = (N + 1) ^ 9 := by ring
theorem c_TBlock (N : ℕ) : TBlock N ≤ 2 ^ 54 * (N + 1) ^ 26 := by
  have m := Nat.mul_le_mul (c_RB N) (Nat.add_le_add_right (c_TRB N) 8)
  have e : (N + 1) ^ 9 * (2 ^ 53 * (N + 1) ^ 17 + 8) = 2 ^ 53 * (N + 1) ^ 26 + 8 * (N + 1) ^ 9 := by
    ring
  have b := pw_le N 9 26 (by norm_num)
  have c := pw_pos N 26
  unfold TBlock
  omega
theorem c_TDL (N : ℕ) : TDL N ≤ 2 ^ 56 * (N + 1) ^ 27 := by
  have m := Nat.mul_le_mul (show N + 2 ≤ 2 * (N + 1) by omega)
    (Nat.add_le_add_right (c_TBlock N) 30)
  have e : 2 * (N + 1) * (2 ^ 54 * (N + 1) ^ 26 + 30) = 2 ^ 55 * (N + 1) ^ 27 + 60 * (N + 1) := by
    ring
  have b := pw_le N 1 27 (by norm_num)
  have c := pw_pos N 27
  simp only [pow_one] at b
  unfold TDL TD
  have : (N + 2) * (TBlock N + 20 + 10) = (N + 2) * (TBlock N + 30) := by ring
  omega
theorem c_TLL (N : ℕ) : TLL N ≤ 3 * 2 ^ 57 * (N + 1) ^ 28 + 102 * (N + 1) + 10 := by
  have hO : TOL N + 12 ≤ 2 ^ 57 * (N + 1) ^ 27 + 34 := by
    have := c_TDL N; unfold TOL; omega
  have m := Nat.mul_le_mul (show 2 * N + 3 ≤ 3 * (N + 1) by omega) hO
  have e : 3 * (N + 1) * (2 ^ 57 * (N + 1) ^ 27 + 34) =
      3 * 2 ^ 57 * (N + 1) ^ 28 + 102 * (N + 1) := by ring
  unfold TLL
  omega
theorem c_GSZ (N : ℕ) : GSZ N ≤ 8 * (N + 1) ^ 11 := by
  rw [GSZ_eq]
  have r := c_RB N
  calc 2 * (N + 2) * (N + 2) * RB N ≤ 2 * (2 * (N + 1)) * (2 * (N + 1)) * (N + 1) ^ 9 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) r
    _ = 8 * (N + 1) ^ 11 := by ring
theorem c_TG (N : ℕ) : TG N ≤ TGLOB N := by
  have a := c_TLL N
  have b := c_GSZ N
  have p1 := pw_le N 1 28 (by norm_num)
  have p11 := pw_le N 11 28 (by norm_num)
  have c := pw_pos N 28
  simp only [pow_one] at p1
  unfold TG TClear TAcc TMax TGLOB
  omega
end WSR.GL
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.GL
open Light TwoMasterRoommates.Capped WSR
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem globB_ok {N : ℕ} (hP : P[iDivp]? = some divpB) (hPu : SpecPush P)
    (hok : OkL lim N d 5) {D : Instance ℤ N} {mem : ℕ → ℤ} (hDA : DenseArr mem N D)
    (hD : DenseWF N D) (hN : 0 < N) :
    Ends lim P d globB ⟨frame [(N : ℤ)], mem⟩ (TG N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧
      (σ.loc 0 = 1 ↔ ∃ s, Accepting D s ∧ Relation.ReflTransGen (BatchArc D) (init D) s) ∧
      Frame mem σ.mem [RG N, RC N, RKA N] := by
  unfold globB TG
  refine Ends.seqB (T₁ := 100) (by omega) ?_
  refine Ends.mono (setup_ok hok.word hN _ (by simp [frame])) le_rfl ?_
  rintro σ1 ⟨hB1, m1⟩
  simp only at m1
  refine Ends.seqB (T₁ := TClear N) (by omega) ?_
  refine Ends.mono (clear_ok hok σ1 hB1) le_rfl ?_
  rintro σ2 ⟨e2, c1, c2⟩
  rw [m1] at c1
  have hB2 : BaseL N σ2.loc := hB1.of9 (fun x hx => e2 x (by omega))
  refine Ends.seqB (T₁ := 30) (by omega) ?_
  refine Ends.mono (init_ok hok hN D σ2 hB2 c1 c2) le_rfl ?_
  rintro σ3 ⟨e3, hM3⟩
  have hB3 : BaseL N σ3.loc := by rw [e3]; exact hB2
  refine Ends.seqB (T₁ := TLL N) (by omega) ?_
  refine Ends.mono (level_ok hP hPu hok hN hD hDA σ3 hB3 hM3) le_rfl ?_
  rintro σ4 ⟨e4, hM4⟩
  have hB4 : BaseL N σ4.loc := hB3.of9 e4
  refine Ends.mono (accept_ok hok hN hD σ4 hB4 (dense_frame hDA hM4.2) hM4.1) (by omega) ?_
  rintro σ5 ⟨r1, r2, r3⟩
  exact ⟨r1, r2, by rw [r3]; exact hM4.2⟩
end
theorem specGlob_ok (P : Program) (hb : ∀ p ∈ progGlob, P[p.1]? = some p.2)
    (hPu : SpecPush P) : SpecGlob P := by
  have hG : P[iGlob]? = some globB := hb (iGlob, globB) (by simp [progGlob])
  have hP : P[iDivp]? = some divpB := hb (iDivp, divpB) (by simp [progGlob])
  refine ⟨globB, hG, ?_⟩
  intro lim d N D mem hok hDA hD hN
  exact Ends.mono (globB_ok hP hPu hok hDA hD hN) (c_TG N) (fun _ h => h)
end WSR.GL


