-- Prove2me | Definitions.hex_b8.hex_31.Def_WSR_PPRE2
-- name    : WSR_PPRE2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:11:08.48861+00:00
-- url     : https://prove2.me/theorems/b8314ded-65eb-5cf1-a7b4-db2b87f61fbf
-- title:
--   Two-master roommates program verification unit WSR_PPRE2
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_bd.hex_96.Def_WSR_PPRE1
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
section
variable {lim : Limits} {P : Program} {d : ℕ} {N : ℕ}
theorem Num.w (hn : Num lim N) : (100 : ℤ) * N + 100 ≤ lim.word := by
  have := hn.word
  have hN : (0 : ℤ) ≤ N := by positivity
  have : ((N : ℤ) + 20) ^ 2 ≥ (N : ℤ) + 20 := by nlinarith
  linarith
theorem eN_ok (k c : ℕ) (hk : k ≤ 30) (hc : c ≤ 20) (hn : Num lim N) {σ : State} (h0 : σ.loc 0 = N) :
    (eN k c).Safe lim σ ∧ (eN k c).val σ = k * N + c := by
  have hw := hn.w
  have hN : (0 : ℤ) ≤ N := by positivity
  have hk' : (k : ℤ) ≤ 30 := by exact_mod_cast hk
  have hc' : (c : ℤ) ≤ 20 := by exact_mod_cast hc
  have hkN : 0 ≤ (k : ℤ) * N := by positivity
  have hkN' : (k : ℤ) * N ≤ 30 * N := by nlinarith
  have hc0 : (0 : ℤ) ≤ c := by positivity
  refine ⟨?_, by simp [eN, Expr.val, Op.eval, h0]⟩
  simp only [eN, Expr.Safe, Expr.val, Op.eval, h0]
  refine ⟨⟨by linarith, trivial, ?_⟩, by linarith, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
theorem addv_ok (e : Expr) (y : ℕ) {σ : State} (A : ℤ) (he : e.Safe lim σ ∧ e.val σ = A)
    (hb : |A + σ.loc y| ≤ lim.word) :
    (Expr.op .add e (vx y)).Safe lim σ ∧ (Expr.op .add e (vx y)).val σ = A + σ.loc y := by
  refine ⟨?_, by simp [vx, Expr.val, Op.eval, he.2]⟩
  exact ⟨he.1, trivial, by simpa [vx, Expr.val, Op.eval, he.2] using hb⟩
theorem adr_ok (k : ℕ) (hk : k ≤ 4) (y x : ℕ) (hn : Num lim N) {σ : State} (h0 : σ.loc 0 = N)
    (hy : σ.loc y = x) (hx : x ≤ N) :
    (adr k (vx y)).Safe lim σ ∧ (adr k (vx y)).val σ = ((20 * N + 10 + k * N + x : ℕ) : ℤ) ∧
      lim.Addr ((adr k (vx y)).val σ) := by
  have hw := hn.w
  have hsp := hn.space
  have hN : (0 : ℤ) ≤ N := by positivity
  have hkN : (k : ℤ) * N ≤ 4 * N := by
    have : (k : ℤ) ≤ 4 := by exact_mod_cast hk
    nlinarith
  have hkN0 : 0 ≤ (k : ℤ) * N := by positivity
  have hx' : (x : ℤ) ≤ N := by exact_mod_cast hx
  have hx0 : (0 : ℤ) ≤ x := by positivity
  obtain ⟨s2, v2⟩ := addv_ok (lim := lim) (eN (20 + k) 10) y _ (eN_ok (20 + k) 10 (by omega) (by norm_num) hn h0)
    (by rw [hy, abs_le]; push_cast; constructor <;> nlinarith)
  have hval : (adr k (vx y)).val σ = ((20 * N + 10 + k * N + x : ℕ) : ℤ) := by
    rw [adr, v2, hy]; push_cast; ring
  refine ⟨s2, hval, ?_, ?_⟩
  · rw [hval]; positivity
  · rw [hval]
    have : 20 * N + 10 + k * N + x < lim.space := by
      have : k * N ≤ 4 * N := Nat.mul_le_mul_right _ hk
      omega
    exact_mod_cast this
theorem ldD_ok (k : ℕ) (hk : k ≤ 15) (y x : ℕ) (hn : Num lim N) {σ : State} (h0 : σ.loc 0 = N)
    (hy : σ.loc y = x) (hx : x < N) :
    (ldD k (vx y)).Safe lim σ ∧ (ldD k (vx y)).val σ = σ.mem (k * N + 8 + x) := by
  have hw := hn.w
  have hsp := hn.space
  have hN : (0 : ℤ) ≤ N := by positivity
  have hkN : (k : ℤ) * N ≤ 15 * N := by
    have : (k : ℤ) ≤ 15 := by exact_mod_cast hk
    nlinarith
  have hkN0 : 0 ≤ (k : ℤ) * N := by positivity
  have hx' : (x : ℤ) < N := by exact_mod_cast hx
  have hx0 : (0 : ℤ) ≤ x := by positivity
  obtain ⟨s2, v2⟩ := addv_ok (lim := lim) (eN k 8) y _ (eN_ok k 8 (by omega) (by norm_num) hn h0)
    (by rw [hy, abs_le]; push_cast; constructor <;> nlinarith)
  have hval : (Expr.op .add (eN k 8) (vx y)).val σ = ((k * N + 8 + x : ℕ) : ℤ) := by
    rw [v2, hy]; push_cast; ring
  refine ⟨⟨s2, ?_, ?_⟩, ?_⟩
  · rw [hval]; positivity
  · rw [hval]
    have : k * N ≤ 15 * N := Nat.mul_le_mul_right _ hk
    have : k * N + 8 + x < lim.space := by omega
    exact_mod_cast this
  · show σ.mem ((Expr.op .add (eN k 8) (vx y)).val σ).toNat = _
    rw [hval, Int.toNat_natCast]
theorem sel_ok (b : Bool) (u w : Expr) (U W : ℤ) (hn : Num lim N) {σ : State}
    (h1 : σ.loc 1 = if b then 1 else 0) (hu : u.Safe lim σ ∧ u.val σ = U)
    (hw' : w.Safe lim σ ∧ w.val σ = W) (hU : |U| ≤ N + 1) (hW : |W| ≤ N + 1) :
    (sel u w).Safe lim σ ∧ (sel u w).val σ = if b then U else W := by
  have hw := hn.w
  have hN : (0 : ℤ) ≤ N := by positivity
  rw [abs_le] at hU hW
  have hval : (sel u w).val σ = if b then U else W := by
    cases b <;> simp [sel, Expr.val, Op.eval, h1, hu.2, hw'.2]
  refine ⟨?_, hval⟩
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h1 <;>
    simp only [sel, Expr.Safe, Expr.val, Op.eval, h1, hu.2, hw'.2] <;>
    refine ⟨⟨trivial, hu.1, ?_⟩, ⟨⟨by push_cast; linarith, trivial, ?_⟩, hw'.1, ?_⟩, ?_⟩ <;>
    rw [abs_le] <;> push_cast <;> constructor <;> nlinarith
theorem sub1_ok (u : Expr) (U : ℤ) (hn : Num lim N) {σ : State} (hu : u.Safe lim σ ∧ u.val σ = U)
    (hU : |U| ≤ N + 1) :
    (Expr.op .sub (.const 1) u).Safe lim σ ∧ (Expr.op .sub (.const 1) u).val σ = 1 - U := by
  have hw := hn.w
  have hN : (0 : ℤ) ≤ N := by positivity
  rw [abs_le] at hU
  refine ⟨?_, by simp [Expr.val, Op.eval, hu.2]⟩
  simp only [Expr.Safe, Expr.val, Op.eval, hu.2]
  refine ⟨by push_cast; linarith, hu.1, ?_⟩
  rw [abs_le]; push_cast; constructor <;> linarith
theorem lisA (D : Instance ℤ N) (s : BatchState N) (x : Fin N) :
    (if s.orientA then (if D.isA x then (1 : ℤ) else 0) else 1 - (if D.isA x then (1 : ℤ) else 0)) =
      if (localInstance D s).isA x then 1 else 0 := by
  unfold localInstance Instance.swap
  cases h : D.isA x <;> cases s.orientA <;> simp [h]
theorem la (D : Instance ℤ N) (s : BatchState N) (x : Fin N) :
    (if s.orientA then D.a x else D.b x) = (localInstance D s).a x := by
  unfold localInstance Instance.swap; cases s.orientA <;> simp
theorem lb (D : Instance ℤ N) (s : BatchState N) (x : Fin N) :
    (if s.orientA then D.b x else D.a x) = (localInstance D s).b x := by
  unfold localInstance Instance.swap; cases s.orientA <;> simp
theorem grng (D : Instance ℤ N) (s : BatchState N) (hWF : DenseWF N D) : GRng (localInstance D s) := by
  intro x
  have ha := hWF.2.1 x
  have hb := hWF.2.2.1 x
  unfold localInstance Instance.swap
  cases s.orientA <;> simp <;> omega
theorem scLay_isA' (G : Instance ℤ N) (L : List (Option (ActualEdge N))) (j : ℕ) (hj : j < N) :
    scLay G L j = if G.isA ⟨j, hj⟩ then 1 else 0 := scLay_isA G L ⟨j, hj⟩
theorem scLay_a' (G : Instance ℤ N) (L : List (Option (ActualEdge N))) (j : ℕ) (hj : j < N) :
    scLay G L (N + j) = G.a ⟨j, hj⟩ := scLay_a G L ⟨j, hj⟩
theorem scLay_b' (G : Instance ℤ N) (L : List (Option (ActualEdge N))) (j : ℕ) (hj : j < N) :
    scLay G L (2 * N + j) = G.b ⟨j, hj⟩ := scLay_b G L ⟨j, hj⟩
theorem scLay_mt' (G : Instance ℤ N) (L : List (Option (ActualEdge N))) (j : ℕ) (hj : j < N) :
    scLay G L (3 * N + j) = fM L j := scLay_mt G L ⟨j, hj⟩
theorem fM_nil (j : ℕ) (hj : j < N) : fM ([] : List (Option (ActualEdge N))) j = N := by
  simp [fM, hj, inVB_nil]
theorem setup_body (hn : Num lim N) (D : Instance ℤ N) (s : BatchState N) (mem0 : ℕ → ℤ)
    (hD : DenseArr mem0 N D) (hWF : DenseWF N D)
    (σ : State) (h0 : σ.loc 0 = N) (h1 : σ.loc 1 = if s.orientA then 1 else 0) (j : ℕ) (hj : j < N)
    (hx : σ.loc 24 = j) (hlow : ∀ a < 20 * N + 10, σ.mem a = mem0 a) :
    Ends lim P d setupBody σ 200 (fun σ' => σ'.loc = σ.loc ∧
      σ'.mem = Function.update (Function.update (Function.update (Function.update σ.mem
        (20 * N + 10 + 0 * N + j) (scLay (localInstance D s) [] j))
        (20 * N + 10 + 1 * N + j) (scLay (localInstance D s) [] (N + j)))
        (20 * N + 10 + 2 * N + j) (scLay (localInstance D s) [] (2 * N + j)))
        (20 * N + 10 + 3 * N + j) (scLay (localInstance D s) [] (3 * N + j))) := by
  have hN : (0 : ℤ) ≤ N := by positivity
  have hjN : (j : ℤ) < N := by exact_mod_cast hj
  let x : Fin N := ⟨j, hj⟩
  obtain ⟨hDi, hDa, hDb, -⟩ := hD x
  have ha := hWF.2.1 x
  have hb := hWF.2.2.1 x
  have mI : σ.mem (12 * N + 8 + j) = if D.isA x then 1 else 0 := by
    rw [hlow _ (by omega)]; rw [← hDi]; congr 1; simp [DIS, BASE, x]; ring
  have mA : σ.mem (13 * N + 8 + j) = D.a x := by
    rw [hlow _ (by omega)]; rw [← hDa]; congr 1; simp [DA, BASE, x]; ring
  have mB : σ.mem (14 * N + 8 + j) = D.b x := by
    rw [hlow _ (by omega)]; rw [← hDb]; congr 1; simp [DB, BASE, x]; ring
  have lI := ldD_ok 12 (by norm_num) 24 j hn h0 hx hj
  have lA := ldD_ok 13 (by norm_num) 24 j hn h0 hx hj
  have lB := ldD_ok 14 (by norm_num) 24 j hn h0 hx hj
  rw [mI] at lI; rw [mA] at lA; rw [mB] at lB
  have bI : |(if D.isA x then (1 : ℤ) else 0)| ≤ N + 1 := by
    rw [abs_le]; constructor <;> split_ifs <;> linarith
  have bA : |D.a x| ≤ N + 1 := by rw [abs_le]; constructor <;> linarith
  have bB : |D.b x| ≤ N + 1 := by rw [abs_le]; constructor <;> linarith
  have s1 := sub1_ok _ _ hn lI bI
  have b1I : |1 - (if D.isA x then (1 : ℤ) else 0)| ≤ N + 1 := by
    rw [abs_le]; constructor <;> split_ifs <;> linarith
  have e0 := sel_ok s.orientA _ _ _ _ hn h1 lI s1 bI b1I
  have e1 := sel_ok s.orientA _ _ _ _ hn h1 lA lB bA bB
  have e2 := sel_ok s.orientA _ _ _ _ hn h1 lB lA bB bA
  rw [lisA D s x] at e0; rw [la D s x] at e1; rw [lb D s x] at e2
  obtain ⟨a0s, a0v, a0A⟩ := adr_ok 0 (by norm_num) 24 j hn h0 hx hj.le
  unfold setupBody
  refine Ends.storeB a0s e0.1 a0A (by decide) ?_
  rw [a0v, e0.2, Int.toNat_natCast]
  have m1A : (σ.setm (20 * N + 10 + 0 * N + j) (if (localInstance D s).isA x then 1 else 0)).mem
      (13 * N + 8 + j) = D.a x := by
    rw [State.setm_mem, Function.update_of_ne (by omega), mA]
  have m1B : (σ.setm (20 * N + 10 + 0 * N + j) (if (localInstance D s).isA x then 1 else 0)).mem
      (14 * N + 8 + j) = D.b x := by
    rw [State.setm_mem, Function.update_of_ne (by omega), mB]
  obtain ⟨a1s, a1v, a1A⟩ := adr_ok (σ := σ.setm (20 * N + 10 + 0 * N + j)
    (if (localInstance D s).isA x then 1 else 0)) 1 (by norm_num) 24 j hn h0 hx hj.le
  have lA1 := ldD_ok (σ := σ.setm (20 * N + 10 + 0 * N + j)
      (if (localInstance D s).isA x then 1 else 0)) 13 (by norm_num) 24 j hn h0 hx hj
  have lB1 := ldD_ok (σ := σ.setm (20 * N + 10 + 0 * N + j)
      (if (localInstance D s).isA x then 1 else 0)) 14 (by norm_num) 24 j hn h0 hx hj
  rw [m1A] at lA1; rw [m1B] at lB1
  have e1' := sel_ok (σ := σ.setm (20 * N + 10 + 0 * N + j)
      (if (localInstance D s).isA x then 1 else 0)) s.orientA _ _ _ _ hn h1 lA1 lB1 bA bB
  rw [la D s x] at e1'
  refine Ends.storeB a1s e1'.1 a1A (by decide) ?_
  rw [a1v, e1'.2, Int.toNat_natCast]
  have m2A : ((σ.setm (20 * N + 10 + 0 * N + j) (if (localInstance D s).isA x then 1 else 0)).setm
      (20 * N + 10 + 1 * N + j) ((localInstance D s).a x)).mem (13 * N + 8 + j) = D.a x := by
    rw [State.setm_mem, Function.update_of_ne (by omega), m1A]
  have m2B : ((σ.setm (20 * N + 10 + 0 * N + j) (if (localInstance D s).isA x then 1 else 0)).setm
      (20 * N + 10 + 1 * N + j) ((localInstance D s).a x)).mem (14 * N + 8 + j) = D.b x := by
    rw [State.setm_mem, Function.update_of_ne (by omega), m1B]
  obtain ⟨a2s, a2v, a2A⟩ := adr_ok (σ := (σ.setm (20 * N + 10 + 0 * N + j)
    (if (localInstance D s).isA x then 1 else 0)).setm
      (20 * N + 10 + 1 * N + j) ((localInstance D s).a x)) 2 (by norm_num) 24 j hn h0 hx hj.le
  have lA2 := ldD_ok (σ := (σ.setm (20 * N + 10 + 0 * N + j)
    (if (localInstance D s).isA x then 1 else 0)).setm
      (20 * N + 10 + 1 * N + j) ((localInstance D s).a x)) 13 (by norm_num) 24 j hn h0 hx hj
  have lB2 := ldD_ok (σ := (σ.setm (20 * N + 10 + 0 * N + j)
    (if (localInstance D s).isA x then 1 else 0)).setm
      (20 * N + 10 + 1 * N + j) ((localInstance D s).a x)) 14 (by norm_num) 24 j hn h0 hx hj
  rw [m2A] at lA2; rw [m2B] at lB2
  have e2' := sel_ok (σ := (σ.setm (20 * N + 10 + 0 * N + j)
    (if (localInstance D s).isA x then 1 else 0)).setm
      (20 * N + 10 + 1 * N + j) ((localInstance D s).a x)) s.orientA _ _ _ _ hn h1 lB2 lA2 bB bA
  rw [lb D s x] at e2'
  refine Ends.storeB a2s e2'.1 a2A (by decide) ?_
  rw [a2v, e2'.2, Int.toNat_natCast]
  obtain ⟨a3s, a3v, a3A⟩ := adr_ok (σ := ((σ.setm (20 * N + 10 + 0 * N + j)
    (if (localInstance D s).isA x then 1 else 0)).setm
      (20 * N + 10 + 1 * N + j) ((localInstance D s).a x)).setm (20 * N + 10 + 2 * N + j)
      ((localInstance D s).b x)) 3 (by norm_num) 24 j hn h0 hx hj.le
  refine Ends.storeL a3s trivial a3A (by decide) ?_
  rw [a3v, Int.toNat_natCast]
  refine ⟨rfl, ?_⟩
  simp only [State.setm_mem, State.setm_loc, vx, Expr.val, h0]
  rw [scLay_isA' _ _ j hj, scLay_a' _ _ j hj, scLay_b' _ _ j hj, scLay_mt' _ _ j hj, fM_nil j hj]
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
section
variable {lim : Limits} {P : Program} {d : ℕ} {N : ℕ}
theorem scLay_4N (G : Instance ℤ N) (L : List (Option (ActualEdge N))) : scLay G L (4 * N) = 0 := by
  unfold scLay
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
def IA (G : Instance ℤ N) (mem0 : ℕ → ℤ) (σ1 : State) (j : ℕ) (σ : State) : Prop :=
  σ.loc 24 = j ∧ (∀ k, k ≠ 24 → σ.loc k = σ1.loc k) ∧
  (∀ a, (a < 20 * N + 10 ∨ 24 * N + 10 ≤ a) → σ.mem a = mem0 a) ∧
  (∀ t < j, σ.mem (20 * N + 10 + 0 * N + t) = scLay G [] t ∧
    σ.mem (20 * N + 10 + 1 * N + t) = scLay G [] (N + t) ∧
    σ.mem (20 * N + 10 + 2 * N + t) = scLay G [] (2 * N + t) ∧
    σ.mem (20 * N + 10 + 3 * N + t) = scLay G [] (3 * N + t))
theorem stageA (hn : Num lim N) (D : Instance ℤ N) (s : BatchState N) (mem0 : ℕ → ℤ)
    (hD : DenseArr mem0 N D) (hWF : DenseWF N D) (σ0 : State) (hm0 : σ0.mem = mem0)
    (h0 : σ0.loc 0 = N) (h1 : σ0.loc 1 = if s.orientA then 1 else 0) :
    Ends lim P d setupS σ0 (300 * (N + 1)) (fun σ =>
      (∀ k, k ≠ 23 → k ≠ 24 → σ.loc k = σ0.loc k) ∧ σ.loc 23 = 1 ∧
      (∀ a, (a < 20 * N + 10 ∨ 24 * N + 10 < a) → σ.mem a = mem0 a) ∧
      (∀ t ≤ 4 * N, σ.mem (20 * N + 10 + t) = scLay (localInstance D s) [] t)) := by
  have hw := hn.w
  have hN : (0 : ℤ) ≤ N := by positivity
  have hsp := hn.space
  unfold setupS
  refine Ends.setB (by show ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; linarith) (by simp [Expr.cost]; omega) ?_
  set σ1 := σ0.setv 23 (Expr.val σ0 (.const 1)) with hσ1
  have h1' : σ1.loc 1 = if s.orientA then 1 else 0 := by simp [σ1, h1]
  refine Ends.forB 0 N 200 (IA (localInstance D s) mem0 σ1) (by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; linarith) (by simp) (Nat.zero_le _)
    (by linarith) ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, fun k hk => by simp [hk], fun a _ => by simp [σ1, hm0], fun t ht => ?_⟩
    exact absurd ht (Nat.not_lt_zero _)
  · intro j σ _ _ hI
    refine ⟨hI.1, trivial, ?_⟩
    simp only [Expr.val]; rw [hI.2.1 0 (by norm_num)]; simp [σ1, h0]
  · intro j σ _ hj hI
    obtain ⟨hx, hl, hout, hin⟩ := hI
    have h0' : σ.loc 0 = N := by rw [hl 0 (by norm_num)]; simp [σ1, h0]
    have h1'' : σ.loc 1 = if s.orientA then 1 else 0 := by rw [hl 1 (by norm_num)]; exact h1'
    refine Ends.mono (setup_body hn D s mem0 hD hWF σ h0' h1'' j hj hx
      (fun a ha => hout a (Or.inl ha))) le_rfl ?_
    rintro σ' ⟨hl', hm'⟩
    refine ⟨by rw [hl']; exact hx, ?_, fun k hk => ?_, fun a ha => ?_, fun t ht => ?_⟩
    · simp
    · simp [hk, hl', hl k hk]
    · simp only [State.setv_mem, hm']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hout a ha
    · simp only [State.setv_mem, hm']
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · obtain ⟨e0, e1, e2, e3⟩ := hin t ht
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e0
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e2
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e3
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_self]
        · rw [Function.update_self]
  · simp only [forOv, Expr.cost, Nat.sub_zero]; ring_nf; omega
  · intro σ hI
    obtain ⟨hx, hl, hout, hin⟩ := hI
    have h0' : σ.loc 0 = N := by rw [hl 0 (by norm_num)]; simp [σ1, h0]
    obtain ⟨es, ev⟩ := eN_ok (lim := lim) (σ := σ) 24 10 (by norm_num) (by norm_num) hn h0'
    have hval : (adr 4 (.const 0)).val σ = ((24 * N + 10 : ℕ) : ℤ) := by
      simp only [adr, Expr.val, Op.eval]
      rw [show (eN (20 + 4) 10).val σ = _ from ev]; push_cast; ring
    refine Ends.storeL ⟨es, by simp; linarith, ?_⟩ (by simp; linarith) ⟨?_, ?_⟩ ?_ ?_
    · rw [show (eN (20 + 4) 10).val σ = _ from ev]; simp only [Expr.val, Op.eval]
      push_cast; rw [abs_le]; constructor <;> linarith
    · rw [hval]; positivity
    · rw [hval]; exact_mod_cast (show 24 * N + 10 < lim.space by omega)
    · simp [forOv]
      have : (N - 0) * (1 + 7 + 200) = 208 * N := by omega
      simp [adr, eN, Expr.cost] at *; omega
    · rw [hval, Int.toNat_natCast]
      refine ⟨fun k hk1 hk2 => ?_, ?_, fun a ha => ?_, fun t ht => ?_⟩
      · simp [hl k hk2, σ1, hk1]
      · simp [hl 23 (by norm_num), σ1]
      · simp only [State.setm_mem, Expr.val]
        rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
      · simp only [State.setm_mem, Expr.val]
        rcases Nat.lt_or_ge t (4 * N) with ht4 | ht4
        · rw [Function.update_of_ne (by omega)]
          rcases Nat.lt_or_ge t N with h1t | h1t
          · have := (hin t h1t).1
            rw [show 20 * N + 10 + 0 * N + t = 20 * N + 10 + t by ring] at this; exact this
          rcases Nat.lt_or_ge t (2 * N) with h2t | h2t
          · have := (hin (t - N) (by omega)).2.1
            rw [show 20 * N + 10 + 1 * N + (t - N) = 20 * N + 10 + t by omega,
              show N + (t - N) = t by omega] at this; exact this
          rcases Nat.lt_or_ge t (3 * N) with h3t | h3t
          · have := (hin (t - 2 * N) (by omega)).2.2.1
            rw [show 20 * N + 10 + 2 * N + (t - 2 * N) = 20 * N + 10 + t by omega,
              show 2 * N + (t - 2 * N) = t by omega] at this; exact this
          · have := (hin (t - 3 * N) (by omega)).2.2.2
            rw [show 20 * N + 10 + 3 * N + (t - 3 * N) = 20 * N + 10 + t by omega,
              show 3 * N + (t - 3 * N) = t by omega] at this; exact this
        · have ht' : t = 4 * N := by omega
          subst ht'
          rw [show 20 * N + 10 + 4 * N = 24 * N + 10 by ring, Function.update_self, scLay_4N]
          simp
theorem mone_ok {σ : State} (hw : (1 : ℤ) ≤ lim.word) : mone.Safe lim σ ∧ mone.val σ = -1 := by
  refine ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith⟩, by simp [mone, Expr.val, Op.eval]⟩
theorem le_antisymm_of (a b : ℤ) (h : ∀ c, c ≤ a ↔ c ≤ b) : a = b :=
  le_antisymm ((h a).1 le_rfl) ((h b).2 le_rfl)
theorem mx1 (hn : Num lim N) (G : Instance ℤ N) (L : List (Option (ActualEdge N))) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : k ≤ 2) (m : ℕ) (hm24 : m ≠ 24) (hm0 : m ≠ 0)
    (σ : State) (h0 : σ.loc 0 = N) (hmem : ∀ t ≤ 4 * N, σ.mem (20 * N + 10 + t) = scLay G L t)
    (hm1 : σ.loc m = -1) :
    Ends lim P d (mxS 24 m (ld k (vx 24))) σ (N * 28 + 6) (fun σ' => σ'.mem = σ.mem ∧
      (∀ k', k' ≠ 24 → k' ≠ m → σ'.loc k' = σ.loc k') ∧
      σ'.loc m = maxRank (fun x : Fin N => scLay G L (k * N + x))) := by
  have hw := hn.w
  have hN : (0 : ℤ) ≤ N := by positivity
  refine Ends.mono (mxS_ends (lim := lim) (P := P) (d := d) 24 m N (ld k (vx 24)) σ h0 (by linarith)
    (Ne.symm hm24) (by norm_num) hm0 (by simp [evs, ld, vx]; omega) ?_ 8 (by simp [ld, vx, Expr.cost])) (by omega) ?_
  · intro j hj
    have hkN : ((k : ℤ) * N) ≤ 2 * N := by
      have : (k : ℤ) ≤ 2 := by exact_mod_cast hk
      nlinarith
    exact ld_safe k (by omega) _ hn (by simp [Ne.symm (show (0 : ℕ) ≠ 24 by norm_num), h0]) trivial
      (by simp [vx, Expr.val]) (by simp [vx, Expr.val]; push_cast; have : (j : ℤ) < N := by exact_mod_cast hj
                                   nlinarith)
  · rintro σ' ⟨hm, hl, hc⟩
    refine ⟨hm, hl, le_antisymm_of _ _ fun c => ?_⟩
    rw [hc, hm1, le_maxRank_iff]
    refine or_congr_right ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨x, h⟩ => ⟨x, x.isLt, ?_⟩⟩
    · rw [ld_val (N := N) k _ (by simp [h0]) (by simp [vx, Expr.val])] at h
      simp only [vx, Expr.val, State.setv_mem, State.setv_loc, Function.update_self,
        Int.toNat_natCast] at h
      rw [show (20 + k) * N + 10 + j = 20 * N + 10 + (k * N + j) by ring,
        hmem _ (by have : k * N ≤ 2 * N := Nat.mul_le_mul_right _ hk; omega)] at h
      exact h
    · rw [ld_val (N := N) k _ (by simp [h0]) (by simp [vx, Expr.val])]
      simp only [vx, Expr.val, State.setv_mem, State.setv_loc, Function.update_self,
        Int.toNat_natCast]
      rw [show (20 + k) * N + 10 + (x : ℕ) = 20 * N + 10 + (k * N + x) by ring,
        hmem _ (by have : k * N ≤ 2 * N := Nat.mul_le_mul_right _ hk; have := x.isLt; omega)]
      exact h
theorem maxA_eq (G : Instance ℤ N) (L : List (Option (ActualEdge N))) :
    maxRank (fun x : Fin N => scLay G L (1 * N + x)) = maxRank G.a := by
  congr 1; funext x; rw [one_mul, scLay_a]
theorem maxB_eq (G : Instance ℤ N) (L : List (Option (ActualEdge N))) :
    maxRank (fun x : Fin N => scLay G L (2 * N + x)) = maxRank G.b := by
  congr 1; funext x; rw [scLay_b]
theorem stageB (hn : Num lim N) (G : Instance ℤ N) (L : List (Option (ActualEdge N)))
    (σ : State) (h0 : σ.loc 0 = N) (hmem : ∀ t ≤ 4 * N, σ.mem (20 * N + 10 + t) = scLay G L t) :
    Ends lim P d mxStage σ (100 * (N + 1)) (fun σ' => σ'.mem = σ.mem ∧
      (∀ k, k ≠ 24 → k ≠ 27 → k ≠ 28 → σ'.loc k = σ.loc k) ∧
      σ'.loc 27 = maxRank G.a ∧ σ'.loc 28 = maxRank G.b) := by
  have hw := hn.w
  have hN : (0 : ℤ) ≤ N := by positivity
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  unfold mxStage
  obtain ⟨ms, mv⟩ := mone_ok (σ := σ) hw1
  refine Ends.setB ms (by simp [mone, Expr.cost]; omega) ?_
  refine Ends.seqB (T₁ := N * 28 + 6) (by simp [mone, Expr.cost]; omega) ?_
  refine Ends.mono (mx1 hn G L 1 le_rfl (by norm_num) 27 (by norm_num) (by norm_num) _
    (by simp [h0]) hmem (by simp [mv])) le_rfl ?_
  rintro σ1 ⟨hm1, hl1, hv1⟩
  obtain ⟨ms', mv'⟩ := mone_ok (σ := σ1) hw1
  refine Ends.setB ms' (by simp [mone, Expr.cost]; omega) ?_
  refine Ends.mono (mx1 hn G L 2 (by norm_num) le_rfl 28 (by norm_num) (by norm_num) _
    (by simp [hl1 0 (by norm_num) (by norm_num), h0])
    (by intro t ht; simp only [State.setv_mem, hm1]; exact hmem t ht) (by simp [mv']))
    (by simp [mone, Expr.cost]; omega) ?_
  rintro σ2 ⟨hm2, hl2, hv2⟩
  refine ⟨by rw [hm2]; simp [hm1], fun k h24 h27 h28 => ?_, ?_, ?_⟩
  · rw [hl2 k h24 h28]; simp only [State.setv_loc, Function.update_of_ne h28]
    rw [hl1 k h24 h27]; simp only [State.setv_loc, Function.update_of_ne h27]
  · rw [hl2 27 (by norm_num) (by norm_num)]
    simp only [State.setv_loc, Function.update_of_ne (show (27 : ℕ) ≠ 28 by norm_num)]
    rw [hv1, maxA_eq]
  · rw [hv2, maxB_eq]
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
section
variable {lim : Limits} {P : Program} {d : ℕ} {N : ℕ}
theorem inVB_mate (L : List (Option (ActualEdge N))) (x : Fin N) (h : inVB L x = true) :
    inVB L (mateL L x) = true := by
  obtain ⟨e, he, h'⟩ := mateL_spec L x h
  rw [inVB_iff]
  rcases h' with ⟨_, h2⟩ | ⟨_, _, h2⟩
  · exact ⟨e, he, Or.inr h2⟩
  · exact ⟨e, he, Or.inl h2⟩
def InvC (σB : State) (L : List (Option (ActualEdge N))) (σ : State) : Prop :=
  σ.loc 23 = bval (GoodL L) ∧ (∀ k, k ≠ 23 → σ.loc k = σB.loc k) ∧
  (∀ a, (a < 23 * N + 10 ∨ 24 * N + 10 ≤ a) → σ.mem a = σB.mem a) ∧
  (∀ j < N, 0 ≤ σ.mem (23 * N + 10 + j) ∧ σ.mem (23 * N + 10 + j) ≤ N) ∧
  (GoodL L → ∀ j < N, σ.mem (23 * N + 10 + j) = fM L j)
theorem ld3_val {σ : State} (h0 : σ.loc 0 = N) {y x : ℕ} (hy : σ.loc y = x) :
    (ld 3 (vx y)).val σ = σ.mem (23 * N + 10 + x) := by
  rw [ld_val (N := N) 3 _ h0 (by simp [vx, Expr.val, hy])]
  simp only [vx, Expr.val, hy, Int.toNat_natCast]
  try ring_nf
theorem ld3_safe (hn : Num lim N) {σ : State} (h0 : σ.loc 0 = N) {y x : ℕ} (hy : σ.loc y = x)
    (hx : x ≤ N) : (ld 3 (vx y)).Safe lim σ := by
  have hx' : (x : ℤ) ≤ N := by exact_mod_cast hx
  refine ld_safe 3 le_rfl _ hn h0 trivial (by simp [vx, Expr.val, hy]) ?_
  simp only [vx, Expr.val, hy]; push_cast; linarith
theorem bval_01 (p : Prop) : bval p = 0 ∨ bval p = 1 := by
  by_cases h : p
  · right; exact bval_pos h
  · left; exact bval_neg h
theorem ins_step (hn : Num lim N) (σB : State) (L : List (Option (ActualEdge N)))
    (o : Option (ActualEdge N)) (u : ℕ) (hu23 : u ≠ 23) (hu1 : u + 1 ≠ 23) (hu0 : u ≠ 0)
    (hbu : σB.loc u = eU N o) (hbw : σB.loc (u + 1) = eV N o) (h0B : σB.loc 0 = N)
    (σ : State) (hI : InvC σB L σ) :
    Ends lim P d (insS u) σ 100 (InvC σB (L ++ [o])) := by
  obtain ⟨h23, hl, hout, hb, hg⟩ := hI
  have h0 : σ.loc 0 = N := by rw [hl 0 (by norm_num), h0B]
  have vu : σ.loc u = eU N o := by rw [hl u hu23, hbu]
  have vw : σ.loc (u + 1) = eV N o := by rw [hl (u + 1) hu1, hbw]
  have hw := hn.w
  have hN : (0 : ℤ) ≤ N := by positivity
  unfold insS
  refine Ends.iteL ⟨trivial, trivial⟩ (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) (fun hc => ?_) (fun hc => ?_)
  · 
    simp only [Cond.Holds, vx, Expr.val, vu, h0, eU_eq_N] at hc
    subst hc
    refine Ends.skip' ⟨?_, hl, hout, hb, ?_⟩
    · rw [h23, show GoodL (L ++ [none]) = GoodL L from propext (GoodL_none L)]
    · intro hg' j hj; rw [fM_snoc_none]; exact hg ((GoodL_none L).1 hg') j hj
  · simp only [Cond.Holds, vx, Expr.val, vu, h0, eU_eq_N] at hc
    obtain ⟨e, rfl⟩ := Option.ne_none_iff_exists'.1 hc
    rw [eU_some] at vu; rw [eV_some] at vw
    have he1 := e.1.isLt
    have he2 := e.2.isLt
    have hzero : ∀ σ' : State, (∀ k, k ≠ 23 → σ'.loc k = σB.loc k) → σ'.mem = σ.mem →
        ¬ GoodL (L ++ [some e]) → InvC σB (L ++ [some e]) (σ'.setv 23 (Expr.val σ' (.const 0))) := by
      intro σ' hl' hm' hng
      refine ⟨by simp [bval_neg hng], fun k hk => by simp [hk, hl' k hk], fun a ha => by
        simp [hm', hout a ha], fun j hj => by simp [hm', hb j hj], fun h => absurd h hng⟩
    refine Ends.iteL ⟨trivial, trivial⟩ (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) (fun hlt => ?_) (fun hlt => ?_)
    · simp only [Cond.Holds, vx, Expr.val, vu, vw, Nat.cast_lt] at hlt
      have hlt' : e.1 < e.2 := hlt
      have m1s := ld3_safe hn h0 vu he1.le
      have m1v : (ld 3 (.var u)).val σ = σ.mem (23 * N + 10 + e.1) := ld3_val h0 vu
      refine Ends.iteL ⟨m1s, trivial⟩ (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) (fun hm1 => ?_) (fun hm1 => ?_)
      · simp only [Cond.Holds, m1v, vx, Expr.val, h0] at hm1
        have m2s := ld3_safe hn h0 vw he2.le
        have m2v : (ld 3 (.var (u + 1))).val σ = σ.mem (23 * N + 10 + e.2) := ld3_val h0 vw
        refine Ends.iteL ⟨m2s, trivial⟩ (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) (fun hm2 => ?_) (fun hm2 => ?_)
        · simp only [Cond.Holds, m2v, vx, Expr.val, h0] at hm2
          obtain ⟨a1s, a1v, a1A⟩ := adr_ok 3 (by norm_num) u e.1 hn h0 vu he1.le
          refine Ends.storeB a1s trivial a1A (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) ?_
          rw [a1v, Int.toNat_natCast]
          obtain ⟨a2s, a2v, a2A⟩ := adr_ok (σ := σ.setm (20 * N + 10 + 3 * N + e.1) (Expr.val σ (vx (u + 1))))
            3 (by norm_num) (u + 1) e.2 hn h0 vw he2.le
          refine Ends.storeL a2s trivial a2A (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) ?_
          rw [a2v, Int.toNat_natCast]
          simp only [vx, Expr.val, State.setm_loc, vu, vw]
          have hne : (e.1 : ℕ) ≠ e.2 := fun h => absurd (Fin.ext h) (ne_of_lt hlt')
          refine ⟨?_, fun k hk => by simp [hl k hk], fun a ha => ?_, fun j hj => ?_, fun hg' j hj => ?_⟩
          · simp only [State.setm_loc]
            by_cases hgL : GoodL L
            · have hf1 : fM L e.1 = N := by rw [← hg hgL _ he1]; exact hm1
              have hf2 : fM L e.2 = N := by rw [← hg hgL _ he2]; exact hm2
              rw [h23, bval_pos hgL, bval_pos ((GoodL_snoc hgL e).2 ⟨hlt', Or.inl ⟨hf1, hf2⟩⟩)]
            · rw [h23, bval_neg hgL, bval_neg (fun h => hgL (GoodL_prefix _ _ h))]
          · simp only [State.setm_mem]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hout a ha
          · simp only [State.setm_mem, Function.update_apply]
            have := hb j hj
            split_ifs <;> first | (constructor <;> omega) | exact this
          · have hgL : GoodL L := GoodL_prefix _ _ hg'
            have hf1 : fM L e.1 = N := by rw [← hg hgL _ he1]; exact hm1
            have hf2 : fM L e.2 = N := by rw [← hg hgL _ he2]; exact hm2
            have i1 : inVB L e.1 = false := (fM_eq_N L e.1).1 (by rw [fM_fin] at hf1 ⊢; exact hf1)
            have i2 : inVB L e.2 = false := (fM_eq_N L e.2).1 (by rw [fM_fin] at hf2 ⊢; exact hf2)
            rw [fM_snoc_new hlt' i1 i2 j]
            simp only [State.setm_mem, Function.update_apply]
            by_cases j1 : j = (e.1 : ℕ)
            · subst j1
              split_ifs <;> first | rfl | omega
            · by_cases j2 : j = (e.2 : ℕ)
              · subst j2
                split_ifs <;> first | rfl | omega
              · rw [if_neg (by omega), if_neg (by omega), if_neg j1, if_neg j2]; exact hg hgL j hj
        · simp only [Cond.Holds, m2v, vx, Expr.val, h0] at hm2
          refine Ends.setL (by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; linarith) (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) (hzero σ hl rfl ?_)
          intro hg'
          have hgL : GoodL L := GoodL_prefix _ _ hg'
          obtain ⟨-, h | h⟩ := (GoodL_snoc hgL e).1 hg'
          · exact hm2 (by rw [hg hgL _ he2]; exact h.2)
          · have : fM L e.1 = N := by rw [← hg hgL _ he1]; exact hm1
            rw [this] at h; omega
      · simp only [Cond.Holds, m1v, vx, Expr.val, h0] at hm1
        refine Ends.iteL ⟨m1s, trivial⟩ (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) (fun hm2 => ?_) (fun hm2 => ?_)
        · simp only [Cond.Holds, m1v, vx, Expr.val, vw] at hm2
          refine Ends.skip' ⟨?_, hl, hout, hb, ?_⟩
          · by_cases hgL : GoodL L
            · have hf : fM L e.1 = (e.2 : ℕ) := by rw [← hg hgL _ he1]; exact hm2
              rw [h23, bval_pos hgL, bval_pos ((GoodL_snoc hgL e).2 ⟨hlt', Or.inr hf⟩)]
            · rw [h23, bval_neg hgL, bval_neg (fun h => hgL (GoodL_prefix _ _ h))]
          · intro hg' j hj
            have hgL : GoodL L := GoodL_prefix _ _ hg'
            have hf : fM L e.1 = (e.2 : ℕ) := by rw [← hg hgL _ he1]; exact hm2
            have i1 : inVB L e.1 = true := by
              by_contra hc; rw [Bool.not_eq_true] at hc
              rw [fM_fin, if_neg (by simp [hc])] at hf; omega
            have hm : mateL L e.1 = e.2 := by
              rw [fM_fin, if_pos i1] at hf; exact Fin.ext (by exact_mod_cast hf)
            have i2 : inVB L e.2 = true := hm ▸ inVB_mate L e.1 i1
            rw [fM_snoc_old i1 i2]; exact hg hgL j hj
        · simp only [Cond.Holds, m1v, vx, Expr.val, vw] at hm2
          refine Ends.setL (by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; linarith) (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) (hzero σ hl rfl ?_)
          intro hg'
          have hgL : GoodL L := GoodL_prefix _ _ hg'
          obtain ⟨-, h | h⟩ := (GoodL_snoc hgL e).1 hg'
          · exact hm1 (by rw [hg hgL _ he1]; exact h.1)
          · exact hm2 (by rw [hg hgL _ he1]; exact h)
    · simp only [Cond.Holds, vx, Expr.val, vu, vw, Nat.cast_lt] at hlt
      refine Ends.setL (by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; linarith) (by simp [Expr.cost, Cond.cost, vx, ld, adr, eN]) (hzero σ hl rfl ?_)
      intro hg'
      have hgL : GoodL L := GoodL_prefix _ _ hg'
      exact hlt ((GoodL_snoc hgL e).1 hg').1
theorem insAll_ends (hn : Num lim N) (σB : State) (h0B : σB.loc 0 = N) :
    ∀ (us : List ℕ) (os : List (Option (ActualEdge N))) (L : List (Option (ActualEdge N)))
      (σ : State), us.length = os.length →
      (∀ p ∈ us.zip os, p.1 ≠ 23 ∧ p.1 + 1 ≠ 23 ∧ p.1 ≠ 0 ∧ σB.loc p.1 = eU N p.2 ∧
        σB.loc (p.1 + 1) = eV N p.2) →
      InvC σB L σ → Ends lim P d (insAll us) σ (100 * us.length) (InvC σB (L ++ os))
  | [], os, L, σ, hlen, _, hI => by
    have : os = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst this
    exact Ends.skip' (by simpa using hI)
  | u :: us, [], L, σ, hlen, _, _ => by simp at hlen
  | u :: us, o :: os, L, σ, hlen, hp, hI => by
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hp
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, hp'⟩ := hp
    unfold insAll
    refine Ends.seqB (T₁ := 100) (by simp only [List.length_cons]; omega) ?_
    refine Ends.mono (ins_step hn σB L o u a1 a2 a3 a4 a5 h0B σ hI) le_rfl ?_
    intro σ' hI'
    have := insAll_ends hn σB h0B us os (L ++ [o]) σ' (by simpa using hlen) hp' hI'
    simp only [List.append_assoc, List.singleton_append] at this
    refine Ends.mono this ?_ (fun _ h => h)
    simp; ring_nf; omega
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
section
variable {lim : Limits} {P : Program} {d : ℕ} {N : ℕ}
def Ag (σ σ' : State) : Prop :=
  σ'.mem = σ.mem ∧ ∀ k, k ≠ 24 → k ≠ 26 → k ≠ 29 → k ≠ 30 → k ≠ 31 → k ≠ 32 → σ'.loc k = σ.loc k
def okVs (p : BF) : Bool := p.vs.all fun k => k != 26 && k != 29 && k != 30 && k != 31 && k != 32
theorem pTh_vs : okVs F.pTh.bf = true := by decide
theorem pNB_vs : okVs F.pNB.bf = true := by decide
theorem pTh_okv : F.pTh.okv (24 :: S0) [24] = true := by decide
theorem pNB_okv : F.pNB.okv (24 :: S0) [24] = true := by decide
theorem pTh_cost : F.pTh.bf.cost ≤ 2000 := by decide
theorem pNB_cost : F.pNB.bf.cost ≤ 2000 := by decide
theorem K20_vok : (Item.s0 F.K20).vok = true := by decide
theorem K20_okv : F.K20.okv S0 [] = true := by decide
theorem K20_cost : F.K20.bf.cost ≤ 2000 := by decide
theorem S0_ok : ∀ k ∈ S0, k ≠ 23 ∧ k ≠ 24 ∧ k ≠ 26 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 ∧ k ≠ 32 := by decide
theorem okVs_mem {p : BF} (h : okVs p = true) {k : ℕ} (hk : k ∈ p.vs) :
    k ≠ 26 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 ∧ k ≠ 32 := by
  unfold okVs at h
  rw [List.all_eq_true] at h
  have := h k hk
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  tauto
theorem cong24 (p : BF) (hv : okVs p = true) {σ σ' : State} (h : Ag σ σ') (j : ℤ) :
    p.Holds (σ'.setv 24 j) ↔ p.Holds (σ.setv 24 j) := by
  refine BF.holds_congr (by simp [h.1]) p fun k hk => ?_
  obtain ⟨a, b, c, e, f⟩ := okVs_mem hv hk
  by_cases h24 : k = 24
  · subst h24; simp
  · simp [h24, h.2 k h24 a b c e f]
theorem Ag.trans {σ σ' σ'' : State} (h1 : Ag σ σ') (h2 : Ag σ' σ'') : Ag σ σ'' :=
  ⟨h2.1.trans h1.1, fun k a b c e f g => (h2.2 k a b c e f g).trans (h1.2 k a b c e f g)⟩
theorem safe24 (p : SB) (hok : p.okv (24 :: S0) [24] = true) (hn : Num lim N) {σ : State}
    (h0 : σ.loc 0 = N) (hm : MemB N σ.mem) (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) :
    ∀ j < N, p.bf.Safe lim (σ.setv 24 j) := fun j hj =>
  SB.safe p hn (by simp [h0]) hm (SB.rng_of p (24 :: S0) [24] _ hok (rng24 hS j hj) (by simp; omega))
theorem Ag_S0 {σ σ' : State} (h : Ag σ σ') (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) :
    ∀ x ∈ S0, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ N := by
  intro x hx
  obtain ⟨_, a, b, c, e, f, g⟩ := S0_ok x hx
  rw [h.2 x a b c e f g]; exact hS x hx
theorem Ag_set {σ σ' : State} (h : Ag σ σ') (k : ℕ) (hk : k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32) (v : ℤ) :
    Ag σ (σ'.setv k v) :=
  ⟨by simp [h.1], fun k' a b c e f g => by
    rw [State.setv_loc, Function.update_of_ne (by omega)]; exact h.2 k' a b c e f g⟩
theorem cnt_bound (c : ℕ) (hc : c ≤ 2000) : N * (8 + (c + 10)) + 6 ≤ 2100 * (N + 1) := by
  have : N * (8 + (c + 10)) ≤ N * 2018 := Nat.mul_le_mul_left _ (by omega)
  omega
theorem cnt_bound' (c : ℕ) (hc : c ≤ 2000) : N * (8 + (c + 4)) + 6 ≤ 2100 * (N + 1) := by
  have : N * (8 + (c + 4)) ≤ N * 2012 := Nat.mul_le_mul_left _ (by omega)
  omega
theorem stageE (hn : Num lim N) (σ : State) (h0 : σ.loc 0 = N) (hm : MemB N σ.mem)
    (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) :
    Ends lim P d cntStage σ (10000 * (N + 1)) (fun σ' => Ag σ σ' ∧
      σ'.loc 29 = cntP N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) ∧
      minChar N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) N (σ'.loc 30) ∧
      maxChar N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) N (σ'.loc 31) ∧
      σ'.loc 32 = cntP N (fun j => F.pNB.bf.Holds (σ.setv 24 j))) := by
  have hw := hn.w
  have hN : (0 : ℤ) ≤ N := by positivity
  have hw0 : ((0 : ℕ) : ℤ) ≤ lim.word := by push_cast; linarith
  have hw1 : (N : ℤ) + 1 ≤ lim.word := by linarith
  have ag0 : Ag σ σ := ⟨rfl, fun _ _ _ _ _ _ _ => rfl⟩
  have hA0 : ∀ σ' : State, Ag σ σ' → σ'.loc 0 = N := fun σ' h => by
    rw [h.2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0]
  have hAm : ∀ σ' : State, Ag σ σ' → MemB N σ'.mem := fun σ' h => by rw [h.1]; exact hm
  unfold cntStage
  refine Ends.setB hw0 (by simp [Expr.cost]; omega) ?_
  have ag1 := Ag_set ag0 29 (by norm_num) ((Expr.const 0).val σ)
  refine Ends.seqB (T₁ := 2100 * (N + 1)) (by simp [Expr.cost]; omega) ?_
  refine Ends.mono (cntS_ends (lim := lim) (P := P) (d := d) 24 29 26 N F.pTh.bf _ (hA0 _ ag1)
    (by simp; linarith) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (okVs_mem pTh_vs · |>.1 rfl) (okVs_mem pTh_vs · |>.2.1 rfl)
    (safe24 _ pTh_okv hn (hA0 _ ag1) (hAm _ ag1) (Ag_S0 ag1 hS))) (cnt_bound' _ pTh_cost) ?_
  rintro σ2 ⟨m2, l2, c2⟩
  have ag2 : Ag σ σ2 := Ag.trans ag1 ⟨m2, fun k a b c e f g => l2 k a c b⟩
  have v29 : σ2.loc 29 = cntP N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) := by
    rw [c2]; simp only [State.setv_loc, Function.update_self, Expr.val, Nat.cast_zero, zero_add]
    congr 2 <;> (funext j; exact propext (cong24 _ pTh_vs ag1 j))
  refine Ends.setB trivial (by simp [Expr.cost]; omega) ?_
  have ag3 := Ag_set ag2 30 (by norm_num) ((Expr.var 0).val σ2)
  refine Ends.seqB (T₁ := 2100 * (N + 1)) (by simp [Expr.cost]; omega) ?_
  refine Ends.mono (minS_ends (lim := lim) (P := P) (d := d) 24 30 26 N F.pTh.bf _ (hA0 _ ag3)
    hw1 (by simp [Expr.val, hA0 _ ag2]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (okVs_mem pTh_vs · |>.1 rfl) (okVs_mem pTh_vs · |>.2.2.1 rfl)
    (safe24 _ pTh_okv hn (hA0 _ ag3) (hAm _ ag3) (Ag_S0 ag3 hS))) (cnt_bound _ pTh_cost) ?_
  rintro σ4 ⟨m4, l4, c4⟩
  have ag4 : Ag σ σ4 := Ag.trans ag3 ⟨m4, fun k a b c e f g => l4 k a e b⟩
  have v29' : σ4.loc 29 = cntP N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) := by
    rw [l4 29 (by norm_num) (by norm_num) (by norm_num)]; simp [v29]
  have v30 : minChar N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) N (σ4.loc 30) := by
    have e : (fun j : ℕ => F.pTh.bf.Holds ((σ2.setv 30 ((Expr.var 0).val σ2)).setv 24 j)) =
        (fun j : ℕ => F.pTh.bf.Holds (σ.setv 24 j)) := by
      funext j; exact propext (cong24 _ pTh_vs ag3 j)
    rw [← e]; exact c4
  refine Ends.setB trivial (by simp [Expr.cost]; omega) ?_
  have ag5 := Ag_set ag4 31 (by norm_num) ((Expr.var 0).val σ4)
  refine Ends.seqB (T₁ := 2100 * (N + 1)) (by simp [Expr.cost]; omega) ?_
  refine Ends.mono (maxS_ends (lim := lim) (P := P) (d := d) 24 31 26 N F.pTh.bf _ (hA0 _ ag5)
    hw1 (by simp [Expr.val, hA0 _ ag4]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (okVs_mem pTh_vs · |>.1 rfl) (okVs_mem pTh_vs · |>.2.2.2.1 rfl)
    (safe24 _ pTh_okv hn (hA0 _ ag5) (hAm _ ag5) (Ag_S0 ag5 hS))) (cnt_bound _ pTh_cost) ?_
  rintro σ6 ⟨m6, l6, c6⟩
  have ag6 : Ag σ σ6 := Ag.trans ag5 ⟨m6, fun k a b c e f g => l6 k a f b⟩
  have v29'' : σ6.loc 29 = cntP N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) := by
    rw [l6 29 (by norm_num) (by norm_num) (by norm_num)]; simp [v29']
  have v30' : minChar N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) N (σ6.loc 30) := by
    rw [l6 30 (by norm_num) (by norm_num) (by norm_num)]; simpa using v30
  have v31 : maxChar N (fun j => F.pTh.bf.Holds (σ.setv 24 j)) N (σ6.loc 31) := by
    have e : (fun j : ℕ => F.pTh.bf.Holds ((σ4.setv 31 ((Expr.var 0).val σ4)).setv 24 j)) =
        (fun j : ℕ => F.pTh.bf.Holds (σ.setv 24 j)) := by
      funext j; exact propext (cong24 _ pTh_vs ag5 j)
    rw [← e]; exact c6
  refine Ends.setB hw0 (by simp [Expr.cost]; omega) ?_
  have ag7 := Ag_set ag6 32 (by norm_num) ((Expr.const 0).val σ6)
  refine Ends.mono (cntS_ends (lim := lim) (P := P) (d := d) 24 32 26 N F.pNB.bf _ (hA0 _ ag7)
    (by simp; linarith) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (okVs_mem pNB_vs · |>.1 rfl) (okVs_mem pNB_vs · |>.2.2.2.2 rfl)
    (safe24 _ pNB_okv hn (hA0 _ ag7) (hAm _ ag7) (Ag_S0 ag7 hS)))
    (by have := cnt_bound' (N := N) _ pNB_cost; simp [Expr.cost]; omega) ?_
  rintro σ8 ⟨m8, l8, c8⟩
  have ag8 : Ag σ σ8 := Ag.trans ag7 ⟨m8, fun k a b c e f g => l8 k a g b⟩
  refine ⟨ag8, ?_, ?_, ?_, ?_⟩
  · rw [l8 29 (by norm_num) (by norm_num) (by norm_num)]; simp [v29'']
  · rw [l8 30 (by norm_num) (by norm_num) (by norm_num)]; simpa using v30'
  · rw [l8 31 (by norm_num) (by norm_num) (by norm_num)]; simpa using v31
  · rw [c8]; simp only [State.setv_loc, Function.update_self, Expr.val, Nat.cast_zero, zero_add]
    congr 2 <;> (funext j; exact propext (cong24 _ pNB_vs ag7 j))
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
section
variable {lim : Limits} {P : Program} {d : ℕ} {N : ℕ}
theorem K20_holds (σ : State) :
    F.K20.bf.Holds σ ↔ (σ.loc 29 ≤ 2 ∧ σ.loc 22 ≤ σ.loc 32) := by
  simp [F.K20, F.le, SB.bf, BF.Holds, Cond.Holds, T.expr, Expr.val]
theorem eN_val0 (k c : ℕ) (σ : State) : (eN k c).val σ = k * σ.loc 0 + c := by
  simp [eN, Expr.val, Op.eval]
theorem toNat_lin (k c N : ℕ) : ((k : ℤ) * (N : ℤ) + (c : ℤ)).toNat = k * N + c := by
  rw [show (k : ℤ) * (N : ℤ) + (c : ℤ) = ((k * N + c : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
theorem stageF (hn : Num lim N) (σ : State) (h0 : σ.loc 0 = N) (hm : MemB N σ.mem)
    (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) :
    Ends lim P d outStage σ 3000 (fun σ' =>
      σ'.loc 0 = cl0 (F.K20.bf.Holds σ) (σ.loc 23) ∧
      σ'.mem = Function.update (Function.update σ.mem (20 * N + 8) (σ.loc 30)) (20 * N + 9)
        (if σ.loc 29 = 2 then σ.loc 31 else N)) := by
  have hw := hn.w
  have hsp := hn.space
  have hN : (0 : ℤ) ≤ N := by positivity
  have hKc := K20_cost
  unfold outStage
  have hck := (Item.ck (lim := lim) (P := P) (d := d) (.s0 F.K20) N K20_vok).1 σ
    ((Item.s0 F.K20).ψ_of K20_okv hn h0 hm hS)
  refine Ends.seqB (T₁ := F.K20.bf.cost + 6) (by omega) ?_
  refine Ends.mono hck le_rfl ?_
  rintro σ1 ⟨m1, l1, r1⟩
  have e0 : σ1.loc 0 = N := by rw [l1 0 (by simp [W0]), h0]
  have e23 : σ1.loc 23 = cl0 (F.K20.bf.Holds σ) (σ.loc 23) := r1
  have e29 : σ1.loc 29 = σ.loc 29 := l1 29 (by simp [W0])
  have e30 : σ1.loc 30 = σ.loc 30 := l1 30 (by simp [W0])
  have e31 : σ1.loc 31 = σ.loc 31 := l1 31 (by simp [W0])
  obtain ⟨s8, v8⟩ := eN_ok (σ := σ1) 20 8 (by norm_num) (by norm_num) hn e0
  refine Ends.storeB s8 trivial ⟨by rw [v8]; positivity, by
    rw [v8]; exact_mod_cast (show 20 * N + 8 < lim.space by omega)⟩
    (by simp [eN, vx, Expr.cost]; omega) ?_
  obtain ⟨s9, v9⟩ := eN_ok (σ := σ1.setm ((eN 20 8).val σ1).toNat ((vx 30).val σ1)) 20 9
    (by norm_num) (by norm_num) hn e0
  have hA9 : lim.Addr ((eN 20 9).val (σ1.setm ((eN 20 8).val σ1).toNat ((vx 30).val σ1))) :=
    ⟨by rw [v9]; positivity, by rw [v9]; exact_mod_cast (show 20 * N + 9 < lim.space by omega)⟩
  refine Ends.seqB (T₁ := 11) (by simp [eN, vx, Expr.cost]; omega) ?_
  refine Ends.iteL ⟨trivial, by show ((2 : ℕ) : ℤ) ≤ lim.word; push_cast; linarith⟩
    (by simp [vx, Expr.cost]) (fun hc => ?_) (fun hc => ?_)
  · refine Ends.storeL s9 trivial hA9 (by simp [eN, vx, Expr.cost]) ?_
    refine Ends.setL trivial (by simp [eN, vx, Expr.cost]; omega) ?_
    simp only [Cond.Holds, vx, Expr.val, State.setm_loc, e29] at hc
    refine ⟨by simp [vx, Expr.val, e23], ?_⟩
    simp only [State.setv_mem, State.setm_mem, State.setm_loc, eN_val0, e0, toNat_lin, vx, Expr.val,
      m1, e30, e31, hc]
    norm_num
  · refine Ends.storeL s9 trivial hA9 (by simp [eN, vx, Expr.cost]) ?_
    refine Ends.setL trivial (by simp [eN, vx, Expr.cost]; omega) ?_
    simp only [Cond.Holds, vx, Expr.val, State.setm_loc, e29] at hc
    refine ⟨by simp [vx, Expr.val, e23], ?_⟩
    have hc' : ¬ (σ.loc 29 = 2) := by exact_mod_cast hc
    simp only [State.setv_mem, State.setm_mem, State.setm_loc, eN_val0, e0, toNat_lin, vx, Expr.val,
      m1, e30, hc', if_false]
theorem num_of (hl : OkL lim N d 1) : Num lim N := by
  have hw := hl.word
  have hs := hl.space
  have hS : (N + 20) ^ 2 ≤ SPACE N := by
    unfold SPACE GT KMS KMSZ KM
    nlinarith [Nat.zero_le N]
  have hS2 : 30 * N + 20 ≤ SPACE N := by
    unfold SPACE GT KMS KB BASE KM
    omega
  refine ⟨?_, le_trans hS2 hs⟩
  have : ((N : ℤ) + 20) ^ 2 ≤ (SPACE N : ℤ) := by exact_mod_cast hS
  nlinarith
theorem memB_DK (mem : ℕ → ℤ) (D : Instance ℤ N) (hD : DenseArr mem N D) (hWF : DenseWF N D) :
    ∀ j < N, -1 ≤ mem (15 * N + 8 + j) ∧ mem (15 * N + 8 + j) ≤ 4 * N + 16 := by
  intro j hj
  have h := (hD ⟨j, hj⟩).2.2.2
  rw [show DK N + ((⟨j, hj⟩ : Fin N) : ℕ) = 15 * N + 8 + j by simp [DK, BASE]; ring] at h
  rw [h]
  unfold capCode
  cases hk : D.κ ⟨j, hj⟩ with
  | top => rw [WithTop.untopD_top]; unfold TOPV; constructor <;> omega
  | coe c =>
    have := hWF.2.2.2 ⟨j, hj⟩ c hk
    simp; omega
theorem kfun_DK (mem : ℕ → ℤ) (D : Instance ℤ N) (s : BatchState N) (hD : DenseArr mem N D) :
    ∀ j < N, mem (15 * N + 8 + j) = kfun (localInstance D s) j := by
  intro j hj
  have h := (hD ⟨j, hj⟩).2.2.2
  rw [show DK N + ((⟨j, hj⟩ : Fin N) : ℕ) = 15 * N + 8 + j by simp [DK, BASE]; ring] at h
  rw [h, kfun, dif_pos hj]
  unfold localInstance; split <;> rfl
theorem scLay_low (G : Instance ℤ N) (L L' : List (Option (ActualEdge N))) (j : ℕ)
    (hj : j < 3 * N ∨ 4 * N ≤ j) : scLay G L j = scLay G L' j := by
  unfold scLay
  split_ifs <;> first | rfl | omega
end
section
variable {N : ℕ}
theorem env_of (G : Instance ℤ N) (s : BatchState N) (I : ℤ) (teb tz hl ht : Option (ActualEdge N))
    (q2 : ℕ) (ρ : ℕ → ℤ) (h : ∀ k < 23, ρ k = frame (chkArgs N s I teb tz hl ht q2) k)
    (h27 : ρ 27 = maxRank G.a) (h28 : ρ 28 = maxRank G.b) (hc : s.h.card ≤ 2) :
    Env N G s I teb tz hl ht q2 ρ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h27, h28,
    hc⟩ <;> first
    | (rw [h 0 (by norm_num)]; rfl) | (rw [h 2 (by norm_num)]; rfl) | (rw [h 3 (by norm_num)]; rfl)
    | (rw [h 5 (by norm_num)]; rfl) | (rw [h 6 (by norm_num)]; rfl) | (rw [h 7 (by norm_num)]; rfl)
    | (rw [h 8 (by norm_num)]; rfl) | (rw [h 9 (by norm_num)]; rfl) | (rw [h 10 (by norm_num)]; rfl)
    | (rw [h 11 (by norm_num)]; rfl) | (rw [h 12 (by norm_num)]; rfl) | (rw [h 13 (by norm_num)]; rfl)
    | (rw [h 14 (by norm_num)]; rfl) | (rw [h 15 (by norm_num)]; rfl) | (rw [h 16 (by norm_num)]; rfl)
    | (rw [h 17 (by norm_num)]; rfl) | (rw [h 18 (by norm_num)]; rfl) | (rw [h 19 (by norm_num)]; rfl)
    | (rw [h 20 (by norm_num)]; rfl) | (rw [h 21 (by norm_num)]; rfl) | (rw [h 22 (by norm_num)]; rfl)
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
section
variable {N : ℕ}
theorem cntP_card (S : Finset (Fin N)) (f : ℕ → Prop) (h : ∀ x : Fin N, f x ↔ x ∈ S) :
    cntP N f = S.card := by
  classical
  rw [cntP_eq_card (inst := inferInstance) (fun x => x ∈ S) f h]
  congr 1; ext x; simp
theorem cl3 (A B C : Prop) :
    (cl0 C (cl0 B (bval A)) = 0 ∨ cl0 C (cl0 B (bval A)) = 1) ∧
    (cl0 C (cl0 B (bval A)) = 1 ↔ A ∧ B ∧ C) := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;>
    simp [cl0, bval, ha, hb, hc]
theorem S0_frame (s : BatchState N) (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ) :
    ∀ x ∈ S0, 0 ≤ frame (chkArgs N s I teb tz hl ht q2) x ∧
      frame (chkArgs N s I teb tz hl ht q2) x ≤ N := by
  intro x hx
  simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · show (0 : ℤ) ≤ N ∧ (N : ℤ) ≤ N
    exact ⟨by positivity, le_rfl⟩
  · exact eU_bnd _
  · exact eV_bnd _
  · exact eU_bnd _
  · exact eV_bnd _
  · exact eU_bnd _
  · exact eV_bnd _
  · exact hc1_bnd _
  · exact hc2_bnd _
  · exact eU_bnd _
  · exact eV_bnd _
  · exact eU_bnd _
  · exact eV_bnd _
  · exact eU_bnd _
  · exact eV_bnd _
  · exact eU_bnd _
  · exact eV_bnd _
theorem S0_lt23 : ∀ x ∈ S0, x < 23 := by decide
theorem good_of_abatch {G : Instance ℤ N} {s : BatchState N} {I : ℤ}
    {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} (h : ABatchP G s I teb tz hl ht q2) :
    GoodL (slots s teb tz hl ht) := by
  simp only [ABatchP] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
theorem pre_main (lim : Limits) (P : Program) (d N : ℕ) (D : Instance ℤ N) (mem : ℕ → ℤ)
    (s : BatchState N) (I : ℤ) (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ)
    (hok : OkL lim N d 1) (hD : DenseArr mem N D) (hWF : DenseWF N D) (hpre : ChkPre N s I q2) :
    Ends lim P d bodyPre ⟨frame (chkArgs N s I teb tz hl ht q2), mem⟩ (TPRE N) fun σ =>
      (σ.loc 0 = 0 ∨ σ.loc 0 = 1) ∧
      (σ.loc 0 = 1 ↔ ABatchP (localInstance D s) s I teb tz hl ht q2) ∧
      (σ.loc 0 = 1 → σ.mem (CHOUT N) = hc1 N (thE (localInstance D s) s I teb tz hl ht) ∧
        σ.mem (CHOUT N + 1) = hc2 N (thE (localInstance D s) s I teb tz hl ht)) ∧
      Frame mem σ.mem [RC N] := by
  have hn := num_of hok
  obtain ⟨⟨hi, -, hj, hjN, hq, hc⟩, -, hIN, hq2⟩ := hpre
  have hG := grng D s hWF
  set G := localInstance D s with hGdef
  set L := slots s teb tz hl ht with hLdef
  set σ0 : State := ⟨frame (chkArgs N s I teb tz hl ht q2), mem⟩ with hσ0
  have h00 : σ0.loc 0 = N := rfl
  have h01 : σ0.loc 1 = if s.orientA then 1 else 0 := rfl
  obtain ⟨K, hKdef⟩ : ∃ K, K = (N + 1) ^ 2 := ⟨_, rfl⟩
  have hK1 : N + 1 ≤ K := by rw [hKdef]; nlinarith
  have hTK : 1099511627776 * K ≤ TPRE N := by
    unfold TPRE; rw [hKdef]
    have : (N + 1) ^ 2 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    norm_num; omega
  have hcL : costL N items ≤ 81920 * K := by
    have := costL_le N items items_cb
    have hlen : items.length = 20 := rfl
    rw [hlen] at this
    rw [hKdef]; omega
  have hsl : slotVars.length = 7 := rfl
  unfold bodyPre
  refine Ends.seqB (T₁ := 300 * (N + 1)) (by omega) ?_
  refine Ends.mono (stageA hn D s mem hD hWF σ0 rfl h00 h01) le_rfl ?_
  rintro σA ⟨lA, l23A, mA, sA⟩
  have h0A : σA.loc 0 = N := (lA 0 (by norm_num) (by norm_num)).trans h00
  refine Ends.seqB (T₁ := 100 * (N + 1)) (by omega) ?_
  refine Ends.mono (stageB hn G [] σA h0A sA) le_rfl ?_
  rintro σB ⟨mB, lB, v27, v28⟩
  have hB : ∀ k < 23, σB.loc k = σ0.loc k := fun k hk => by
    rw [lB k (by omega) (by omega) (by omega), lA k (by omega) (by omega)]
  have h0B : σB.loc 0 = N := hB 0 (by norm_num)
  refine Ends.seqB (T₁ := 100 * slotVars.length) (by simp [slotVars]; omega) ?_
  have hzip : ∀ p ∈ slotVars.zip L, p.1 ≠ 23 ∧ p.1 + 1 ≠ 23 ∧ p.1 ≠ 0 ∧ σB.loc p.1 = eU N p.2 ∧
      σB.loc (p.1 + 1) = eV N p.2 := by
    intro p hp
    simp only [slotVars, hLdef, slots, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num, by norm_num, by rw [hB _ (by norm_num)]; rfl,
        by rw [hB _ (by norm_num)]; rfl⟩
  have hC0 : InvC σB ([] : List (Option (ActualEdge N))) σB := by
    refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun j hj => ?_, fun _ j hj => ?_⟩
    · rw [lB 23 (by norm_num) (by norm_num) (by norm_num), l23A, bval_pos GoodL_nil]
    · rw [mB, show 23 * N + 10 + j = 20 * N + 10 + (3 * N + j) by ring, sA _ (by omega),
        scLay_mt' _ _ j hj, fM_nil j hj]
      exact ⟨by positivity, le_rfl⟩
    · rw [mB, show 23 * N + 10 + j = 20 * N + 10 + (3 * N + j) by ring, sA _ (by omega),
        scLay_mt' _ _ j hj]
  refine Ends.mono (insAll_ends hn σB h0B slotVars L [] σB rfl hzip hC0) le_rfl ?_
  intro σC hC
  rw [List.nil_append] at hC
  obtain ⟨c23, lC, mC, bC, gC⟩ := hC
  have hCk : ∀ k < 23, σC.loc k = σ0.loc k := fun k hk => by rw [lC k (by omega), hB k hk]
  have h0C : σC.loc 0 = N := hCk 0 (by norm_num)
  have hSC : ∀ x ∈ S0, 0 ≤ σC.loc x ∧ σC.loc x ≤ N := fun x hx => by
    rw [hCk x (S0_lt23 x hx)]; exact S0_frame s I teb tz hl ht q2 x hx
  have mCA : ∀ a, (a < 23 * N + 10 ∨ 24 * N + 10 ≤ a) → σC.mem a = σA.mem a := fun a ha => by
    rw [mC a ha, mB]
  have hScB : ScB N (scLay G L) := scLay_bnd G L hG
  have hMemB : MemB N σC.mem := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_or_ge j (3 * N) with h3 | h3
      · rw [mCA _ (by omega), sA j hj, scLay_low G [] L j (Or.inl h3)]; exact hScB j hj
      rcases Nat.lt_or_ge j (4 * N) with h4 | h4
      · rw [show 20 * N + 10 + j = 23 * N + 10 + (j - 3 * N) by omega]; exact bC _ (by omega)
      · rw [mCA _ (by omega), sA j hj, scLay_low G [] L j (Or.inr h4)]; exact hScB j hj
    · rw [mCA _ (by omega), mA _ (by omega)]; exact memB_DK mem D hD hWF j hj
  refine Ends.seqB (T₁ := costL N items) (by omega) ?_
  refine Ends.mono ((runL_ck (lim := lim) (P := P) (d := d) N items items_vok).1 σC
    (allψ_of items items_okv hn h0C hMemB hSC)) le_rfl ?_
  rintro σD ⟨mD, lD, rD⟩
  have hDk : ∀ k < 23, σD.loc k = σ0.loc k := fun k hk => by
    rw [lD k (by simp only [W0]; omega), hCk k hk]
  have h0D : σD.loc 0 = N := hDk 0 (by norm_num)
  have hSD : ∀ x ∈ S0, 0 ≤ σD.loc x ∧ σD.loc x ≤ N := fun x hx => by
    rw [hDk x (S0_lt23 x hx)]; exact S0_frame s I teb tz hl ht q2 x hx
  have hMemBD : MemB N σD.mem := by rw [mD]; exact hMemB
  refine Ends.seqB (T₁ := 10000 * (N + 1)) (by omega) ?_
  refine Ends.mono (stageE hn σD h0D hMemBD hSD) le_rfl ?_
  rintro σE ⟨agE, v29, v30, v31, v32⟩
  have h0E : σE.loc 0 = N := by
    rw [agE.2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h0D]
  have hSE : ∀ x ∈ S0, 0 ≤ σE.loc x ∧ σE.loc x ≤ N := Ag_S0 agE hSD
  have hMemBE : MemB N σE.mem := by rw [agE.1]; exact hMemBD
  refine Ends.mono (stageF hn σE h0E hMemBE hSE) (by omega) ?_
  rintro σF ⟨fl0, fm⟩
  have e23 : σE.loc 23 = cl0 (allφ N items σC) (bval (GoodL L)) := by
    rw [agE.2 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      rD, c23]
  rw [e23] at fl0
  obtain ⟨h01', hiff⟩ := cl3 (GoodL L) (allφ N items σC) (F.K20.bf.Holds σE)
  rw [← fl0] at h01' hiff
  have hsem : GoodL L →
      (((allφ N items σC ∧ F.K20.bf.Holds σE) ↔
        ((∀ it ∈ items, it.semφ N σC.loc (scLay G L) (kfun G)) ∧
          ((thE G s I teb tz hl ht).card ≤ 2 ∧
            q2 ≤ (Finset.univ.filter fun y => G.isA y = false ∧ G.a y = I ∧ s.j < G.b y ∧
              inVB L y = false).card))) ∧
      ((∀ x : Fin N, F.pTh.bf.Holds (σD.setv 24 x) ↔ x ∈ thE G s I teb tz hl ht) ∧
        σE.loc 29 = (thE G s I teb tz hl ht).card)) := by
    intro hg
    have hMS : MemS N σC.mem (scLay G L) (kfun G) := by
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_ge j (3 * N) with h3 | h3
        · rw [mCA _ (by omega), sA j hj, scLay_low G [] L j (Or.inl h3)]
        rcases Nat.lt_or_ge j (4 * N) with h4 | h4
        · rw [show 20 * N + 10 + j = 23 * N + 10 + (j - 3 * N) by omega, gC hg _ (by omega),
            show j = 3 * N + (j - 3 * N) by omega, scLay_mt' _ _ _ (by omega)]
          congr 1; omega
        · rw [mCA _ (by omega), sA j hj, scLay_low G [] L j (Or.inr h4)]
      · rw [mCA _ (by omega), mA _ (by omega)]; exact kfun_DK mem D s hD j hj
    have EC : Env N G s I teb tz hl ht q2 σC.loc :=
      env_of G s I teb tz hl ht q2 σC.loc (fun k hk => hCk k hk)
        (by rw [lC 27 (by norm_num), v27]) (by rw [lC 28 (by norm_num), v28]) hc
    have ED : Env N G s I teb tz hl ht q2 σD.loc :=
      env_of G s I teb tz hl ht q2 σD.loc (fun k hk => hDk k hk)
        (by rw [lD 27 (by simp [W0]), lC 27 (by norm_num), v27])
        (by rw [lD 28 (by simp [W0]), lC 28 (by norm_num), v28]) hc
    have hMSD : MemS N σD.mem (scLay G L) (kfun G) := by rw [mD]; exact hMS
    have fTh : ∀ x : Fin N, F.pTh.bf.Holds (σD.setv 24 x) ↔ x ∈ thE G s I teb tz hl ht := by
      intro x
      rw [SB.holds (σ := σD.setv 24 x) F.pTh (by simp [h0D]) hMSD hScB
        (SB.rng_of F.pTh (24 :: S0) [24] _ pTh_okv (rng24 hSD x x.isLt) (by simp))]
      simp only [State.setv_loc]
      rw [kTh ED x]
      simp [thE]
    have fNB : ∀ x : Fin N, F.pNB.bf.Holds (σD.setv 24 x) ↔
        x ∈ (Finset.univ.filter fun y => G.isA y = false ∧ G.a y = I ∧ s.j < G.b y ∧
          inVB L y = false) := by
      intro x
      rw [SB.holds (σ := σD.setv 24 x) F.pNB (by simp [h0D]) hMSD hScB
        (SB.rng_of F.pNB (24 :: S0) [24] _ pNB_okv (rng24 hSD x x.isLt) (by simp))]
      simp only [State.setv_loc]
      rw [kNB ED x]
      simp [← hLdef]
    have c29 : σE.loc 29 = (thE G s I teb tz hl ht).card := by rw [v29, cntP_card _ _ fTh]
    have c32 : σE.loc 32 = (Finset.univ.filter fun y => G.isA y = false ∧ G.a y = I ∧
        s.j < G.b y ∧ inVB L y = false).card := by rw [v32, cntP_card _ _ fNB]
    have c22 : σE.loc 22 = q2 := by
      rw [agE.2 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), hDk 22 (by norm_num)]; rfl
    refine ⟨?_, fTh, c29⟩
    rw [allφ_iff items items_okv h0C hMS hScB hSC, K20_holds, c29, c32, c22]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by exact_mod_cast b, by exact_mod_cast c⟩
  have EC : Env N G s I teb tz hl ht q2 σC.loc :=
    env_of G s I teb tz hl ht q2 σC.loc (fun k hk => hCk k hk)
      (by rw [lC 27 (by norm_num), v27]) (by rw [lC 28 (by norm_num), v28]) hc
  have hab := abatch_iff EC hG hi hj hjN hq hIN hq2
  refine ⟨h01', ?_, ?_, ?_⟩
  · rw [hiff]
    constructor
    · rintro ⟨hg, ha, hk⟩
      exact hab.1 ⟨hg, (hsem hg).1.1 ⟨ha, hk⟩⟩
    · intro hA
      have hg := good_of_abatch hA
      have h2 := (hsem hg).1.2 (hab.2 hA).2
      exact ⟨hg, h2.1, h2.2⟩
  · intro h1
    obtain ⟨hg, ha, hk⟩ := hiff.1 h1
    have hcard := ((hsem hg).1.1 ⟨ha, hk⟩).2.1
    obtain ⟨-, fTh, c29⟩ := hsem hg
    have hCH : CHOUT N = 20 * N + 8 := by simp [CHOUT, CSCR, BASE]; ring
    rw [hCH, fm]
    constructor
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact minChar_hc1 _ _ fTh _ v30
    · rw [show 20 * N + 8 + 1 = 20 * N + 9 by ring, Function.update_self, c29]
      exact hc2_of _ _ fTh _ v31 hcard
  · intro a ha
    simp only [RC, CSCR, BASE, List.mem_singleton, forall_eq] at ha
    rw [fm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), agE.1, mD,
      mCA _ (by omega), mA _ (by omega)]
end WSR.PRE
namespace WSR
theorem specPre_ok (P : Light.Program) (hb : ∀ p ∈ progPre, P[p.1]? = some p.2) : SpecPre P := by
  refine ⟨PRE.bodyPre, hb (31, PRE.bodyPre) (by simp [progPre]), ?_⟩
  intro lim d N D mem s I teb tz hl ht q2 hok hD hWF hpre
  exact PRE.pre_main lim P d N D mem s I teb tz hl ht q2 hok hD hWF hpre
end WSR


