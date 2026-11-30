-- Prove2me | Definitions.hex_7e.hex_74.Def_WSR_PKO
-- name    : WSR_PKO
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:09:54.316264+00:00
-- url     : https://prove2.me/theorems/7e74a2be-15e7-54ca-8e8f-7ccad9ffaa2f
-- title:
--   Two-master roommates program verification unit WSR_PKO
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_bb.hex_cc.Def_WSR_Base
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR
open Light TwoMasterRoommates.Capped
namespace PKO
abbrev addrE (c0 c1 x : ℕ) : Expr := k c0 *' v 0 +' k c1 +' v x
def cntLoop : Stmt :=
  forL 3 (k 0) (v 1) (.ite (M (addrE 28 16 3) =' k 2) (.set 5 (v 5 +' k 1)) .skip)
def inc6 : Stmt := .set 6 (v 6 +' k 1)
def inner : Stmt :=
  .ite (M (addrE 28 16 4) =' k 2)
    (.ite (M (addrE 34 22 4) <' M (addrE 34 22 3)) inc6
      (.ite (M (addrE 34 22 4) =' M (addrE 34 22 3)) (.ite (v 4 <' v 3) inc6 .skip) .skip))
    .skip
def posBody : Stmt := .set 6 (k 0) ;; forL 4 (k 0) (v 1) inner ;; .store (addrE 43 31 3) (v 6)
def posLoop : Stmt := forL 3 (k 0) (v 1) posBody
def wbody : Stmt :=
  .ite (M (addrE 28 16 3) =' k 2)
    (.ite (M (addrE 43 31 3) <' v 7) (.store (addrE 40 28 3) (k 1)) (.store (addrE 40 28 3) (k 2)))
    (.store (addrE 40 28 3) (M (addrE 28 16 3)))
def writeLoop : Stmt := forL 3 (k 0) (v 1) wbody
def roundS : Stmt :=
  writeLoop ;; .call 6 [v 0, v 1, v 2] 8 ;; .ite (v 8 =' k 1) (.set 9 (k 1)) .skip ;;
    .set 7 (v 7 -' k 2)
def mainLoop : Stmt := .while (k 0 <' v 7 +' k 1) roundS
def body : Stmt :=
  .set 5 (k 0) ;; cntLoop ;; posLoop ;; .set 9 (k 0) ;; .set 7 (v 5) ;; mainLoop ;; .set 0 (v 9)
end PKO
def progKopt : List (ℕ × Stmt) := [(5, PKO.body)]
namespace PKO
theorem KKIND_eq (N : ℕ) : KKIND N = 28 * N + 16 := by simp [KKIND, KB, BASE]; ring
theorem KR_eq (N : ℕ) : KR N = 34 * N + 22 := by simp [KR, KB, BASE, KM]; ring
theorem KKIND2_eq (N : ℕ) : KKIND2 N = 40 * N + 28 := by simp [KKIND2, KB, BASE, KM]; ring
theorem KOS_eq (N : ℕ) : KOS N = 43 * N + 31 := by simp [KOS, KB, BASE, KM]; ring
theorem KMARK_eq (N : ℕ) : KMARK N = 31 * N + 19 := by simp [KMARK, KB, BASE, KM]; ring
theorem KC_eq (N : ℕ) : KC N = 37 * N + 25 := by simp [KC, KB, BASE, KM]; ring
theorem KMS_eq (N : ℕ) : KMS N = 52 * N + 40 := by simp [KMS, KB, BASE, KM]; ring
theorem KM_eq (N : ℕ) : KM N = 3 * N + 3 := rfl
theorem SPACE_ge (N : ℕ) : 52 * N + 40 + KMSZ N ≤ SPACE N := by
  simp only [SPACE, GT, KMS_eq]; omega
section
variable {lim : Limits} {σ : State}
theorem addrE_cost (c0 c1 x : ℕ) : (addrE c0 c1 x).cost = 7 := rfl
theorem addrE_ok (N : ℕ) (c0 c1 x j : ℕ) (h0 : σ.loc 0 = N) (hx : σ.loc x = j)
    (hb : c0 * N + c1 + j < lim.space) (hw : ((c0 * N + c1 + j : ℕ) : ℤ) ≤ lim.word)
    (hc : (c0 : ℤ) ≤ lim.word ∧ (c1 : ℤ) ≤ lim.word) :
    (addrE c0 c1 x).Safe lim σ ∧ (addrE c0 c1 x).val σ = ((c0 * N + c1 + j : ℕ) : ℤ) ∧
      lim.Addr ((addrE c0 c1 x).val σ) := by
  have hv : (addrE c0 c1 x).val σ = ((c0 * N + c1 + j : ℕ) : ℤ) := by
    simp [h0, hx]
  refine ⟨?_, hv, ?_⟩
  · simp only [Expr.Safe, Expr.val, Op.eval, h0, hx, abs_le]
    push_cast at hw ⊢
    constructorm* _ ∧ _ <;> first | trivial | exact hc.1 | exact hc.2 |
      nlinarith [Nat.zero_le N, Nat.zero_le j, Nat.zero_le c0, Nat.zero_le c1]
  · rw [hv]; constructor <;> push_cast <;> omega
theorem load_val (e : Expr) (a : ℕ) (h : e.val σ = (a : ℤ)) : (M e).val σ = σ.mem a := by
  simp [h]
end
section
variable {m : ℕ}
theorem cnt_zero (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x : Fin m => x.val < 0 ∧ p x).card = 0 := by
  simp
theorem cnt_succ (p : Fin m → Prop) [DecidablePred p] (j : ℕ) (hj : j < m) :
    (Finset.univ.filter fun x : Fin m => x.val < j + 1 ∧ p x).card =
      (Finset.univ.filter fun x : Fin m => x.val < j ∧ p x).card +
        (if p ⟨j, hj⟩ then 1 else 0) := by
  split_ifs with hp
  · rw [← Finset.card_insert_of_notMem (a := (⟨j, hj⟩ : Fin m))]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Fin.ext h)
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Nat.lt_succ_self _, hp⟩
        · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · simp
  · simp only [add_zero]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      · exact ⟨h, h2⟩
      · exact absurd (by rw [show (⟨j, hj⟩ : Fin m) = x from Fin.ext h.symm]; exact h2) hp
    · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
theorem cnt_full (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter fun x : Fin m => x.val < m ∧ p x).card =
      (Finset.univ.filter p).card := by
  congr 1; ext x; simp
end
theorem kindCode_two (a : Kind) : kindCode a = 2 ↔ a = .optional := by
  cases a <;> simp [kindCode]
structure Ctx (lim : Limits) (N m : ℕ) : Prop where
  hm : m ≤ 3 * N + 3
  hsp : 52 * N + 40 ≤ lim.space
  hw : (100 * (N : ℤ) + 100) ≤ lim.word
theorem ctx_of {lim : Limits} {N d h m : ℕ} (hok : OkL lim N d h) (hm : m ≤ KM N) : Ctx lim N m := by
  have h1 := SPACE_ge N
  have h2 := hok.space
  have h3 := hok.word
  refine ⟨by simpa [KM] using hm, by omega, ?_⟩
  have : ((SPACE N : ℕ) : ℤ) ≥ 52 * N + 40 := by exact_mod_cast (by omega : SPACE N ≥ 52 * N + 40)
  nlinarith
section
variable {lim : Limits} {σ : State} {N m : ℕ}
theorem ld_ok (C : Ctx lim N m) (c0 c1 x j : ℕ) (h0 : σ.loc 0 = N) (hx : σ.loc x = j)
    (hj : j < m) (hc0 : c0 ≤ 46) (hc1 : c1 ≤ 34) (hb : c0 * N + c1 + j ≤ 46 * N + 34) :
    (M (addrE c0 c1 x)).Safe lim σ ∧ (M (addrE c0 c1 x)).val σ = σ.mem (c0 * N + c1 + j) ∧
      (addrE c0 c1 x).Safe lim σ ∧ (addrE c0 c1 x).val σ = ((c0 * N + c1 + j : ℕ) : ℤ) ∧
      lim.Addr ((addrE c0 c1 x).val σ) := by
  have hw := C.hw
  have hsp := C.hsp
  obtain ⟨h1, h2, h3⟩ := addrE_ok (lim := lim) (σ := σ) N c0 c1 x j h0 hx (by omega)
    (by push_cast; omega) (by constructor <;> omega)
  exact ⟨⟨h1, h3⟩, load_val _ _ h2, h1, h2, h3⟩
theorem k_safe (C : Ctx lim N m) (n : ℕ) (hn : n ≤ 100) : (k n).Safe lim σ := by
  have := C.hw; simp; omega
end
section
variable {lim : Limits} {P : Program} {d N m R : ℕ} {K : Kernel (Fin m) ℤ}
def cntK (K : Kernel (Fin m) ℤ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin m => x.val < j ∧ K.kind x = .optional).card
theorem cnt_spec (C : Ctx lim N m) (σ : State)
    (hk : ∀ x : Fin m, σ.mem (KKIND N + x) = kindCode (K.kind x))
    (h0 : σ.loc 0 = N) (h1 : σ.loc 1 = m) (h5 : σ.loc 5 = 0) :
    Ends lim P d cntLoop σ (38 * m + 6) (fun σ' => σ'.mem = σ.mem ∧
      (∀ y, y ≠ 3 → y ≠ 5 → σ'.loc y = σ.loc y) ∧ σ'.loc 5 = nO K) := by
  have hw := C.hw
  unfold cntLoop
  refine Ends.forL' 0 m 30 (fun j σ' => σ'.mem = σ.mem ∧ σ'.loc 3 = j ∧
      (∀ y, y ≠ 3 → y ≠ 5 → σ'.loc y = σ.loc y) ∧ σ'.loc 5 = cntK K j)
    (k_safe C 0 (by omega)) (by simp) (Nat.zero_le _) (by push_cast; have := C.hm; omega) ?_ ?_ ?_
    (by simp [forOv]; omega) ?_
  · refine ⟨rfl, by simp, fun y h3 h5' => by simp [h3], ?_⟩
    simp [h5, cntK]
  · rintro j σ' - hj ⟨-, h3, hl, -⟩
    refine ⟨by simp [h3], by simp, ?_⟩
    simp [hl 1 (by omega) (by omega), h1]
  · rintro j σ' - hj ⟨hm', h3, hl, hc⟩
    have h0' : σ'.loc 0 = N := by rw [hl 0 (by omega) (by omega), h0]
    obtain ⟨ls, lv, -, -, -⟩ := ld_ok (σ := σ') C 28 16 3 j h0' (by rw [h3]) hj (by omega)
      (by omega) (by have := C.hm; omega)
    have hkj : σ'.mem (28 * N + 16 + j) = kindCode (K.kind ⟨j, hj⟩) := by
      rw [hm', ← hk ⟨j, hj⟩, KKIND_eq]
    refine Ends.iteL ⟨ls, k_safe C 2 (by omega)⟩ (by simp) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, lv, hkj] at hc2
      have hc2' : K.kind ⟨j, hj⟩ = .optional := (kindCode_two _).1 (by simpa using hc2)
      refine Ends.setL ?_ (by simp) ?_
      · simp [abs_le, hc]
        have : cntK K j ≤ m := by
          unfold cntK; exact (Finset.card_filter_le _ _).trans (by simp)
        have := C.hm; constructor <;> omega
      · refine ⟨by simp [h3], by simp [hm'], by simp, fun y hy3 hy5 => ?_, ?_⟩
        · simp [hy3, hy5, hl y hy3 hy5]
        · rw [show cntK K (j + 1) = cntK K j + 1 from by
            unfold cntK; rw [cnt_succ (fun x => K.kind x = .optional) j hj, if_pos hc2']]
          simp [hc]
    · intro hc2
      simp only [Cond.Holds, lv, hkj] at hc2
      have hc2' : ¬ K.kind ⟨j, hj⟩ = .optional := fun h => hc2 (by simp [h, kindCode])
      refine Ends.skip' ⟨by simp [h3], by simp [hm'], by simp, fun y hy3 hy5 => ?_, ?_⟩
      · simp [hy3, hl y hy3 hy5]
      · rw [show cntK K (j + 1) = cntK K j from by
            unfold cntK; rw [cnt_succ (fun x => K.kind x = .optional) j hj, if_neg hc2']; rfl]
        simp [hc]
  · rintro σ' ⟨hm', -, hl, hc⟩
    refine ⟨hm', hl, ?_⟩
    rw [hc, cntK, cnt_full]; rfl
end
section
variable {lim : Limits} {P : Program} {d N m R : ℕ} {K : Kernel (Fin m) ℤ}
def posP (K : Kernel (Fin m) ℤ) (x y : Fin m) : Prop :=
  K.kind y = .optional ∧ (K.r y < K.r x ∨ (K.r y = K.r x ∧ y < x))
instance (K : Kernel (Fin m) ℤ) (x : Fin m) : DecidablePred (posP K x) := by
  intro y; unfold posP; infer_instance
theorem pos_eq (K : Kernel (Fin m) ℤ) (x : Fin m) :
    pos K x = (Finset.univ.filter (posP K x)).card := by
  unfold pos posP; congr 1
theorem inner_body (C : Ctx lim N m) (τ : State) (x : Fin m) (y : ℕ) (hy : y < m)
    (hkind : ∀ z : Fin m, τ.mem (KKIND N + z) = kindCode (K.kind z))
    (hr : ∀ z : Fin m, τ.mem (KR N + z) = K.r z)
    (h0 : τ.loc 0 = N) (h3 : τ.loc 3 = x.val) (h4 : τ.loc 4 = y) (h6 : 0 ≤ τ.loc 6)
    (h6' : τ.loc 6 ≤ m) :
    Ends lim P d inner τ 60 (fun τ' =>
      τ' = if posP K x ⟨y, hy⟩ then τ.setv 6 (τ.loc 6 + 1) else τ) := by
  have hm := C.hm
  have hw := C.hw
  obtain ⟨ks, kv, -⟩ := ld_ok (σ := τ) C 28 16 4 y h0 h4 hy (by omega) (by omega) (by omega)
  obtain ⟨rys, ryv, -⟩ := ld_ok (σ := τ) C 34 22 4 y h0 h4 hy (by omega) (by omega) (by omega)
  obtain ⟨rxs, rxv, -⟩ := ld_ok (σ := τ) C 34 22 3 x.val h0 h3 x.isLt (by omega) (by omega)
    (by have := x.isLt; omega)
  have ek : τ.mem (28 * N + 16 + y) = kindCode (K.kind ⟨y, hy⟩) := by
    rw [← hkind ⟨y, hy⟩, KKIND_eq]
  have ery : τ.mem (34 * N + 22 + y) = K.r ⟨y, hy⟩ := by rw [← hr ⟨y, hy⟩, KR_eq]
  have erx : τ.mem (34 * N + 22 + x.val) = K.r x := by rw [← hr x, KR_eq]
  have incE : Ends lim P d inc6 τ 4 (fun τ' => τ' = τ.setv 6 (τ.loc 6 + 1)) := by
    refine Ends.setL ?_ (by simp) ?_
    · simp [abs_le]; constructor <;> omega
    · simp
  have k2 : (k 2).Safe lim τ := k_safe C 2 (by omega)
  unfold inner
  refine Ends.iteL ⟨ks, k2⟩ (by simp) ?_ ?_
  · intro hc
    simp only [Cond.Holds, kv, ek] at hc
    have hopt : K.kind ⟨y, hy⟩ = .optional := (kindCode_two _).1 (by simpa using hc)
    refine Ends.iteL ⟨rys, rxs⟩ (by simp) ?_ ?_
    · intro hlt
      simp only [Cond.Holds, ryv, rxv, ery, erx] at hlt
      refine Ends.mono incE (by simp) ?_
      rintro τ' rfl
      rw [if_pos ⟨hopt, Or.inl hlt⟩]
    · intro hlt
      simp only [Cond.Holds, ryv, rxv, ery, erx] at hlt
      refine Ends.iteL ⟨rys, rxs⟩ (by simp) ?_ ?_
      · intro heq
        simp only [Cond.Holds, ryv, rxv, ery, erx] at heq
        refine Ends.iteL ⟨trivial, trivial⟩ (by simp) ?_ ?_
        · intro hl
          simp only [Cond.Holds, Expr.val, h4, h3] at hl
          refine Ends.mono incE (by simp) ?_
          rintro τ' rfl
          rw [if_pos ⟨hopt, Or.inr ⟨heq, by rw [Fin.lt_def]; exact_mod_cast hl⟩⟩]
        · intro hl
          simp only [Cond.Holds, Expr.val, h4, h3] at hl
          refine Ends.skip' ?_
          rw [if_neg]
          rintro ⟨-, h | ⟨-, h⟩⟩
          · exact hlt h
          · exact hl (by rw [Fin.lt_def] at h; exact_mod_cast h)
      · intro hne
        simp only [Cond.Holds, ryv, rxv, ery, erx] at hne
        refine Ends.skip' ?_
        rw [if_neg]
        rintro ⟨-, h | ⟨h, -⟩⟩
        · exact hlt h
        · exact hne h
  · intro hc
    simp only [Cond.Holds, kv, ek] at hc
    refine Ends.skip' ?_
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hc (by simp [h, kindCode])
theorem inner_spec (C : Ctx lim N m) (σ : State) (x : Fin m)
    (hkind : ∀ z : Fin m, σ.mem (KKIND N + z) = kindCode (K.kind z))
    (hr : ∀ z : Fin m, σ.mem (KR N + z) = K.r z)
    (h0 : σ.loc 0 = N) (h1 : σ.loc 1 = m) (h3 : σ.loc 3 = x.val) (h6 : σ.loc 6 = 0) :
    Ends lim P d (forL 4 (k 0) (v 1) inner) σ (68 * m + 6) (fun σ' => σ'.mem = σ.mem ∧
      (∀ z, z ≠ 4 → z ≠ 6 → σ'.loc z = σ.loc z) ∧ σ'.loc 6 = pos K x) := by
  have hw := C.hw
  have hm := C.hm
  refine Ends.forL' 0 m 60 (fun j σ' => σ'.mem = σ.mem ∧ σ'.loc 4 = j ∧
      (∀ z, z ≠ 4 → z ≠ 6 → σ'.loc z = σ.loc z) ∧
      σ'.loc 6 = (Finset.univ.filter fun y : Fin m => y.val < j ∧ posP K x y).card)
    (k_safe C 0 (by omega)) (by simp) (Nat.zero_le _) (by push_cast; omega) ?_ ?_ ?_
    (by simp [forOv]; omega) ?_
  · refine ⟨rfl, by simp, fun z h4 h6' => by simp [h4], ?_⟩
    simp [h6]
  · rintro j σ' - hj ⟨-, h4, hl, -⟩
    refine ⟨by simp [h4], by simp, ?_⟩
    simp [hl 1 (by omega) (by omega), h1]
  · rintro j σ' - hj ⟨hm', h4, hl, hc⟩
    have hcle : (Finset.univ.filter fun y : Fin m => y.val < j ∧ posP K x y).card ≤ m :=
      (Finset.card_filter_le _ _).trans (by simp)
    refine Ends.mono (inner_body (P := P) (d := d) C σ' x j hj (by rw [hm']; exact hkind)
      (by rw [hm']; exact hr) (by rw [hl 0 (by omega) (by omega), h0])
      (by rw [hl 3 (by omega) (by omega), h3]) h4 (by rw [hc]; omega) (by rw [hc]; omega))
      le_rfl ?_
    rintro τ rfl
    have key := cnt_succ (posP K x) j hj
    split_ifs with hp
    · rw [if_pos hp] at key
      refine ⟨by simp [h4], by simp [hm'], by simp, fun z hz4 hz6 => ?_, ?_⟩
      · simp [hz4, hz6, hl z hz4 hz6]
      · rw [key]; simp [hc]
    · rw [if_neg hp] at key
      refine ⟨by simp [h4], by simp [hm'], by simp, fun z hz4 hz6 => ?_, ?_⟩
      · simp [hz4, hl z hz4 hz6]
      · rw [key]; simp [hc]
  · rintro σ' ⟨hm', -, hl, hc⟩
    refine ⟨hm', hl, ?_⟩
    rw [hc, cnt_full, pos_eq]
end
section
variable {lim : Limits} {P : Program} {d N m R : ℕ} {K : Kernel (Fin m) ℤ}
theorem pos_spec (C : Ctx lim N m) (σ : State)
    (hkind : ∀ z : Fin m, σ.mem (KKIND N + z) = kindCode (K.kind z))
    (hr : ∀ z : Fin m, σ.mem (KR N + z) = K.r z)
    (h0 : σ.loc 0 = N) (h1 : σ.loc 1 = m) :
    Ends lim P d posLoop σ (m * (68 * m + 28) + 6) (fun σ' =>
      (∀ z, z ≠ 3 → z ≠ 4 → z ≠ 6 → σ'.loc z = σ.loc z) ∧
      (∀ a, (a < KOS N ∨ KOS N + m ≤ a) → σ'.mem a = σ.mem a) ∧
      (∀ x : Fin m, σ'.mem (KOS N + x) = pos K x)) := by
  have hw := C.hw
  have hm := C.hm
  have hsp := C.hsp
  have hKOS := KOS_eq N
  have hKK := KKIND_eq N
  have hKR := KR_eq N
  unfold posLoop
  refine Ends.forL' 0 m (68 * m + 20) (fun j σ' => σ'.loc 3 = j ∧
      (∀ z, z ≠ 3 → z ≠ 4 → z ≠ 6 → σ'.loc z = σ.loc z) ∧
      (∀ a, (a < KOS N ∨ KOS N + m ≤ a) → σ'.mem a = σ.mem a) ∧
      (∀ x : Fin m, x.val < j → σ'.mem (KOS N + x) = pos K x))
    (k_safe C 0 (by omega)) (by simp) (Nat.zero_le _) (by push_cast; omega) ?_ ?_ ?_
    (by simp [forOv]; nlinarith) ?_
  · refine ⟨by simp, fun z h3 _ _ => by simp [h3], fun a _ => rfl, fun x hx => by omega⟩
  · rintro j σ' - hj ⟨h3, hl, -, -⟩
    refine ⟨h3, by simp, ?_⟩
    simp [hl 1 (by omega) (by omega) (by omega), h1]
  · rintro j σ' - hj ⟨h3, hl, hmem, hpos⟩
    have h0' : σ'.loc 0 = N := by rw [hl 0 (by omega) (by omega) (by omega), h0]
    have h1' : σ'.loc 1 = m := by rw [hl 1 (by omega) (by omega) (by omega), h1]
    unfold posBody
    refine Ends.setB (k_safe C 0 (by omega)) (by simp) ?_
    set τ := σ'.setv 6 ((k 0).val σ') with hτ
    have hkind' : ∀ z : Fin m, τ.mem (KKIND N + z) = kindCode (K.kind z) := by
      intro z; rw [hτ, State.setv_mem, hmem _ (Or.inl (by have := z.isLt; omega))]; exact hkind z
    have hr' : ∀ z : Fin m, τ.mem (KR N + z) = K.r z := by
      intro z; rw [hτ, State.setv_mem, hmem _ (Or.inl (by have := z.isLt; omega))]; exact hr z
    refine Ends.seqB (T₁ := 68 * m + 6) (by simp) (Ends.mono
      (inner_spec (P := P) (d := d) C τ ⟨j, hj⟩ hkind' hr' (by simp [τ, h0'])
        (by simp [τ, h1']) (by simp [τ, h3]) (by simp [τ])) le_rfl ?_)
    rintro τ' ⟨hm', hl', h6⟩
    have h0'' : τ'.loc 0 = N := by rw [hl' 0 (by omega) (by omega)]; simp [τ, h0']
    have h3'' : τ'.loc 3 = j := by rw [hl' 3 (by omega) (by omega)]; simp [τ, h3]
    obtain ⟨as, av, aa⟩ := (ld_ok (σ := τ') C 43 31 3 j h0'' h3'' hj (by omega) (by omega)
      (by omega)).2.2
    refine Ends.storeL as trivial aa (by simp) ?_
    have e6 : Expr.val τ' (v 6) = ((pos K ⟨j, hj⟩ : ℕ) : ℤ) := by simp [h6]
    rw [av, e6]
    simp only [State.setm_loc, State.setm_mem, Int.toNat_natCast]
    refine ⟨by simp [h3''], by simp, fun z hz3 hz4 hz6 => ?_, fun a ha => ?_, fun x hx => ?_⟩
    · simp [hz3, hl' z hz4 hz6, τ, hz6, hl z hz3 hz4 hz6]
    · simp only [State.setv_mem, State.setm_mem]
      rw [Function.update_of_ne (by omega), hm']
      simp only [τ, State.setv_mem]
      exact hmem a (by omega)
    · simp only [State.setv_mem, State.setm_mem]
      by_cases hxj : x.val = j
      · rw [show KOS N + x.val = 43 * N + 31 + j by omega, Function.update_self]
        simp [show x = ⟨j, hj⟩ from Fin.ext hxj]
      · rw [Function.update_of_ne (by omega), hm']
        simp only [τ, State.setv_mem]
        exact hpos x (by omega)
  · rintro σ' ⟨-, hl, hmem, hpos⟩
    exact ⟨hl, hmem, fun x => hpos x x.isLt⟩
end
section
variable {lim : Limits} {P : Program} {d N m R : ℕ} {K : Kernel (Fin m) ℤ}
theorem prefK_kind (K : Kernel (Fin m) ℤ) (ℓ : ℕ) (x : Fin m) :
    (prefK K ℓ).kind x = if K.kind x = .optional ∧ pos K x < ℓ then .token else K.kind x := rfl
def WInv (σ : State) (K : Kernel (Fin m) ℤ) (ℓ N : ℕ) (j : ℕ) (σ' : State) : Prop :=
  σ'.loc 3 = j ∧ (∀ z, z ≠ 3 → σ'.loc z = σ.loc z) ∧
    (∀ a, (a < KKIND2 N ∨ KKIND2 N + m ≤ a) → σ'.mem a = σ.mem a) ∧
    (∀ x : Fin m, x.val < j → σ'.mem (KKIND2 N + x) = kindCode ((prefK K ℓ).kind x))
theorem write_spec (C : Ctx lim N m) (σ : State) (ℓ : ℕ)
    (hkind : ∀ z : Fin m, σ.mem (KKIND N + z) = kindCode (K.kind z))
    (hpos : ∀ z : Fin m, σ.mem (KOS N + z) = pos K z)
    (h0 : σ.loc 0 = N) (h1 : σ.loc 1 = m) (h7 : σ.loc 7 = ℓ) :
    Ends lim P d writeLoop σ (48 * m + 6) (fun σ' =>
      (∀ z, z ≠ 3 → σ'.loc z = σ.loc z) ∧
      (∀ a, (a < KKIND2 N ∨ KKIND2 N + m ≤ a) → σ'.mem a = σ.mem a) ∧
      (∀ x : Fin m, σ'.mem (KKIND2 N + x) = kindCode ((prefK K ℓ).kind x))) := by
  have hw := C.hw
  have hm := C.hm
  have hsp := C.hsp
  have hKOS := KOS_eq N
  have hKK := KKIND_eq N
  have hK2 := KKIND2_eq N
  unfold writeLoop
  refine Ends.forL' 0 m 40 (WInv σ K ℓ N)
    (k_safe C 0 (by omega)) (by simp) (Nat.zero_le _) (by push_cast; omega) ?_ ?_ ?_
    (by simp [forOv]; omega) ?_
  · refine ⟨by simp, fun z h3 => by simp [h3], fun a _ => rfl, fun x hx => by omega⟩
  · rintro j σ' - hj ⟨h3, hl, -, -⟩
    refine ⟨h3, by simp, ?_⟩
    simp [hl 1 (by omega), h1]
  · rintro j σ' - hj ⟨h3, hl, hmem, hw2⟩
    have h0' : σ'.loc 0 = N := by rw [hl 0 (by omega), h0]
    have h7' : σ'.loc 7 = ℓ := by rw [hl 7 (by omega), h7]
    obtain ⟨ks, kv, -⟩ := ld_ok (σ := σ') C 28 16 3 j h0' h3 hj (by omega) (by omega) (by omega)
    obtain ⟨ps, pv, -⟩ := ld_ok (σ := σ') C 43 31 3 j h0' h3 hj (by omega) (by omega) (by omega)
    obtain ⟨-, -, as, av, aa⟩ := ld_ok (σ := σ') C 40 28 3 j h0' h3 hj (by omega) (by omega)
      (by omega)
    have ek : σ'.mem (28 * N + 16 + j) = kindCode (K.kind ⟨j, hj⟩) := by
      rw [hmem _ (Or.inl (by omega)), ← hkind ⟨j, hj⟩, hKK]
    have ep : σ'.mem (43 * N + 31 + j) = pos K ⟨j, hj⟩ := by
      rw [hmem _ (Or.inr (by omega)), ← hpos ⟨j, hj⟩, hKOS]
    have fin : ∀ c : ℤ, c = kindCode ((prefK K ℓ).kind ⟨j, hj⟩) →
        (σ'.setm (40 * N + 28 + j) c).loc 3 = j ∧
          WInv σ K ℓ N (j + 1) ((σ'.setm (40 * N + 28 + j) c).setv 3 (j + 1)) := by
      intro c hc
      refine ⟨by simp [h3], by simp, fun z hz => by simp [hz, hl z hz], fun a ha => ?_,
        fun x hx => ?_⟩
      · simp only [State.setv_mem, State.setm_mem]
        rw [Function.update_of_ne (by omega)]; exact hmem a ha
      · simp only [State.setv_mem, State.setm_mem]
        by_cases hxj : x.val = j
        · rw [show KKIND2 N + x.val = 40 * N + 28 + j by omega, Function.update_self, hc,
            show x = ⟨j, hj⟩ from Fin.ext hxj]
        · rw [Function.update_of_ne (by omega)]; exact hw2 x (by omega)
    refine Ends.iteL ⟨ks, k_safe C 2 (by omega)⟩ (by simp) ?_ ?_
    · intro hc
      simp only [Cond.Holds, kv, ek] at hc
      have hopt : K.kind ⟨j, hj⟩ = .optional := (kindCode_two _).1 (by simpa using hc)
      refine Ends.iteL ⟨ps, trivial⟩ (by simp) ?_ ?_
      · intro hlt
        simp only [Cond.Holds] at hlt; rw [pv, ep] at hlt; simp only [Expr.val, h7'] at hlt
        refine Ends.storeL as (k_safe C 1 (by omega)) aa (by simp) ?_
        rw [av]
        simp only [Int.toNat_natCast]
        exact fin _ (by rw [prefK_kind, if_pos ⟨hopt, by exact_mod_cast hlt⟩]; simp [kindCode])
      · intro hlt
        simp only [Cond.Holds] at hlt; rw [pv, ep] at hlt; simp only [Expr.val, h7'] at hlt
        refine Ends.storeL as (k_safe C 2 (by omega)) aa (by simp) ?_
        rw [av]
        simp only [Int.toNat_natCast]
        exact fin _ (by
          rw [prefK_kind, if_neg (fun h => hlt (by exact_mod_cast h.2)), hopt]; simp [kindCode])
    · intro hc
      simp only [Cond.Holds, kv, ek] at hc
      have hopt : ¬ K.kind ⟨j, hj⟩ = .optional := fun h => hc (by simp [h, kindCode])
      refine Ends.storeL as ks aa (by simp) ?_
      rw [av, kv, ek]
      simp only [Int.toNat_natCast]
      exact fin _ (by rw [prefK_kind, if_neg (fun h => hopt h.1)])
  · rintro σ' ⟨-, hl, hmem, hw2⟩
    exact ⟨hl, hmem, fun x => hw2 x x.isLt⟩
end
section
variable {lim : Limits} {P : Program} {d N m R : ℕ} {K : Kernel (Fin m) ℤ}
theorem nO_le (K : Kernel (Fin m) ℤ) : nO K ≤ m := by
  unfold nO; exact (Finset.card_filter_le _ _).trans (by simp)
theorem kopt_iff (K : Kernel (Fin m) ℤ) (R : ℤ) :
    KOptOK K R ↔ ∃ j, j < nO K / 2 + 1 ∧ KMandOK (prefK K (nO K - 2 * j)) R := by
  constructor
  · rintro ⟨ℓ, hℓ, ⟨r, hr⟩, h⟩
    refine ⟨r, by omega, ?_⟩
    rwa [show nO K - 2 * r = ℓ by omega]
  · rintro ⟨j, hj, h⟩
    exact ⟨nO K - 2 * j, by omega, ⟨j, by omega⟩, h⟩
def Im (mem0 : ℕ → ℤ) (K : Kernel (Fin m) ℤ) (N R : ℕ) (i : ℕ) (τ : State) : Prop :=
  τ.loc 0 = N ∧ τ.loc 1 = m ∧ τ.loc 2 = R ∧ τ.loc 7 = (nO K : ℤ) - 2 * i ∧
  (τ.loc 9 = 0 ∨ τ.loc 9 = 1) ∧
  (τ.loc 9 = 1 ↔ ∃ j, j < i ∧ KMandOK (prefK K (nO K - 2 * j)) R) ∧
  (∀ a, (a < KKIND2 N ∨ KKIND2 N + (4 * KM N + KMSZ N) ≤ a) → τ.mem a = mem0 a) ∧
  (∀ z : Fin m, τ.mem (KOS N + z) = pos K z)
theorem round_spec (hok : OkL lim N d 2) (hW : KWf N K R) (mem0 : ℕ → ℤ)
    (hA : KArrIs mem0 N (KKIND N) K) (hK : SpecKmand P) (i : ℕ) (hi : i < nO K / 2 + 1)
    (τ : State) (hτ : Im mem0 K N R i τ) :
    Ends lim P d roundS τ (48 * m + TKM N + 40) (Im mem0 K N R (i + 1)) := by
  have hmW := hW.1
  have C : Ctx lim N m := ctx_of hok hmW
  have hw := C.hw
  have hm := C.hm
  have hKOS := KOS_eq N
  have hKK := KKIND_eq N
  have hK2 := KKIND2_eq N
  have hKM := KMS_eq N
  have hKR := KR_eq N
  have hMK := KMARK_eq N
  have hKC := KC_eq N
  have hdep := hok.depth
  obtain ⟨h0, h1, h2, h7, h9a, h9b, hmem, hpos⟩ := hτ
  obtain ⟨body6, hp6, hspec6⟩ := hK
  have hnO := nO_le K
  set ℓ := nO K - 2 * i with hℓ
  have h7' : τ.loc 7 = ℓ := by rw [h7, hℓ]; push_cast [show 2 * i ≤ nO K by omega]; ring
  have hkind : ∀ z : Fin m, τ.mem (KKIND N + z) = kindCode (K.kind z) := by
    intro z; rw [hmem _ (Or.inl (by have := z.isLt; omega))]; exact (hA z).1
  unfold roundS
  refine Ends.seqB (T₁ := 48 * m + 6) (by omega)
    (Ends.mono (write_spec (P := P) (d := d) C τ ℓ hkind hpos h0 h1 h7') le_rfl ?_)
  rintro τ1 ⟨hl1, hmem1, hk1⟩
  have hargs : [v 0, v 1, v 2].map (·.val τ1) = [(N : ℤ), (m : ℤ), (R : ℤ)] := by
    simp [hl1 0 (by omega), hl1 1 (by omega), hl1 2 (by omega), h0, h1, h2]
  have hm1 : ∀ a, (a < KKIND2 N ∨ KKIND2 N + (4 * KM N + KMSZ N) ≤ a) → τ1.mem a = mem0 a := by
    intro a ha; rw [hmem1 a (by rcases ha with h | h <;> [left; right] <;> simp [KM] at * <;> omega)]
    exact hmem a ha
  have hKA : KArrIs τ1.mem N (KKIND2 N) (prefK K ℓ) := by
    intro x
    have hx := x.isLt
    obtain ⟨-, a2, a3, a4⟩ := hA x
    refine ⟨hk1 x, ?_, ?_, ?_⟩
    · rw [hm1 _ (Or.inl (by omega))]; exact a2
    · rw [hm1 _ (Or.inl (by omega))]; exact a3
    · rw [hm1 _ (Or.inl (by omega))]; exact a4
  have hok1 : OkL lim N (d + 1) 1 := ⟨hok.word, hok.space, by omega⟩
  refine Ends.callB (T₁ := TKM N) (fun e he => by simp at he; rcases he with rfl | rfl | rfl <;> trivial)
    hp6 (by omega) (by simp; omega) ?_
  rw [hargs]
  refine Ends.mono (hspec6 lim (d + 1) N m R (prefK K ℓ) τ1.mem hok1 hW hKA)
    le_rfl ?_
  rintro σ' ⟨hr01, hr1, hfr⟩
  have hfr' : ∀ a, (a < KMS N ∨ KMS N + KMSZ N ≤ a) → σ'.mem a = τ1.mem a := by
    intro a ha; apply hfr; simp [RKM]; omega
  set τ2 : State := ⟨Function.update τ1.loc 8 (σ'.loc 0), σ'.mem⟩ with hτ2
  have l2 : ∀ z, z ≠ 3 → z ≠ 8 → τ2.loc z = τ.loc z := by
    intro z h3 h8; simp [τ2, h8, hl1 z h3]
  have hfinal : ∀ (b : ℤ), (b = 0 ∨ b = 1) →
      (b = 1 ↔ ∃ j, j < i + 1 ∧ KMandOK (prefK K (nO K - 2 * j)) R) →
      Im mem0 K N R (i + 1) ((τ2.setv 9 b).setv 7 (τ.loc 7 - 2)) := by
    intro b hb hb'
    refine ⟨?_, ?_, ?_, ?_, ?_, hb', ?_, ?_⟩
    · simp [l2 0 (by omega) (by omega), h0]
    · simp [l2 1 (by omega) (by omega), h1]
    · simp [l2 2 (by omega) (by omega), h2]
    · simp [h7]; ring
    · simpa using hb
    · intro a ha
      simp only [State.setv_mem, τ2]
      rw [hfr' a (by rcases ha with h | h <;> [left; right] <;> simp [KM] at * <;> omega)]
      exact hm1 a ha
    · intro z
      have hz := z.isLt
      simp only [State.setv_mem, τ2]
      rw [hfr' _ (Or.inl (by omega)), hmem1 _ (Or.inr (by omega))]
      exact hpos z
  have hsub : (v 7 -' k 2).val τ2 = τ.loc 7 - 2 := by
    simp [τ2, hl1 7 (by omega)]
  have hsafe7 : ∀ τ' : State, τ'.loc 7 = τ.loc 7 → (v 7 -' k 2).Safe lim τ' := by
    intro τ' e; simp [e, abs_le, h7]; constructor <;> omega
  have hiff : KMandOK (prefK K ℓ) R ↔ σ'.loc 0 = 1 := hr1.symm
  refine Ends.iteB ⟨trivial, k_safe C 1 (by omega)⟩ (by simp <;> omega) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, τ2, Function.update_self] at hc
    refine Ends.setB (k_safe C 1 (by omega)) (by simp <;> omega) ?_
    refine Ends.setL (hsafe7 _ (by simp [τ2, hl1 7 (by omega)])) (by simp <;> omega) ?_
    have e : (v 7 -' k 2).val (τ2.setv 9 ((k 1).val τ2)) = τ.loc 7 - 2 := by
      simp [τ2, hl1 7 (by omega)]
    rw [e]
    refine hfinal 1 (Or.inr rfl) ⟨fun _ => ⟨i, by omega, hiff.2 (by exact_mod_cast hc)⟩,
      fun _ => rfl⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, τ2, Function.update_self] at hc
    refine Ends.skipB ?_
    refine Ends.setL (hsafe7 _ (by simp [τ2, hl1 7 (by omega)])) (by simp <;> omega) ?_
    have e9 : τ2.setv 9 (τ2.loc 9) = τ2 := by cases τ2; simp [State.setv]
    rw [hsub, ← e9]
    refine hfinal (τ2.loc 9) (by rw [l2 9 (by omega) (by omega)]; exact h9a) ?_
    rw [l2 9 (by omega) (by omega), h9b]
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ⟨j, hj, h⟩
      · exact absurd (hiff.1 h) (by exact_mod_cast hc)
end
theorem total_le (N m n : ℕ) (hm : m ≤ 3 * N + 3) (hn : n ≤ m / 2 + 1) :
    2 + (38 * m + 6) + (m * (68 * m + 28) + 6) + 2 + 2 +
      (n * (6 + (48 * m + TKM N + 40)) + 6) + 2 ≤ TKO N := by
  set X := N + 1 with hXd
  have hX : 1 ≤ X := by omega
  have hm' : m ≤ 3 * X := by omega
  have hn' : n ≤ 2 * X := by omega
  have e1 : m * (68 * m + 28) ≤ 3 * X * (204 * X + 28) := Nat.mul_le_mul hm' (by omega)
  have e2 : n * (6 + (48 * m + TKM N + 40)) ≤ 2 * X * (46 + 144 * X + TKM N) :=
    Nat.mul_le_mul hn' (by omega)
  have hT : TKM N = 2 ^ 40 * X ^ 6 := rfl
  have hO : TKO N = 2 ^ 44 * X ^ 7 := rfl
  have p1 : X ≤ X ^ 7 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have p2 : X ^ 2 ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have p0 : 1 ≤ X ^ 7 := Nat.one_le_pow _ _ hX
  have q1 : 3 * X * (204 * X + 28) = 612 * X ^ 2 + 84 * X := by ring
  have q2 : 2 * X * (46 + 144 * X + TKM N) = 92 * X + 288 * X ^ 2 + 2 ^ 41 * X ^ 7 := by
    rw [hT]; ring
  rw [hO]
  have : 2 ^ 44 * X ^ 7 = 8 * 2 ^ 41 * X ^ 7 := by ring
  omega
end PKO
open PKO in
theorem specKopt_ok (P : Program) (hb : ∀ p ∈ progKopt, P[p.1]? = some p.2)
    (hK : SpecKmand P) : SpecKopt P := by
  refine ⟨PKO.body, hb (5, PKO.body) (by simp [progKopt]), ?_⟩
  intro lim d N m R K mem hok hW hA
  have hmW := hW.1
  have C : Ctx lim N m := ctx_of hok hmW
  have hw := C.hw
  have hm := C.hm
  have hKOS := KOS_eq N
  have hKK := KKIND_eq N
  have hK2 := KKIND2_eq N
  have hKR := KR_eq N
  have hnO := nO_le K
  have htot := total_le N m (nO K / 2 + 1) hm (by omega)
  set σ0 : State := ⟨frame [(N : ℤ), m, R], mem⟩ with hσ0
  have h0 : σ0.loc 0 = N := rfl
  have h1 : σ0.loc 1 = m := rfl
  have h2 : σ0.loc 2 = R := rfl
  unfold PKO.body
  refine Ends.setB (k_safe C 0 (by omega)) (by simp; omega) ?_
  refine Ends.seqB (T₁ := 38 * m + 6) (by simp; omega)
    (Ends.mono (cnt_spec (P := P) (d := d) (K := K) C _ (fun x => (hA x).1) (by simp [h0])
      (by simp [h1]) (by simp)) le_rfl ?_)
  rintro σ2 ⟨hm2, hl2, h52⟩
  have hk2 : ∀ x : Fin m, σ2.mem (KKIND N + x) = kindCode (K.kind x) := by
    intro x; rw [hm2]; exact (hA x).1
  have hr2 : ∀ x : Fin m, σ2.mem (KR N + x) = K.r x := by
    intro x; rw [hm2]; exact (hA x).2.2.1
  refine Ends.seqB (T₁ := m * (68 * m + 28) + 6) (by simp; omega)
    (Ends.mono (pos_spec (P := P) (d := d) (K := K) C σ2 hk2 hr2
      (by rw [hl2 0 (by omega) (by omega)]; simp [h0])
      (by rw [hl2 1 (by omega) (by omega)]; simp [h1])) le_rfl ?_)
  rintro σ3 ⟨hl3, hm3, hp3⟩
  refine Ends.setB (k_safe C 0 (by omega)) (by simp; omega) ?_
  refine Ends.setB trivial (by simp; omega) ?_
  have l3 : ∀ z, z ≠ 3 → z ≠ 4 → z ≠ 5 → z ≠ 6 → σ3.loc z = σ0.loc z := by
    intro z a b c e
    rw [hl3 z a b e, hl2 z a c]; simp [c]
  have hmn : ∀ a, (a < KKIND2 N ∨ KKIND2 N + (4 * KM N + KMSZ N) ≤ a) → σ3.mem a = mem a := by
    intro a ha
    rw [hm3 a (by simp [KM] at ha; omega), hm2]; rfl
  refine Ends.whileB (I := Im mem K N R) (nO K / 2 + 1) (48 * m + TKM N + 40) ?_
    (by simp; omega) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [l3 0 (by omega) (by omega) (by omega) (by omega), h0]
    · simp [l3 1 (by omega) (by omega) (by omega) (by omega), h1]
    · simp [l3 2 (by omega) (by omega) (by omega) (by omega), h2]
    · have e5 : σ3.loc 5 = nO K := by rw [hl3 5 (by omega) (by omega) (by omega), h52]
      simp [e5]
    · simp
    · simp
    · intro a ha; simp only [State.setv_mem]; exact hmn a ha
    · intro z; simp only [State.setv_mem]; exact hp3 z
  · intro i τ hi hτ
    have h7 := hτ.2.2.2.1
    refine ⟨⟨k_safe C 0 (by omega), trivial, ?_⟩, ?_, round_spec hok hW mem hA hK i hi τ hτ⟩
    · simp [h7, abs_le]; constructor <;> omega
    · simp [h7]; omega
  · intro τ hτ
    obtain ⟨-, -, -, h7, h9a, h9b, hmτ, -⟩ := hτ
    refine ⟨⟨k_safe C 0 (by omega), trivial, ?_⟩, ?_, ?_⟩
    · simp [h7, abs_le]; constructor <;> omega
    · simp [h7]; omega
    · refine Ends.setL trivial (by simp; omega) ?_
      refine ⟨by simpa using h9a, ?_, ?_⟩
      · simp only [State.setv_loc, Expr.val, Function.update_self]
        rw [h9b, kopt_iff]
      · intro a ha
        simp only [List.mem_singleton, forall_eq, RKO] at ha
        exact hmτ a (by simp [KM] at ha ⊢; omega)
end WSR


