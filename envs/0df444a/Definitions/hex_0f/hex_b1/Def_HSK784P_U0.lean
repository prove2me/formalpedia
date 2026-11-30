-- Prove2me | Definitions.hex_0f.hex_b1.Def_HSK784P_U0
-- name    : HSK784P_U0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:49:31.771431+00:00
-- url     : https://prove2.me/theorems/0fb1b685-0455-5897-ab86-d09f1454334d
-- title:
--   d-Hitting Set element kernel: proof library unit U0
-- statement:
--   Library unit `HSK784P_U0` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_a7.hex_8b.Def_HSK784_U0

section
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM
def Bnd (V : ℕ) (s : St) : Prop := ∀ a, s.mem a ≤ V
def uc (V J : ℕ) : ℕ := 6 * V.size + J + 1
theorem sz {a V : ℕ} (h : a ≤ V) : a.size ≤ V.size := Nat.size_le_size h
theorem jc_le {J V : ℕ} {s : St} {x y : ℕ} (hB : Bnd V s) (hx : x ≤ V) (hy : y ≤ V) :
    jc J s x y ≤ uc V J := by
  unfold jc uc
  have := sz hx; have := sz hy; have := sz (hB x); have := sz (hB y)
  omega
theorem jc0_le {J V : ℕ} {s : St} (hB : Bnd V s) : jc J s 0 0 ≤ uc V J :=
  jc_le hB (Nat.zero_le _) (Nat.zero_le _)
def okI (V : ℕ) (s : St) : Instr → Prop
  | .const d c => d ≤ V ∧ c ≤ V
  | .add d a b => d ≤ V ∧ a ≤ V ∧ b ≤ V ∧ s.mem a + s.mem b ≤ V
  | .monus d a b => d ≤ V ∧ a ≤ V ∧ b ≤ V
  | .load d a => d ≤ V ∧ a ≤ V
  | .store a b => a ≤ V ∧ b ≤ V
  | .coin d => d ≤ V ∧ 1 ≤ V
  | .jle _ _ _ => False
  | .halt => False
theorem upd_bnd {V : ℕ} {m : ℕ → ℕ} (h : ∀ a, m a ≤ V) (d v : ℕ) (hv : v ≤ V) :
    ∀ a, Function.update m d v a ≤ V := by
  intro a; rw [Function.update_apply]; split_ifs <;> simp_all
theorem exec_ok (τ : ℕ → Bool) (J V : ℕ) (s : St) (i : Instr) (hB : Bnd V s) (h : okI V s i) :
    Exec τ J (.op i) s (exec1 τ s i).1 (uc V J) ∧ Bnd V (exec1 τ s i).1 := by
  cases i with
  | const d c =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨Exec.mono (Exec.op s trivial) ?_, upd_bnd hB d c h2⟩
    simp only [exec1, uc]; have := sz h1; have := sz h2; omega
  | add d a b =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨Exec.mono (Exec.op s trivial) ?_, upd_bnd hB d _ h4⟩
    simp only [exec1, uc]
    have := sz h1; have := sz h2; have := sz h3; have := sz h4; have := sz (hB a); have := sz (hB b)
    omega
  | monus d a b =>
    obtain ⟨h1, h2, h3⟩ := h
    have h4 : s.mem a - s.mem b ≤ V := le_trans (Nat.sub_le _ _) (hB a)
    refine ⟨Exec.mono (Exec.op s trivial) ?_, upd_bnd hB d _ h4⟩
    simp only [exec1, uc]
    have := sz h1; have := sz h2; have := sz h3; have := sz h4; have := sz (hB a); have := sz (hB b)
    omega
  | load d a =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨Exec.mono (Exec.op s trivial) ?_, upd_bnd hB d _ (hB _)⟩
    simp only [exec1, uc]
    have := sz h1; have := sz h2; have := sz (hB a); have := sz (hB (s.mem a))
    omega
  | store a b =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨Exec.mono (Exec.op s trivial) ?_, upd_bnd hB _ _ (hB b)⟩
    simp only [exec1, uc]
    have := sz h1; have := sz h2; have := sz (hB a); have := sz (hB b)
    omega
  | coin d =>
    obtain ⟨h1, h2⟩ := h
    have h4 : (τ s.cur).toNat ≤ V := le_trans (Bool.toNat_le _) h2
    refine ⟨Exec.mono (Exec.op s trivial) ?_, upd_bnd hB d _ h4⟩
    simp only [exec1, uc]
    have := sz h1; have := sz h4
    omega
  | jle => exact h.elim
  | halt => exact h.elim
def runL (τ : ℕ → Bool) : St → List Instr → St
  | s, [] => s
  | s, i :: is => runL τ (exec1 τ s i).1 is
def okL (V : ℕ) (τ : ℕ → Bool) : St → List Instr → Prop
  | _, [] => True
  | s, i :: is => okI V s i ∧ okL V τ (exec1 τ s i).1 is
def blk (is : List Instr) : Cmd := Cmd.seqs (is.map Cmd.op)
theorem exec_blk (τ : ℕ → Bool) (J V : ℕ) :
    ∀ (is : List Instr) (s : St), Bnd V s → okL V τ s is →
      Exec τ J (blk is) s (runL τ s is) (is.length * uc V J) ∧ Bnd V (runL τ s is)
  | [], s, hB, _ => ⟨by simp only [blk, runL, List.map_nil, List.length_nil, zero_mul]; exact Exec.skip s, hB⟩
  | i :: is, s, hB, ⟨h1, h2⟩ => by
    obtain ⟨e1, b1⟩ := exec_ok τ J V s i hB h1
    obtain ⟨e2, b2⟩ := exec_blk τ J V is _ b1 h2
    refine ⟨Exec.mono (Exec.seq e1 e2) ?_, b2⟩
    simp only [List.length_cons]; rw [Nat.succ_mul]; omega
theorem straight_of_okI {V : ℕ} {s : St} {i : Instr} (h : okI V s i) : Straight i := by
  cases i <;> simp_all [okI, Straight]
theorem blk_wf (is : List Instr) (h : ∀ i ∈ is, Straight i) : (blk is).WF := by
  induction is with
  | nil => trivial
  | cons i is ih => exact ⟨h i (by simp), ih (fun j hj => h j (by simp [hj]))⟩
@[simp] theorem e_const (τ : ℕ → Bool) (s : St) (d c : ℕ) :
    (exec1 τ s (.const d c)).1 = ⟨Function.update s.mem d c, s.cur⟩ := rfl
@[simp] theorem e_add (τ : ℕ → Bool) (s : St) (d a b : ℕ) :
    (exec1 τ s (.add d a b)).1 = ⟨Function.update s.mem d (s.mem a + s.mem b), s.cur⟩ := rfl
@[simp] theorem e_monus (τ : ℕ → Bool) (s : St) (d a b : ℕ) :
    (exec1 τ s (.monus d a b)).1 = ⟨Function.update s.mem d (s.mem a - s.mem b), s.cur⟩ := rfl
@[simp] theorem e_load (τ : ℕ → Bool) (s : St) (d a : ℕ) :
    (exec1 τ s (.load d a)).1 = ⟨Function.update s.mem d (s.mem (s.mem a)), s.cur⟩ := rfl
@[simp] theorem e_store (τ : ℕ → Bool) (s : St) (a b : ℕ) :
    (exec1 τ s (.store a b)).1 = ⟨Function.update s.mem (s.mem a) (s.mem b), s.cur⟩ := rfl
@[simp] theorem e_coin (τ : ℕ → Bool) (s : St) (d : ℕ) :
    (exec1 τ s (.coin d)).1 = ⟨Function.update s.mem d (τ s.cur).toNat, s.cur + 1⟩ := rfl
@[simp] theorem runL_nil (τ : ℕ → Bool) (s : St) : runL τ s [] = s := rfl
@[simp] theorem runL_cons (τ : ℕ → Bool) (s : St) (i : Instr) (is : List Instr) :
    runL τ s (i :: is) = runL τ (exec1 τ s i).1 is := rfl
@[simp] theorem okL_nil (V : ℕ) (τ : ℕ → Bool) (s : St) : okL V τ s [] = True := rfl
@[simp] theorem okL_cons (V : ℕ) (τ : ℕ → Bool) (s : St) (i : Instr) (is : List Instr) :
    okL V τ s (i :: is) = (okI V s i ∧ okL V τ (exec1 τ s i).1 is) := rfl
theorem loop_rule {τ : ℕ → Bool} {J : ℕ} (x y : ℕ) (body : Cmd) (n B U : ℕ)
    (Inv : ℕ → St → Prop)
    (hstep : ∀ i s, i < n → Inv i s → ¬ s.mem x ≤ s.mem y ∧ jc J s x y ≤ U ∧
        ∃ t k, Exec τ J body s t k ∧ k ≤ B ∧ Inv (i + 1) t ∧ jc J t 0 0 ≤ U)
    (hend : ∀ s, Inv n s → s.mem x ≤ s.mem y ∧ jc J s x y ≤ U) :
    ∀ s, Inv 0 s → ∃ t k, Exec τ J (.loop x y body) s t k ∧ Inv n t ∧
      k ≤ n * (B + 2 * U) + U := by
  suffices h : ∀ j, j ≤ n → ∀ s, Inv (n - j) s → ∃ t k, Exec τ J (.loop x y body) s t k ∧
      Inv n t ∧ k ≤ j * (B + 2 * U) + U by
    intro s hs; exact h n le_rfl s (by simpa using hs)
  intro j
  induction j with
  | zero =>
    intro _ s hs
    have hs' : Inv n s := by simpa using hs
    obtain ⟨h1, h2⟩ := hend s hs'
    exact ⟨s, _, Exec.loopE h1, hs', by simpa using h2⟩
  | succ j ih =>
    intro hj s hs
    obtain ⟨hc, hjc, t, k, hex, hk, hinv, hjt⟩ := hstep (n - (j + 1)) s (by omega) hs
    have e : n - (j + 1) + 1 = n - j := by omega
    rw [e] at hinv
    obtain ⟨t', k', hex', hinv', hk'⟩ := ih (by omega) t hinv
    refine ⟨t', _, Exec.loopI hc hex hex', hinv', ?_⟩
    rw [Nat.succ_mul]; omega
theorem ite_T {τ : ℕ → Bool} {J : ℕ} {x y : ℕ} {a b : Cmd} {s t : St} {k : ℕ}
    (hc : s.mem x ≤ s.mem y) (h : Exec τ J a s t k) :
    Exec τ J (.ite x y a b) s t (jc J s x y + k) := Exec.iteT hc h
theorem ite_F {τ : ℕ → Bool} {J : ℕ} {x y : ℕ} {a b : Cmd} {s t : St} {k : ℕ}
    (hc : ¬ s.mem x ≤ s.mem y) (h : Exec τ J b s t k) :
    Exec τ J (.ite x y a b) s t (jc J s x y + k + jc J t 0 0) := Exec.iteF hc h
theorem seqs_cons' {τ : ℕ → Bool} {J : ℕ} {c : Cmd} {cs : List Cmd} {s m t : St} {u v : ℕ}
    (ha : Exec τ J c s m u) (hb : Exec τ J (Cmd.seqs cs) m t v) :
    Exec τ J (Cmd.seqs (c :: cs)) s t (u + v) := Exec.seq ha hb
theorem seqs_nil' {τ : ℕ → Bool} {J : ℕ} (s : St) : Exec τ J (Cmd.seqs []) s s 0 := Exec.skip s
theorem wf_seqs {cs : List Cmd} (h : ∀ c ∈ cs, c.WF) : (Cmd.seqs cs).WF := by
  induction cs with
  | nil => trivial
  | cons c cs ih => exact ⟨h c (by simp), ih (fun c' hc' => h c' (by simp [hc']))⟩
theorem rep_add (τ : ℕ → Bool) (J V a b : ℕ) (hab : a ≠ b) (ha : a ≤ V) (hb : b ≤ V) :
    ∀ (n : ℕ) (s : St), Bnd V s → s.mem a + n * s.mem b ≤ V →
      Exec τ J (Cmd.seqs (List.replicate n (Cmd.op (.add a a b)))) s
        ⟨Function.update s.mem a (s.mem a + n * s.mem b), s.cur⟩ (n * uc V J) ∧
      Bnd V ⟨Function.update s.mem a (s.mem a + n * s.mem b), s.cur⟩
  | 0, s, hB, _ => by
    refine ⟨?_, ?_⟩
    · have : (⟨Function.update s.mem a (s.mem a + 0 * s.mem b), s.cur⟩ : St) = s := by
        cases s; simp
      rw [this, zero_mul]; exact Exec.skip s
    · intro x; show Function.update s.mem a _ x ≤ V; rw [Function.update_apply]; split_ifs <;> simp_all; exact hB x
  | n + 1, s, hB, hV => by
    have h1 : okI V s (.add a a b) := ⟨ha, ha, hb, by nlinarith⟩
    obtain ⟨e1, b1⟩ := exec_ok τ J V s _ hB h1
    have hm : (exec1 τ s (.add a a b)).1.mem b = s.mem b := by
      simp [Ne.symm hab]
    have hma : (exec1 τ s (.add a a b)).1.mem a = s.mem a + s.mem b := by simp
    obtain ⟨e2, b2⟩ := rep_add τ J V a b hab ha hb n _ b1 (by rw [hm, hma]; nlinarith)
    rw [hm, hma] at e2 b2
    have : (⟨Function.update (exec1 τ s (.add a a b)).1.mem a (s.mem a + s.mem b + n * s.mem b),
        (exec1 τ s (.add a a b)).1.cur⟩ : St) =
        ⟨Function.update s.mem a (s.mem a + (n + 1) * s.mem b), s.cur⟩ := by
      simp only [e_add, Function.update_idem]; congr 2; ring
    rw [this] at e2 b2
    refine ⟨Exec.mono (Exec.seq e1 e2) ?_, b2⟩
    rw [Nat.succ_mul]; omega
theorem rep_add_wf (n a b : ℕ) : (Cmd.seqs (List.replicate n (Cmd.op (.add a a b)))).WF := by
  apply wf_seqs; intro c hc; rw [List.eq_of_mem_replicate hc]; trivial
end HSK.RAM.Prep

end

section
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM
def bootC (d : ℕ) : Cmd :=
  .seq (.op (.const 0 0))
    (.ite 1 0 (.op (.const 0 40))
      (.seq (.op (.add 0 1 1)) (Cmd.seqs (List.replicate (d + 38) (.op (.add 0 0 1))))))
def saveL : List Instr :=
  [.store 0 1, .const 1 1, .add 0 0 1, .store 0 2, .add 0 0 1, .store 0 3, .add 0 0 1,
    .store 0 4, .add 0 0 1, .store 0 5, .add 0 0 1, .store 0 6, .const 2 5, .monus 2 0 2,
    .const 0 0, .const 3 7, .const 4 6, .add 4 4 2, .add 5 2 0]
def copyL : List Instr := [.load 6 3, .store 4 6, .add 3 3 1, .add 4 4 1]
def copyC : Cmd := .seq (blk saveL) (.loop 5 3 (blk copyL))
def mulC (dst a b ctr : ℕ) : Cmd :=
  .seq (blk [.const dst 0, .const ctr 0]) (.loop b ctr (blk [.add dst dst a, .add ctr ctr 1]))
def comp1L : List Instr :=
  [.add 10 2 1, .load 9 10, .add 11 9 1, .add 11 11 1, .add 14 11 1, .const 12 1, .const 13 0]
def comp2L : List Instr :=
  [.add 15 13 13, .add 15 15 1, .add 15 15 1, .add 15 15 1, .add 15 15 1]
def compC (d : ℕ) : Cmd := Cmd.seqs
  [blk [.load 7 2],
   .ite 7 0 (.op (.const 8 3))
     (.seq (.op (.add 8 7 7)) (Cmd.seqs (List.replicate (d + 2) (.op (.add 8 8 7))))),
   blk comp1L,
   .loop 14 12 (blk [.add 12 12 12, .add 13 13 1]),
   blk comp2L,
   mulC 16 8 15 17,
   mulC 18 16 15 17]
def coin0L (Rtot : ℕ) : List Instr := [.add 19 2 2, .const 20 Rtot, .add 19 19 20, .add 21 19 0, .const 17 0]
def coinL : List Instr := [.store 19 1, .add 19 19 1, .coin 22, .store 19 22, .add 19 19 1, .add 17 17 1]
def coinC (Rtot : ℕ) : Cmd := Cmd.seqs [blk (coin0L Rtot), .loop 18 17 (blk coinL), blk [.add 19 19 1]]
def sizeL : List Instr := [.store 29 28, .add 28 28 28, .add 29 29 1, .add 29 29 1]
def desc1L : List Instr := [.monus 29 29 1, .monus 29 29 1, .load 33 29]
def desc2L : List Instr := [.monus 34 29 1, .store 34 1]
def descC : Cmd := Cmd.seqs
  [blk desc1L, .ite 33 32 (blk [.monus 32 32 33, .store 29 1]) (blk [.store 29 0]), blk desc2L]
def elem1L : List Instr := [.load 26 25, .add 27 26 1, .const 28 1, .add 29 19 1, .add 30 19 1]
def elem2L : List Instr := [.add 31 29 0, .add 32 26 0]
def elem3L : List Instr := [.add 19 31 0, .add 25 25 1, .add 23 23 1]
def elemC : Cmd := Cmd.seqs
  [blk elem1L, .loop 27 28 (blk sizeL), blk elem2L, .loop 29 30 descC, blk elem3L]
def list0L : List Instr := [.const 23 0, .monus 24 8 1, .add 25 2 0]
def listC : Cmd := .seq (blk list0L) (.loop 24 23 elemC)
def finL : List Instr := [.add 3 19 1, .monus 2 19 21, .add 1 21 0]
def prepC (d Rtot : ℕ) : Cmd :=
  Cmd.seqs [bootC d, copyC, compC d, coinC Rtot, listC, blk finL]
theorem blk_wf' (is : List Instr) (h : ∀ i ∈ is, Straight i := by decide) : (blk is).WF :=
  blk_wf is h
instance : DecidablePred Straight := fun i => by
  cases i <;> simp only [Straight] <;> infer_instance
theorem prepC_wf (d Rtot : ℕ) : (prepC d Rtot).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨trivial, trivial, trivial, rep_add_wf _ _ _⟩
  · exact ⟨blk_wf' _, blk_wf' _⟩
  · exact ⟨blk_wf' _, ⟨trivial, trivial, rep_add_wf _ _ _⟩, blk_wf' _, blk_wf' _, blk_wf' _,
      ⟨blk_wf' _, blk_wf' _⟩, ⟨blk_wf' _, blk_wf' _⟩, trivial⟩
  · exact ⟨blk_wf _ (by intro i hi; simp [coin0L] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> trivial),
      blk_wf' _, blk_wf' _, trivial⟩
  · exact ⟨blk_wf' _, blk_wf' _, blk_wf' _, blk_wf' _, ⟨blk_wf' _, ⟨blk_wf' _, blk_wf' _⟩,
      blk_wf' _, trivial⟩, blk_wf' _, trivial⟩
  · exact blk_wf' _
end HSK.RAM.Prep

end

section
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM
theorem boot_ok (τ : ℕ → Bool) (J V d B0 : ℕ) (c : List ℕ)
    (hB0 : B0 = if c.getD 1 0 = 0 then 40 else (d + 40) * c.getD 1 0) (hV : B0 + 64 ≤ V)
    (hBnd : Bnd V ⟨memOf c, 0⟩) :
    Exec τ J (bootC d) ⟨memOf c, 0⟩ ⟨Function.update (memOf c) 0 B0, 0⟩ ((d + 42) * uc V J) := by
  obtain ⟨e1, b1⟩ := exec_ok τ J V ⟨memOf c, 0⟩ (.const 0 0) hBnd ⟨by omega, by omega⟩
  simp only [e_const] at e1 b1
  have hm1 : memOf c 1 = c.getD 1 0 := rfl
  by_cases hm : c.getD 1 0 = 0
  · rw [if_pos hm] at hB0
    obtain ⟨e2, b2⟩ := exec_ok τ J V ⟨Function.update (memOf c) 0 0, 0⟩ (.const 0 40) b1
      ⟨by omega, by omega⟩
    simp only [e_const, Function.update_idem] at e2
    have hc : (⟨Function.update (memOf c) 0 0, 0⟩ : St).mem 1 ≤
        (⟨Function.update (memOf c) 0 0, 0⟩ : St).mem 0 := by
      show Function.update (memOf c) 0 0 1 ≤ Function.update (memOf c) 0 0 0
      rw [Function.update_of_ne (by decide), Function.update_self, hm1, hm]
    have hj := jc_le (J := J) b1 (x := 1) (y := 0) (by omega) (by omega)
    rw [hB0]
    refine Exec.mono (Exec.seq e1 (ite_T hc e2)) ?_
    nlinarith
  · rw [if_neg hm] at hB0
    have hV2 : c.getD 1 0 + c.getD 1 0 ≤ V := by nlinarith
    obtain ⟨e2, b2⟩ := exec_ok τ J V ⟨Function.update (memOf c) 0 0, 0⟩ (.add 0 1 1) b1
      ⟨by omega, by omega, by omega, by
        show Function.update (memOf c) 0 0 1 + Function.update (memOf c) 0 0 1 ≤ V
        rw [Function.update_of_ne (by decide), hm1]; exact hV2⟩
    simp only [e_add, Function.update_idem] at e2 b2
    have h11 : Function.update (memOf c) 0 0 1 = c.getD 1 0 := by
      rw [Function.update_of_ne (by decide), hm1]
    rw [h11] at e2 b2
    obtain ⟨e3, b3⟩ := rep_add τ J V 0 1 (by omega) (by omega) (by omega) (d + 38)
      ⟨Function.update (memOf c) 0 (c.getD 1 0 + c.getD 1 0), 0⟩ b2
      (by
        show Function.update (memOf c) 0 (c.getD 1 0 + c.getD 1 0) 0 + (d + 38) *
          Function.update (memOf c) 0 (c.getD 1 0 + c.getD 1 0) 1 ≤ V
        rw [Function.update_self, Function.update_of_ne (by decide), hm1]; nlinarith)
    have hst : (⟨Function.update (⟨Function.update (memOf c) 0 (c.getD 1 0 + c.getD 1 0), 0⟩ : St).mem
        0 ((⟨Function.update (memOf c) 0 (c.getD 1 0 + c.getD 1 0), 0⟩ : St).mem 0 + (d + 38) *
        (⟨Function.update (memOf c) 0 (c.getD 1 0 + c.getD 1 0), 0⟩ : St).mem 1),
        (⟨Function.update (memOf c) 0 (c.getD 1 0 + c.getD 1 0), 0⟩ : St).cur⟩ : St) =
        ⟨Function.update (memOf c) 0 B0, 0⟩ := by
      simp only [Function.update_idem, Function.update_self]
      rw [Function.update_of_ne (by omega), hm1, hB0]; congr 2; ring
    rw [hst] at e3
    have hc : ¬ (⟨Function.update (memOf c) 0 0, 0⟩ : St).mem 1 ≤
        (⟨Function.update (memOf c) 0 0, 0⟩ : St).mem 0 := by
      show ¬ Function.update (memOf c) 0 0 1 ≤ Function.update (memOf c) 0 0 0
      rw [Function.update_of_ne (by decide), Function.update_self, hm1]; omega
    have hj := jc_le (J := J) b1 (x := 1) (y := 0) (by omega) (by omega)
    have hj2 := jc0_le (J := J) (s := ⟨Function.update (memOf c) 0 B0, 0⟩) (V := V)
      (by rw [← hst]; exact b3)
    refine Exec.mono (Exec.seq e1 (ite_F hc (Exec.seq e2 e3))) ?_
    nlinarith
theorem upd_same' {f : ℕ → ℕ} {a b v : ℕ} (h : a = b) : Function.update f b v a = v := by
  subst h; exact Function.update_self _ _ _
def CopyInv (V B0 : ℕ) (c : List ℕ) (i : ℕ) (s : St) : Prop :=
  s.cur = 0 ∧ Bnd V s ∧ s.mem 0 = 0 ∧ s.mem 1 = 1 ∧ s.mem 2 = B0 ∧ s.mem 3 = 7 + i ∧
    s.mem 4 = B0 + 6 + i ∧ s.mem 5 = B0 ∧
    (∀ j, j < 6 + i → s.mem (B0 + j) = c.getD (j + 1) 0) ∧
    (∀ a, 7 ≤ a → a < B0 → s.mem a = c.getD a 0) ∧
    (∀ a, B0 + 6 + i ≤ a → s.mem a = 0)
theorem save_ok (τ : ℕ → Bool) (J V B0 : ℕ) (c : List ℕ) (h40 : 40 ≤ B0) (hc : c.length ≤ B0)
    (hV : 2 * B0 + 64 ≤ V) (hBnd : Bnd V ⟨Function.update (memOf c) 0 B0, 0⟩) :
    Exec τ J (blk saveL) ⟨Function.update (memOf c) 0 B0, 0⟩
        (runL τ ⟨Function.update (memOf c) 0 B0, 0⟩ saveL) (19 * uc V J) ∧
      CopyInv V B0 c 0 (runL τ ⟨Function.update (memOf c) 0 B0, 0⟩ saveL) := by
  have hok : okL V τ ⟨Function.update (memOf c) 0 B0, 0⟩ saveL := by
    simp (disch := omega) only [saveL, okL_cons, okL_nil, okI, e_add, e_store, e_const, e_monus,
      Function.update_of_ne, Function.update_self]
    and_intros <;> first | omega | trivial
  obtain ⟨e, b⟩ := exec_blk τ J V saveL _ hBnd hok
  refine ⟨e, ?_⟩
  have hz : ∀ a, c.length ≤ a → memOf c a = 0 := fun a ha => List.getD_eq_default _ _ ha
  have hm : ∀ a, memOf c a = c.getD a 0 := fun _ => rfl
  refine ⟨rfl, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp (disch := omega) only [saveL, runL_cons, runL_nil, e_add, e_store, e_const,
      e_monus, Function.update_of_ne, Function.update_self]; done)
  all_goals try (simp (disch := omega) only [saveL, runL_cons, runL_nil, e_add, e_store, e_const,
      e_monus, Function.update_of_ne, Function.update_self]; omega)
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (disch := omega) only [saveL, runL_cons, runL_nil, e_add, e_store, e_const,
        e_monus, Function.update_of_ne, upd_same']
      rfl
  · intro a ha1 ha2
    simp (disch := omega) only [saveL, runL_cons, runL_nil, e_add, e_store, e_const,
      e_monus, Function.update_of_ne, Function.update_self]
    rfl
  · intro a ha
    simp (disch := omega) only [saveL, runL_cons, runL_nil, e_add, e_store, e_const,
      e_monus, Function.update_of_ne, Function.update_self]
    exact hz a (by omega)
theorem copy_step (τ : ℕ → Bool) (J V B0 : ℕ) (c : List ℕ) (hV : 2 * B0 + 64 ≤ V) (i : ℕ)
    (hi : i < B0 - 7) (s : St) (hs : CopyInv V B0 c i s) :
    Exec τ J (blk copyL) s (runL τ s copyL) (4 * uc V J) ∧
      CopyInv V B0 c (i + 1) (runL τ s copyL) := by
  obtain ⟨hcur, hB, h0, h1, h2, h3, h4, h5, harr, hmid, hz⟩ := hs
  have hok : okL V τ s copyL := by
    simp (disch := omega) only [copyL, okL_cons, okL_nil, okI, e_add, e_store, e_load,
      Function.update_of_ne, upd_same', h3, h4, h1]
    and_intros <;> first | omega | trivial
  obtain ⟨e, b⟩ := exec_blk τ J V copyL s hB hok
  refine ⟨e, ?_⟩
  refine ⟨by simp [copyL, hcur], b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp (disch := omega) only [copyL, runL_cons, runL_nil, e_add, e_store, e_load,
      Function.update_of_ne, upd_same', h0, h1, h2, h3, h4, h5]; (try omega); done)
  · intro j hj
    by_cases hj' : j = 6 + i
    · subst hj'
      simp (disch := omega) only [copyL, runL_cons, runL_nil, e_add, e_store, e_load,
        Function.update_of_ne, upd_same', h3, h4]
      rw [hmid _ (by omega) (by omega), show 6 + i + 1 = 7 + i by omega]
    · simp (disch := omega) only [copyL, runL_cons, runL_nil, e_add, e_store, e_load,
        Function.update_of_ne, upd_same', h3, h4]
      exact harr j (by omega)
  · intro a ha1 ha2
    simp (disch := omega) only [copyL, runL_cons, runL_nil, e_add, e_store, e_load,
      Function.update_of_ne, upd_same', h3, h4]
    exact hmid a ha1 ha2
  · intro a ha
    simp (disch := omega) only [copyL, runL_cons, runL_nil, e_add, e_store, e_load,
      Function.update_of_ne, upd_same', h3, h4]
    exact hz a (by omega)
theorem copy_ok (τ : ℕ → Bool) (J V B0 : ℕ) (c : List ℕ) (h40 : 40 ≤ B0) (hc : c.length ≤ B0)
    (hV : 2 * B0 + 64 ≤ V) (hBnd : Bnd V ⟨Function.update (memOf c) 0 B0, 0⟩) :
    ∃ t k, Exec τ J copyC ⟨Function.update (memOf c) 0 B0, 0⟩ t k ∧
      k ≤ (6 * B0 + 20) * uc V J ∧ CopyInv V B0 c (B0 - 7) t := by
  obtain ⟨e1, h1⟩ := save_ok τ J V B0 c h40 hc hV hBnd
  obtain ⟨t, k, e2, h2, hk⟩ := loop_rule (τ := τ) (J := J) 5 3 (blk copyL) (B0 - 7) (4 * uc V J)
    (uc V J) (CopyInv V B0 c)
    (fun i s hi hs => by
      obtain ⟨e, h⟩ := copy_step τ J V B0 c hV i hi s hs
      obtain ⟨_, hB, _, _, _, h3, _, h5, _⟩ := hs
      refine ⟨by rw [h3, h5]; omega, jc_le hB (by omega) (by omega), _, _, e, le_rfl, h,
        jc0_le h.2.1⟩)
    (fun s hs => by
      obtain ⟨_, hB, _, _, _, h3, _, h5, _⟩ := hs
      exact ⟨by rw [h3, h5]; omega, jc_le hB (by omega) (by omega)⟩) _ h1
  refine ⟨t, _, Exec.seq e1 e2, ?_, h2⟩
  have : (B0 - 7) * (4 * uc V J + 2 * uc V J) ≤ B0 * (6 * uc V J) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith
end HSK.RAM.Prep

end

section
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM
def Frm (S : ℕ → Prop) (s t : St) : Prop := ∀ x, ¬ S x → t.mem x = s.mem x
theorem mul_ok (τ : ℕ → Bool) (J V dst a b ctr : ℕ) (s : St) (hB : Bnd V s)
    (hd : dst ≤ V) (ha : a ≤ V) (hb : b ≤ V) (hc : ctr ≤ V) (h1 : s.mem 1 = 1)
    (hda : dst ≠ a) (hdb : dst ≠ b) (hdc : dst ≠ ctr) (hca : ctr ≠ a) (hcb : ctr ≠ b)
    (hd1 : dst ≠ 1) (hc1 : ctr ≠ 1)
    (hV : s.mem b * s.mem a + s.mem b + 1 ≤ V) :
    ∃ t k, Exec τ J (mulC dst a b ctr) s t k ∧ k ≤ (4 * s.mem b + 3) * uc V J ∧
      t.cur = s.cur ∧ Bnd V t ∧ t.mem dst = s.mem a * s.mem b ∧ t.mem ctr = s.mem b ∧
      Frm (fun x => x = dst ∨ x = ctr) s t := by
  obtain ⟨e1, b1⟩ := exec_blk τ J V [.const dst 0, .const ctr 0] s hB
    (by simp only [okL_cons, okL_nil, okI]; and_intros <;> first | omega | trivial)
  set s1 := runL τ s [.const dst 0, .const ctr 0] with hs1
  have h1f : ∀ x, x ≠ dst → x ≠ ctr → s1.mem x = s.mem x := by
    intro x h1 h2
    simp (disch := omega) only [hs1, runL_cons, runL_nil, e_const, Function.update_of_ne]
  have h1d : s1.mem dst = 0 := by
    simp (disch := omega) only [hs1, runL_cons, runL_nil, e_const, Function.update_of_ne,
      upd_same']
  have h1c : s1.mem ctr = 0 := by
    simp (disch := omega) only [hs1, runL_cons, runL_nil, e_const, Function.update_of_ne,
      upd_same']
  have h1cur : s1.cur = s.cur := by simp [hs1]
  obtain ⟨t, k, e2, ⟨h2cur, hB2, h2d, h2c, h2f⟩, hk⟩ :=
    loop_rule (τ := τ) (J := J) b ctr (blk [.add dst dst a, .add ctr ctr 1]) (s.mem b)
      (2 * uc V J) (uc V J)
      (fun i t => t.cur = s.cur ∧ Bnd V t ∧ t.mem dst = i * s.mem a ∧
        t.mem ctr = i ∧ ∀ x, x ≠ dst → x ≠ ctr → t.mem x = s.mem x)
    (fun i t hi ht => by
      obtain ⟨hcur, hBt, hd', hc', hf⟩ := ht
      have hta : t.mem a = s.mem a := hf a (Ne.symm hda) (Ne.symm hca)
      have htb : t.mem b = s.mem b := hf b (Ne.symm hdb) (Ne.symm hcb)
      have ht1 : t.mem 1 = 1 := (hf 1 (Ne.symm hd1) (Ne.symm hc1)).trans h1
      have hiA : i * s.mem a + s.mem a ≤ V := by
        have : (i + 1) * s.mem a ≤ s.mem b * s.mem a := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      have hok : okL V τ t [.add dst dst a, .add ctr ctr 1] := by
        simp (disch := omega) only [okL_cons, okL_nil, okI, e_add, Function.update_of_ne,
          upd_same', hd', hta, ht1, hc']
        and_intros <;> first | omega | trivial
      obtain ⟨e, bt⟩ := exec_blk τ J V _ t hBt hok
      refine ⟨by rw [htb, hc']; omega, jc_le hBt hb hc, _, _, e, by simp, ⟨?_, bt, ?_, ?_, ?_⟩,
        jc0_le bt⟩
      · simp [hcur]
      · simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne,
          upd_same', hd', hta]
        rw [Nat.succ_mul]
      · simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne,
          upd_same', hc', ht1]
      · intro x hx1 hx2
        simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne]
        exact hf x hx1 hx2)
    (fun t ht => by
      obtain ⟨hcur, hBt, hd', hc', hf⟩ := ht
      have htb : t.mem b = s.mem b := hf b (Ne.symm hdb) (Ne.symm hcb)
      exact ⟨by rw [htb, hc'], jc_le hBt hb hc⟩) s1
    ⟨h1cur, b1, by rw [h1d]; simp, h1c, h1f⟩
  refine ⟨t, _, Exec.seq e1 e2, ?_, h2cur, hB2, by rw [h2d, Nat.mul_comm], h2c,
    fun x hx => h2f x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))⟩
  simp only [List.length_cons, List.length_nil]
  nlinarith
theorem sz_loop (τ : ℕ → Bool) (J V v : ℕ) (s : St) (hB : Bnd V s) (h1 : s.mem 1 = 1)
    (h14 : s.mem 14 = v + 1) (h12 : s.mem 12 = 1) (h13 : s.mem 13 = 0) (hV : 2 * v + 64 ≤ V) :
    ∃ t k, Exec τ J (.loop 14 12 (blk [.add 12 12 12, .add 13 13 1])) s t k ∧
      k ≤ (4 * v.size + 1) * uc V J ∧ t.cur = s.cur ∧ Bnd V t ∧ t.mem 13 = v.size ∧
      Frm (fun x => x = 12 ∨ x = 13) s t := by
  have hsv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨t, k, e, ⟨hcur, hBt, h12', h13', hf⟩, hk⟩ :=
    loop_rule (τ := τ) (J := J) 14 12 (blk [.add 12 12 12, .add 13 13 1]) v.size
      (2 * uc V J) (uc V J)
      (fun i t => t.cur = s.cur ∧ Bnd V t ∧ t.mem 12 = 2 ^ i ∧ t.mem 13 = i ∧
        ∀ x, x ≠ 12 → x ≠ 13 → t.mem x = s.mem x)
    (fun i t hi ht => by
      obtain ⟨hcur, hBt, hp, hc', hf⟩ := ht
      have hpv : 2 ^ i ≤ v := Nat.lt_size.mp hi
      have t14 : t.mem 14 = v + 1 := (hf 14 (by omega) (by omega)).trans h14
      have t1 : t.mem 1 = 1 := (hf 1 (by omega) (by omega)).trans h1
      have hok : okL V τ t [.add 12 12 12, .add 13 13 1] := by
        simp (disch := omega) only [okL_cons, okL_nil, okI, e_add, Function.update_of_ne,
          upd_same', hp, hc', t1]
        and_intros <;> first | omega | trivial
      obtain ⟨e, bt⟩ := exec_blk τ J V _ t hBt hok
      refine ⟨by rw [t14, hp]; omega, jc_le hBt (by omega) (by omega), _, _, e, by simp,
        ⟨by simp [hcur], bt, ?_, ?_, ?_⟩, jc0_le bt⟩
      · simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne,
          upd_same', hp]
        rw [pow_succ]; ring
      · simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne,
          upd_same', hc', t1]
      · intro x hx1 hx2
        simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne]
        exact hf x hx1 hx2)
    (fun t ht => by
      obtain ⟨hcur, hBt, hp, hc', hf⟩ := ht
      have t14 : t.mem 14 = v + 1 := (hf 14 (by omega) (by omega)).trans h14
      exact ⟨by rw [t14, hp]; exact Nat.lt_size_self v, jc_le hBt (by omega) (by omega)⟩) s
    ⟨rfl, hB, by rw [h12]; simp, h13, fun x _ _ => rfl⟩
  refine ⟨t, k, e, ?_, hcur, hBt, h13',
    fun x hx => hf x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))⟩
  nlinarith
theorem xof_ite (τ : ℕ → Bool) (J V d : ℕ) (c : List ℕ) (s1 : St) (hB : Bnd V s1)
    (h0 : s1.mem 0 = 0) (h1 : s1.mem 1 = 1) (h7 : s1.mem 7 = c.getD 1 0)
    (hV : (d + 4) * c.getD 1 0 + 64 ≤ V) :
    ∃ s2 k2, Exec τ J (.ite 7 0 (.op (.const 8 3))
        (.seq (.op (.add 8 7 7)) (Cmd.seqs (List.replicate (d + 2) (.op (.add 8 8 7)))))) s1 s2 k2 ∧
      k2 ≤ (d + 5) * uc V J ∧ s2.cur = s1.cur ∧ Bnd V s2 ∧ s2.mem 8 = Xof d c ∧
      ∀ x, x ≠ 8 → s2.mem x = s1.mem x := by
  have hX : Xof d c = if c.getD 1 0 = 0 then 3 else (d + 4) * c.getD 1 0 := rfl
  have hj := jc_le (J := J) hB (x := 7) (y := 0) (by omega) (by omega)
  by_cases hm : c.getD 1 0 = 0
  · obtain ⟨e, b⟩ := exec_ok τ J V s1 (.const 8 3) hB ⟨by omega, by omega⟩
    have hc : s1.mem 7 ≤ s1.mem 0 := by rw [h7, h0, hm]
    refine ⟨_, _, ite_T hc e, by nlinarith, rfl, b, ?_, ?_⟩
    · rw [hX, if_pos hm]; simp
    · intro x hx; simp [Function.update_of_ne hx]
  · have hc : ¬ s1.mem 7 ≤ s1.mem 0 := by rw [h7, h0]; omega
    obtain ⟨ea, ba⟩ := exec_ok τ J V s1 (.add 8 7 7) hB
      ⟨by omega, by omega, by omega, by rw [h7]; nlinarith⟩
    simp only [e_add, h7] at ea ba
    obtain ⟨er, br⟩ := rep_add τ J V 8 7 (by omega) (by omega) (by omega) (d + 2)
      ⟨Function.update s1.mem 8 (c.getD 1 0 + c.getD 1 0), s1.cur⟩ ba
      (by
        show Function.update s1.mem 8 (c.getD 1 0 + c.getD 1 0) 8 + (d + 2) *
          Function.update s1.mem 8 (c.getD 1 0 + c.getD 1 0) 7 ≤ V
        rw [Function.update_self, Function.update_of_ne (by omega), h7]; nlinarith)
    have hj2 := jc0_le (J := J) br
    refine ⟨_, _, ite_F hc (Exec.seq ea er), by nlinarith, rfl, br, ?_, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h7]
      rw [hX, if_neg hm]
      ring
    · intro x hx
      simp (disch := omega) only [Function.update_of_ne hx]
theorem xy_facts (d : ℕ) (c : List ℕ) : 4 ≤ Yof c ∧ 1 ≤ Xof d c ∧ Xof d c * Yof c ≤ Rof d c ∧
    Yof c ≤ Xof d c * Yof c := by
  have hY4 : 4 ≤ Yof c := by simp only [Yof]; omega
  have hX1 : 1 ≤ Xof d c := by
    simp only [Xof]; split_ifs with h
    · omega
    · have : 1 ≤ c.getD 1 0 := Nat.pos_of_ne_zero h
      nlinarith
  refine ⟨hY4, hX1, ?_, by nlinarith⟩
  show Xof d c * Yof c ≤ Xof d c * Yof c * Yof c
  exact Nat.le_mul_of_pos_right _ (by omega)
theorem comp_cost (U d n Y k2 k4 k6 k7 : ℕ) (h2 : k2 ≤ (d + 5) * U) (h4 : k4 ≤ (4 * n + 1) * U)
    (h6 : k6 ≤ (4 * Y + 3) * U) (h7 : k7 ≤ (4 * Y + 3) * U) :
    1 * U + (k2 + (7 * U + (k4 + (5 * U + (k6 + (k7 + 0)))))) ≤ (d + 25 + 4 * n + 8 * Y) * U := by
  nlinarith
theorem comp_ok (τ : ℕ → Bool) (J V d B0 : ℕ) (c : List ℕ) (s : St) (hB : Bnd V s)
    (h0 : s.mem 0 = 0) (h1 : s.mem 1 = 1) (h2 : s.mem 2 = B0) (h40 : 40 ≤ B0)
    (ha0 : s.mem B0 = c.getD 1 0) (ha1 : s.mem (B0 + 1) = c.getD 2 0)
    (hV : B0 + 4 * c.getD 2 0 + 2 * Rof d c + (d + 4) * c.getD 1 0 + 64 ≤ V) :
    ∃ t k, Exec τ J (compC d) s t k ∧
      k ≤ (d + 25 + 4 * Nat.size (c.getD 2 0 + 2) + 8 * Yof c) * uc V J ∧ t.cur = s.cur ∧
      Bnd V t ∧ t.mem 8 = Xof d c ∧ t.mem 18 = Rof d c ∧ Frm (fun x => 7 ≤ x ∧ x ≤ 18) s t := by
  obtain ⟨hY4, hX1, hXY, hYR⟩ := xy_facts d c
  have hR : Rof d c = Xof d c * Yof c * Yof c := rfl
  obtain ⟨e1, b1⟩ := exec_blk τ J V [.load 7 2] s hB
    (by simp only [okL_cons, okL_nil, okI]; and_intros <;> first | omega | trivial)
  set s1 := runL τ s [.load 7 2] with hs1
  have s1f : ∀ x, x ≠ 7 → s1.mem x = s.mem x := by
    intro x hx; simp (disch := omega) only [hs1, runL_cons, runL_nil, e_load, Function.update_of_ne]
  have s17 : s1.mem 7 = c.getD 1 0 := by
    simp (disch := omega) only [hs1, runL_cons, runL_nil, e_load, upd_same', h2, ha0]
  have s1cur : s1.cur = s.cur := by simp [hs1]
  clear_value s1
  obtain ⟨s2, k2, e2, hk2, s2cur, b2, s28, s2f⟩ := xof_ite τ J V d c s1 b1
    ((s1f 0 (by omega)).trans h0) ((s1f 1 (by omega)).trans h1) s17 (by omega)
  have s2f' : ∀ x, x ≠ 7 → x ≠ 8 → s2.mem x = s.mem x := fun x h7 h8 =>
    (s2f x h8).trans (s1f x h7)
  have hk3 : c.getD 2 0 + 3 + 64 ≤ V := by omega
  obtain ⟨e3, b3⟩ := exec_blk τ J V comp1L s2 b2 (by
    simp (disch := omega) only [comp1L, okL_cons, okL_nil, okI, e_add, e_load, e_const,
      Function.update_of_ne, upd_same', s2f', h1, h2, ha1]
    and_intros <;> first | omega | trivial)
  set s3 := runL τ s2 comp1L with hs3
  have s3f : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
      s3.mem x = s.mem x := by
    intro x _ _ _ _ _ _ _ _
    simp (disch := omega) only [hs3, comp1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, s2f']
  have s38 : s3.mem 8 = Xof d c := by
    simp (disch := omega) only [hs3, comp1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, s28]
  have s314 : s3.mem 14 = c.getD 2 0 + 2 + 1 := by
    simp (disch := omega) only [hs3, comp1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, upd_same', s2f', h1, h2, ha1]
  have s312 : s3.mem 12 = 1 := by
    simp (disch := omega) only [hs3, comp1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, upd_same']
  have s313 : s3.mem 13 = 0 := by
    simp (disch := omega) only [hs3, comp1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, upd_same']
  have s3cur : s3.cur = s.cur := by
    rw [← s1cur, ← s2cur]; simp [hs3, comp1L]
  clear_value s3
  obtain ⟨s4, k4, e4, hk4, s4cur, b4, s413, s4f⟩ := sz_loop τ J V (c.getD 2 0 + 2) s3 b3
    ((s3f 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans h1) s314 s312 s313 (by omega)
  have hn : Nat.size (c.getD 2 0 + 2) ≤ c.getD 2 0 + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
  have s41 : s4.mem 1 = 1 := (s4f 1 (by omega)).trans
    ((s3f 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans h1)
  obtain ⟨e5, b5⟩ := exec_blk τ J V comp2L s4 b4 (by
    simp (disch := omega) only [comp2L, okL_cons, okL_nil, okI, e_add,
      Function.update_of_ne, upd_same', s41, s413]
    and_intros <;> first | omega | trivial)
  set s5 := runL τ s4 comp2L with hs5
  have s5f : ∀ x, x ≠ 15 → s5.mem x = s4.mem x := by
    intro x hx
    simp (disch := omega) only [hs5, comp2L, runL_cons, runL_nil, e_add, Function.update_of_ne]
  have s515 : s5.mem 15 = Yof c := by
    simp (disch := omega) only [hs5, comp2L, runL_cons, runL_nil, e_add,
      Function.update_of_ne, upd_same', s41, s413]
    simp only [Yof]; ring
  have s5cur : s5.cur = s.cur := by
    rw [← s3cur, ← s4cur]; simp [hs5, comp2L]
  clear_value s5
  have s58 : s5.mem 8 = Xof d c := (s5f 8 (by omega)).trans ((s4f 8 (by omega)).trans s38)
  have s51 : s5.mem 1 = 1 := (s5f 1 (by omega)).trans s41
  obtain ⟨s6, k6, e6, hk6, s6cur, b6, s616, s617, s6f⟩ := mul_ok τ J V 16 8 15 17 s5 b5
    (by omega) (by omega) (by omega) (by omega) s51 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by rw [s515, s58, Nat.mul_comm]; omega)
  have s615 : s6.mem 15 = Yof c := (s6f 15 (by omega)).trans s515
  have s61 : s6.mem 1 = 1 := (s6f 1 (by omega)).trans s51
  obtain ⟨s7, k7, e7, hk7, s7cur, b7, s718, s717, s7f⟩ := mul_ok τ J V 18 16 15 17 s6 b6
    (by omega) (by omega) (by omega) (by omega) s61 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by rw [s615, s616, s58, s515, show Yof c * (Xof d c * Yof c) = Rof d c by rw [hR]; ring]; omega)
  rw [s515] at hk6
  rw [s615] at hk7
  refine ⟨s7, _, Exec.mono (seqs_cons' e1 (seqs_cons' e2 (seqs_cons' e3 (seqs_cons' e4
    (seqs_cons' e5 (seqs_cons' e6 (seqs_cons' e7 (seqs_nil' _)))))))) (comp_cost _ _ _ _ _ _ _ _
    hk2 hk4 hk6 hk7), le_rfl, ?_, b7, ?_, ?_, ?_⟩
  · rw [s7cur, s6cur, s5cur]
  · rw [(s7f 8 (by omega)).trans ((s6f 8 (by omega)).trans s58)]
  · rw [s718, s616, s58, s515, hR, s615]
  · intro x hx
    simp only [not_and_or, not_le] at hx
    rw [s7f x (by omega), s6f x (by omega), s5f x (by omega), s4f x (by omega)]
    exact s3f x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
end HSK.RAM.Prep

end


