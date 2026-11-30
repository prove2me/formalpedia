-- Prove2me | Definitions.hex_a8.hex_3b.Def_DetPermanentApprox_RAM_Macros
-- name    : DetPermanentApprox_RAM_Macros
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:42:48.069262+00:00
-- url     : https://prove2.me/theorems/a83b83a5-708d-4777-8393-cb4560175c94
-- title:
--   Basic verified program fragments for the real pointer machine
-- statement:
--   Specifications of basic program fragments for the structured programs of `DetPermanentApprox_RAM_Core`.
--
--   Every straight-line instruction has an explicit effect on the state $(\mathrm{regs},\mathrm{ptrs},\mathrm{mem})$ (simplification lemmas), and the componentwise invariant $\mathrm{RegBound}(\mathrm{ok}_R,\mathrm{ok}_P)$ is preserved by writes of admissible values. On top of these, the following fragments are specified with exact or explicit step counts:
--
--   1. register copy (2 steps);
--   2. conversion of a natural number $N$ stored in a real register into a pointer (at most $4N+5$ steps);
--   3. a pointer for-loop over $N$ iterations with body cost at most $c$ (at most $N(c+3)+1$ steps);
--   4. the sum of $N$ consecutive memory cells (at most $5N+2$ steps);
--   5. filling $N$ consecutive memory cells with a register value (at most $4N+1$ steps).
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1 (computational model of §1.1)

import Definitions.hex_90.hex_26.Def_DetPermanentApprox_RAM_Lemmas

namespace DetPermanentApprox.RAM
open SmaleNinth Stmt Function

/-! ## `opEff` simp lemmas -/
section
variable (σ : St)
@[simp] theorem opEff_const (d : ℕ) (c : ℝ) :
    opEff (.const d c) σ = ⟨update σ.regs d c, σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_add (d i j : ℕ) :
    opEff (.add d i j) σ = ⟨update σ.regs d (σ.regs i + σ.regs j), σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_sub (d i j : ℕ) :
    opEff (.sub d i j) σ = ⟨update σ.regs d (σ.regs i - σ.regs j), σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_mul (d i j : ℕ) :
    opEff (.mul d i j) σ = ⟨update σ.regs d (σ.regs i * σ.regs j), σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_div (d i j : ℕ) :
    opEff (.div d i j) σ = ⟨update σ.regs d (σ.regs i / σ.regs j), σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_load (d q : ℕ) :
    opEff (.load d q) σ = ⟨update σ.regs d (σ.mem (σ.ptrs q)), σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_store (q i : ℕ) :
    opEff (.store q i) σ = ⟨σ.regs, σ.ptrs, update σ.mem (σ.ptrs q) (σ.regs i)⟩ := rfl
@[simp] theorem opEff_pset (q : ℕ) (c : ℤ) :
    opEff (.pset q c) σ = ⟨σ.regs, update σ.ptrs q c, σ.mem⟩ := rfl
@[simp] theorem opEff_pcopy (q q' : ℕ) :
    opEff (.pcopy q q') σ = ⟨σ.regs, update σ.ptrs q (σ.ptrs q'), σ.mem⟩ := rfl
@[simp] theorem opEff_pinc (q : ℕ) :
    opEff (.pinc q) σ = ⟨σ.regs, update σ.ptrs q (σ.ptrs q + 1), σ.mem⟩ := rfl
@[simp] theorem opEff_pdec (q : ℕ) :
    opEff (.pdec q) σ = ⟨σ.regs, update σ.ptrs q (σ.ptrs q - 1), σ.mem⟩ := rfl
end

/-! ## `RegBound` preservation -/
section
variable {okR : ℝ → Prop} {okP : ℤ → Prop} {σ : St}

theorem RegBound.setReg (h : RegBound okR okP σ) {d : ℕ} {v : ℝ} (hv : okR v) :
    RegBound okR okP ⟨update σ.regs d v, σ.ptrs, σ.mem⟩ := by
  refine ⟨fun r => ?_, h.2.1, h.2.2⟩
  by_cases hr : r = d
  · subst hr; simpa using hv
  · simpa [hr] using h.1 r

theorem RegBound.setPtr (h : RegBound okR okP σ) {q : ℕ} {z : ℤ} (hz : okP z) :
    RegBound okR okP ⟨σ.regs, update σ.ptrs q z, σ.mem⟩ := by
  refine ⟨h.1, h.2.1, fun p => ?_⟩
  by_cases hp : p = q
  · subst hp; simpa using hz
  · simpa [hp] using h.2.2 p

theorem RegBound.setMem (h : RegBound okR okP σ) {a : ℤ} {v : ℝ} (hv : okR v) :
    RegBound okR okP ⟨σ.regs, σ.ptrs, update σ.mem a v⟩ := by
  refine ⟨h.1, fun b => ?_, h.2.2⟩
  by_cases hb : b = a
  · subst hb; simpa using hv
  · simpa [hb] using h.2.1 b

theorem RegBound.true (σ : St) : RegBound (fun _ => True) (fun _ => True) σ :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

end

theorem isStraight_const (d : ℕ) (c : ℝ) : IsStraight (.const d c) := trivial
theorem isStraight_add (d i j : ℕ) : IsStraight (.add d i j) := trivial
theorem isStraight_sub (d i j : ℕ) : IsStraight (.sub d i j) := trivial
theorem isStraight_mul (d i j : ℕ) : IsStraight (.mul d i j) := trivial
theorem isStraight_div (d i j : ℕ) : IsStraight (.div d i j) := trivial
theorem isStraight_load (d q : ℕ) : IsStraight (.load d q) := trivial
theorem isStraight_store (q i : ℕ) : IsStraight (.store q i) := trivial
theorem isStraight_pset (q : ℕ) (c : ℤ) : IsStraight (.pset q c) := trivial
theorem isStraight_pcopy (q q' : ℕ) : IsStraight (.pcopy q q') := trivial
theorem isStraight_pinc (q : ℕ) : IsStraight (.pinc q) := trivial
theorem isStraight_pdec (q : ℕ) : IsStraight (.pdec q) := trivial

/-- An op that is not a division, with `G` at both ends. -/
theorem exec_op' {G : St → Prop} {i : RAMInstr} {σ : St} (hs : IsStraight i)
    (hnd : ∀ d a b, i ≠ .div d a b) (hG : G σ) (hG' : G (opEff i σ)) :
    Exec G (.op i) σ (opEff i σ) 1 := by
  refine .op hs hG hG' ?_
  cases i <;> simp_all [DivOK]

theorem Exec.seqs_cons {G s l σ σ₁ σ₂ t₁ t₂} (h₁ : Exec G s σ σ₁ t₁)
    (h₂ : Exec G (Stmt.seqs l) σ₁ σ₂ t₂) : Exec G (Stmt.seqs (s :: l)) σ σ₂ (t₁ + t₂) :=
  .seq h₁ h₂

theorem Exec.seqs_nil {G σ} (h : G σ) : Exec G (Stmt.seqs []) σ σ 0 := .skip h

/-! ## `copyReg` -/

theorem copyReg_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {d s : ℕ} (hds : d ≠ s) {σ : St}
    (hσ : RegBound okR okP σ) (h0 : okR 0) :
    Exec (RegBound okR okP) (copyReg d s) σ ⟨update σ.regs d (σ.regs s), σ.ptrs, σ.mem⟩ 2 := by
  have hσ1 : RegBound okR okP ⟨update σ.regs d 0, σ.ptrs, σ.mem⟩ := hσ.setReg h0
  have h1 : Exec (RegBound okR okP) (.op (.const d 0)) σ ⟨update σ.regs d 0, σ.ptrs, σ.mem⟩ 1 :=
    exec_op' (isStraight_const d 0) (by intros; simp) hσ hσ1
  have heq : opEff (.add d d s) ⟨update σ.regs d 0, σ.ptrs, σ.mem⟩ =
      ⟨update σ.regs d (σ.regs s), σ.ptrs, σ.mem⟩ := by
    simp [update_of_ne (Ne.symm hds)]
  have h2 := exec_op' (G := RegBound okR okP) (σ := ⟨update σ.regs d 0, σ.ptrs, σ.mem⟩)
    (isStraight_add d d s) (by intros; simp) hσ1 (by rw [heq]; exact hσ.setReg (hσ.1 s))
  rw [heq] at h2
  exact .seq h1 h2

/-! ## `realToPtr` -/

theorem realToPtr_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {r q tmp one : ℕ}
    (h1 : r ≠ tmp) (h2 : r ≠ one) (h3 : tmp ≠ one) {σ : St} (N : ℕ) (hN : σ.regs r = N)
    (hσ : RegBound okR okP σ) (hR : ∀ k : ℕ, k ≤ N → okR k) (hone : okR 1)
    (hP : ∀ k : ℕ, k ≤ N → okP k) :
    ∃ t, Exec (RegBound okR okP) (realToPtr r q tmp one) σ
      ⟨update (update σ.regs one 1) tmp 0, update σ.ptrs q N, σ.mem⟩ t ∧ t ≤ 4 * N + 5 := by
  have h0 : okR 0 := by simpa using hR 0 (Nat.zero_le _)
  -- general shape of the states
  let y : ℕ → ℕ → St := fun a b =>
    ⟨update (update σ.regs one 1) tmp ((a : ℕ) : ℝ), update σ.ptrs q b, σ.mem⟩
  have hy : ∀ a b, a ≤ N → b ≤ N → RegBound okR okP (y a b) := by
    intro a b ha hb
    have := ((hσ.setReg (d := one) hone).setReg (d := tmp) (hR a ha)).setPtr (q := q) (hP b hb)
    exact this
  set σ1 : St := ⟨σ.regs, update σ.ptrs q 0, σ.mem⟩
  have hσ1 : RegBound okR okP σ1 := hσ.setPtr (by simpa using hP 0 (Nat.zero_le _))
  have e1 : Exec (RegBound okR okP) (.op (.pset q 0)) σ σ1 1 :=
    exec_op' (isStraight_pset q 0) (by intros; simp) hσ hσ1
  set σ2 : St := ⟨update σ.regs one 1, update σ.ptrs q 0, σ.mem⟩
  have hσ2 : RegBound okR okP σ2 := hσ1.setReg hone
  have e2 : Exec (RegBound okR okP) (.op (.const one 1)) σ1 σ2 1 :=
    exec_op' (isStraight_const one 1) (by intros; simp) hσ1 hσ2
  have e3 : Exec (RegBound okR okP) (copyReg tmp r) σ2 (y N 0) 2 := by
    have := copyReg_spec (d := tmp) (s := r) (Ne.symm h1) hσ2 h0
    refine this.of_eq ?_ rfl
    simp only [y, σ2, Nat.cast_zero]
    rw [update_of_ne h2, hN]
  have hloop := whileGt_count (G := RegBound okR okP) (r := tmp)
    (body := seq (op (.sub tmp tmp one)) (op (.pinc q))) N 2 (fun j z => z = y (N - j) j ∧ j ≤ N)
    (by
      rintro j hj _ ⟨rfl, -⟩
      refine ⟨?_, y (N - (j + 1)) (j + 1), 2, ?_, ⟨rfl, by omega⟩, le_rfl⟩
      · simp only [y, update_self, not_le]
        exact_mod_cast (show 0 < N - j by omega)
      · have hs : opEff (.sub tmp tmp one) (y (N - j) j) = y (N - (j + 1)) j := by
          simp only [opEff_sub, y, update_self, update_of_ne (Ne.symm h3), update_idem]
          congr 2
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have hb1 := exec_op' (G := RegBound okR okP) (isStraight_sub tmp tmp one)
          (by intros; simp) (hy (N - j) j (by omega) (by omega)) (by
            rw [hs]; exact hy (N - (j + 1)) j (by omega) (by omega))
        rw [hs] at hb1
        have hp : opEff (.pinc q) (y (N - (j + 1)) j) = y (N - (j + 1)) (j + 1) := by
          simp [y]
        have hb2 := exec_op' (G := RegBound okR okP) (σ := y (N - (j + 1)) j) (isStraight_pinc q)
          (by intros; simp) (hy (N - (j + 1)) j (by omega) (by omega)) (by
            rw [hp]; exact hy (N - (j + 1)) (j + 1) (by omega) (by omega))
        rw [hp] at hb2
        exact .seq hb1 hb2)
    (by
      rintro z ⟨rfl, -⟩
      exact ⟨by simp [y], hy _ _ (by omega) le_rfl⟩)
    (y N 0) ⟨by simp, Nat.zero_le _⟩
  obtain ⟨z, t, hw, ⟨rfl, -⟩, ht⟩ := hloop
  refine ⟨1 + (1 + (2 + (t + 0))), ?_, by omega⟩
  refine (Exec.seqs_cons e1 (Exec.seqs_cons e2 (Exec.seqs_cons e3 (Exec.seqs_cons hw
    (Exec.seqs_nil (hy (N - N) N (by omega) le_rfl)))))).of_eq ?_ rfl
  simp [y]

/-! ## `forUp` -/

/-- Generic `for` loop: pointer `i` runs from `a` to `a + N` (pointer `hi` holds `a + N`);
the body must keep `ptrs i`, `ptrs hi`; invariant `J j` before iteration `j`. -/
theorem forUp_count {G : St → Prop} {i hi : ℕ} {body : Stmt} (a : ℤ) (N c : ℕ)
    (J : ℕ → St → Prop)
    (hbody : ∀ j < N, ∀ x, J j x → x.ptrs i = a + j → x.ptrs hi = a + N →
      ∃ y t, Exec G body x y t ∧ t ≤ c ∧ y.ptrs i = a + j ∧ y.ptrs hi = a + N ∧
        G ⟨y.regs, update y.ptrs i (a + j + 1), y.mem⟩ ∧
        J (j + 1) ⟨y.regs, update y.ptrs i (a + j + 1), y.mem⟩)
    (hstop : ∀ x, J N x → x.ptrs i = a + N → x.ptrs hi = a + N → G x) :
    ∀ x, J 0 x → x.ptrs i = a → x.ptrs hi = a + N →
      ∃ y t, Exec G (forUp i hi body) x y t ∧ J N y ∧ y.ptrs i = a + N ∧ y.ptrs hi = a + N ∧
        t ≤ N * (c + 3) + 1 := by
  intro x hx hxi hxh
  have := whilePgt_count (G := G) (q := hi) (q' := i) (body := seq body (op (.pinc i))) N (c + 1)
    (fun j z => J j z ∧ z.ptrs i = a + j ∧ z.ptrs hi = a + N)
    (by
      rintro j hj z ⟨hJ, hzi, hzh⟩
      refine ⟨by rw [hzi, hzh]; push Not; omega, ?_⟩
      obtain ⟨y, t, hb, ht, hyi, hyh, hG, hJ'⟩ := hbody j hj z hJ hzi hzh
      have hp := exec_op' (G := G) (σ := y) (isStraight_pinc i) (by intros; simp) hb.finish
        (by simpa [hyi] using hG)
      simp only [opEff_pinc, hyi] at hp
      refine ⟨_, t + 1, .seq hb hp, ⟨hJ', by simp [add_assoc], ?_⟩, by omega⟩
      by_cases h : hi = i
      · subst h; simp at hyh hyi ⊢; omega
      · simp [update_of_ne h, hyh])
    (by
      rintro z ⟨hJ, hzi, hzh⟩
      exact ⟨by rw [hzi, hzh], hstop z hJ hzi hzh⟩)
    x ⟨hx, by simpa using hxi, hxh⟩
  obtain ⟨y, t, hw, ⟨hJ, hyi, hyh⟩, ht⟩ := this
  exact ⟨y, t, hw, hJ, hyi, hyh, by nlinarith⟩

/-! ## `sumRange` -/

theorem sumRange_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {acc tmp i hi : ℕ} (h1 : acc ≠ tmp)
    (h2 : i ≠ hi) {σ : St} (a : ℤ) (N : ℕ) (hi0 : σ.ptrs i = a) (hh0 : σ.ptrs hi = a + N)
    (hσ : RegBound okR okP σ) (h0 : okR 0)
    (hS : ∀ j ≤ N, okR (∑ k ∈ Finset.range j, σ.mem (a + k)))
    (hP : ∀ j ≤ N, okP (a + j)) :
    ∃ y t, Exec (RegBound okR okP) (sumRange acc tmp i hi) σ y t ∧ t ≤ 5 * N + 2 ∧
      y.regs acc = ∑ k ∈ Finset.range N, σ.mem (a + k) ∧ y.ptrs i = a + N ∧ y.mem = σ.mem ∧
      (∀ r, r ≠ acc → r ≠ tmp → y.regs r = σ.regs r) ∧
      (∀ p, p ≠ i → y.ptrs p = σ.ptrs p) := by
  have hP' : ∀ j < N, okP (a + j + 1) := fun j hj => by
    have := hP (j + 1) (by omega); push_cast at this; rwa [← add_assoc] at this
  set σ1 : St := ⟨update σ.regs acc 0, σ.ptrs, σ.mem⟩
  have hσ1 : RegBound okR okP σ1 := hσ.setReg h0
  have e1 : Exec (RegBound okR okP) (.op (.const acc 0)) σ σ1 1 :=
    exec_op' (isStraight_const acc 0) (by intros; simp) hσ hσ1
  let J : ℕ → St → Prop := fun j x =>
    x.regs acc = ∑ k ∈ Finset.range j, σ.mem (a + k) ∧ x.mem = σ.mem ∧
      (∀ r, r ≠ acc → r ≠ tmp → x.regs r = σ.regs r) ∧
      (∀ p, p ≠ i → x.ptrs p = σ.ptrs p) ∧ RegBound okR okP x
  have := forUp_count (G := RegBound okR okP) (i := i) (hi := hi)
    (body := seq (op (.load tmp i)) (op (.add acc acc tmp))) a N 2 J
    (by
      rintro j hj x ⟨hacc, hmem, hr, hp, hb⟩ hxi hxh
      have e2 := exec_op' (G := RegBound okR okP) (σ := x) (isStraight_load tmp i)
        (by intros; simp) hb (by simpa using hb.setReg (hb.2.1 (x.ptrs i)))
      set x1 := opEff (.load tmp i) x
      have hx1 : RegBound okR okP x1 := e2.finish
      have hval : x1.regs acc + x1.regs tmp = ∑ k ∈ Finset.range (j + 1), σ.mem (a + k) := by
        simp only [x1, opEff_load, update_self, update_of_ne h1, hacc, hmem, hxi,
          Finset.sum_range_succ]
      have e3 := exec_op' (G := RegBound okR okP) (σ := x1) (isStraight_add acc acc tmp)
        (by intros; simp) hx1 (by
          simp only [opEff_add]; rw [hval]; exact hx1.setReg (hS (j + 1) (by omega)))
      refine ⟨_, 2, .seq e2 e3, le_rfl, by simp [x1, hxi], by simp [x1, hxh], ?_, ?_⟩
      · simp only [opEff_add]; rw [hval]
        exact (hx1.setReg (hS (j + 1) (by omega))).setPtr (hP' j (by omega))
      · refine ⟨?_, by simp [x1, hmem], ?_, ?_, ?_⟩
        · simp only [opEff_add, update_self]; rw [hval]
        · intro r hr1 hr2
          simp [x1, update_of_ne hr1, update_of_ne hr2, hr r hr1 hr2]
        · intro p hp'
          simp [x1, update_of_ne hp', hp p hp']
        · simp only [opEff_add]; rw [hval]
          exact (hx1.setReg (hS (j + 1) (by omega))).setPtr (hP' j (by omega)))
    (by rintro x ⟨-, -, -, -, hb⟩ - -; exact hb)
    σ1 ⟨by simp [σ1], rfl, fun r hr _ => by simp [σ1, update_of_ne hr], fun p _ => rfl, hσ1⟩
    (by simpa [σ1] using hi0) (by simpa [σ1] using hh0)
  obtain ⟨y, t, hw, ⟨hacc, hmem, hr, hp, -⟩, hyi, -, ht⟩ := this
  exact ⟨y, 1 + t, .seq e1 hw, by omega, hacc, hyi, hmem, hr, hp⟩

/-! ## `fillRange` -/

theorem fillRange_spec {okR : ℝ → Prop} {okP : ℤ → Prop} {i hi z : ℕ} (h2 : i ≠ hi) {σ : St}
    (a : ℤ) (N : ℕ) (hi0 : σ.ptrs i = a) (hh0 : σ.ptrs hi = a + N)
    (hσ : RegBound okR okP σ) (hP : ∀ j ≤ N, okP (a + j)) :
    ∃ y t, Exec (RegBound okR okP) (fillRange i hi z) σ y t ∧ t ≤ 4 * N + 1 ∧
      y.regs = σ.regs ∧ y.ptrs i = a + N ∧
      (∀ p, p ≠ i → y.ptrs p = σ.ptrs p) ∧
      y.mem = fun x => if a ≤ x ∧ x < a + N then σ.regs z else σ.mem x := by
  have hP' : ∀ j < N, okP (a + j + 1) := fun j hj => by
    have := hP (j + 1) (by omega); push_cast at this; rwa [← add_assoc] at this
  let J : ℕ → St → Prop := fun j x =>
    x.regs = σ.regs ∧ (∀ p, p ≠ i → x.ptrs p = σ.ptrs p) ∧
      x.mem = (fun y => if a ≤ y ∧ y < a + j then σ.regs z else σ.mem y) ∧ RegBound okR okP x
  have := forUp_count (G := RegBound okR okP) (i := i) (hi := hi) (body := op (.store i z))
    a N 1 J
    (by
      rintro j hj x ⟨hreg, hp, hmem, hb⟩ hxi hxh
      have e := exec_op' (G := RegBound okR okP) (σ := x) (isStraight_store i z)
        (by intros; simp) hb (by simpa using hb.setMem (hb.1 z))
      refine ⟨_, 1, e, le_rfl, by simp [hxi], by simp [hxh], ?_, ?_⟩
      · simpa using (hb.setMem (hb.1 z)).setPtr (hP' j (by omega))
      · refine ⟨by simp [hreg], ?_, ?_, ?_⟩
        · intro p hp'; simp [update_of_ne hp', hp p hp']
        · simp only [opEff_store, hxi, hreg, hmem]
          funext y
          by_cases hy : y = a + j
          · subst hy; simp
          · rw [update_of_ne hy]
            congr 1
            apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> push_cast at * <;>
              omega
        · simpa using (hb.setMem (hb.1 z)).setPtr (hP' j (by omega)))
    (by rintro x ⟨-, -, -, hb⟩ - -; exact hb)
    σ ⟨rfl, fun _ _ => rfl, by funext y; simp, hσ⟩ hi0 hh0
  obtain ⟨y, t, hw, ⟨hreg, hp, hmem, -⟩, hyi, -, ht⟩ := this
  exact ⟨y, t, hw, by omega, hreg, hyi, hp, hmem⟩

end DetPermanentApprox.RAM


