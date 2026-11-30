-- Prove2me | Definitions.hex_e6.hex_47.Def_KCF_RAM_Hoare
-- name    : KCF_RAM_Hoare
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:15:03.888305+00:00
-- url     : https://prove2.me/theorems/e6479ac3-0866-5c67-a307-5798d2e98f9f
-- title:
--   Hoare triples for structured RAM code
-- statement:
--   Deterministic Hoare triples $\mathrm{HT}_W(c, P, Q, T)$ for structured RAM code: from every register file satisfying $P$, the code terminates within $T$ steps in a register file satisfying $Q$, never exceeding the word size $2^W$.
--
--   The file proves the rules for sequencing, conditionals, loops (with a ranked invariant), and straight-line instruction lists, and a magnitude-growth bound $\mathrm{growL}$ for straight-line code, satisfying $\mathrm{growL}(l, M) \le M^{2^{|l|}}$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Infrastructure for the CongruencyTU RAM model used by the mission's algorithmic statements (Definitions.Def_KColoringFaster_ListBootstrap_Algorithms: DetPolyComputes, RunBounded, outputAfter).

import Mathlib
import Definitions.hex_42.hex_3e.Def_KCF_RAM_Core

open Classical

/-! # Hoare triples with cost bounds for deterministic structured code -/

namespace KColoringFaster.RAM

open CongruencyTU

/-- Deterministic Hoare triple with cost bound `T`: from any state whose registers satisfy `P`, the
code terminates (for every coin string, reading no coin), the final registers satisfy `Q`, and the
cost increases by at most `T`. -/
def HT (W : ℕ) (a : Code) (P Q : (ℕ → ℤ) → Prop) (T : ℕ) : Prop :=
  ∀ (c : ℕ → Bool) (m : MS), P m.reg →
    ∃ m', Exec W c a m m' ∧ Q m'.reg ∧ m'.cost ≤ m.cost + T ∧ m'.coinsRead = m.coinsRead

namespace HT

variable {W : ℕ}

theorem mono {a : Code} {P P' Q Q' : (ℕ → ℤ) → Prop} {T T' : ℕ} (h : HT W a P Q T)
    (hP : ∀ r, P' r → P r) (hQ : ∀ r, Q r → Q' r) (hT : T ≤ T') : HT W a P' Q' T' := by
  intro c m hm
  obtain ⟨m', e, q, hc, hr⟩ := h c m (hP _ hm)
  exact ⟨m', e, hQ _ q, by omega, hr⟩

theorem pre {a : Code} {P P' Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : HT W a P Q T)
    (hP : ∀ r, P' r → P r) : HT W a P' Q T := h.mono hP (fun _ h => h) le_rfl

theorem post {a : Code} {P Q Q' : (ℕ → ℤ) → Prop} {T : ℕ} (h : HT W a P Q T)
    (hQ : ∀ r, Q r → Q' r) : HT W a P Q' T := h.mono (fun _ h => h) hQ le_rfl

theorem cost {a : Code} {P Q : (ℕ → ℤ) → Prop} {T T' : ℕ} (h : HT W a P Q T) (hT : T ≤ T') :
    HT W a P Q T' := h.mono (fun _ h => h) (fun _ h => h) hT

theorem skip (P : (ℕ → ℤ) → Prop) : HT W .skip P P 0 := fun c m hm =>
  ⟨m, .skip m, hm, by omega, rfl⟩

/-- Deterministic effect of a basic non-coin instruction on registers. -/
def regOp : Instr → (ℕ → ℤ) → (ℕ → ℤ)
  | .const d v, r => Function.update r d v
  | .copy d a, r => Function.update r d (r a)
  | .add d a b, r => Function.update r d (r a + r b)
  | .sub d a b, r => Function.update r d (r a - r b)
  | .mul d a b, r => Function.update r d (r a * r b)
  | .div d a b, r => Function.update r d (r a / r b)
  | .mod d a b, r => Function.update r d (r a % r b)
  | .load d a, r => Function.update r d (r (r a).toNat)
  | .store a v, r => Function.update r (r a).toNat (r v)
  | _, r => r

/-- Basic and not a coin flip. -/
def isDet : Instr → Bool
  | .coin _ => false
  | i => isBasic i

theorem opApply_det (c : ℕ → Bool) (i : Instr) (hi : isDet i = true) (m : MS) :
    opApply c i m = ⟨regOp i m.reg, m.coinsRead, m.cost + 1⟩ := by
  cases i <;> simp_all [opApply, regOp, MS.set, isDet, isBasic]

theorem op {i : Instr} (hi : isDet i = true) {P Q : (ℕ → ℤ) → Prop}
    (hQ : ∀ r, P r → Q (regOp i r)) (hb : ∀ r, P r → AllBnd W r → AllBnd W (regOp i r)) :
    HT W (.op i) P Q 1 := by
  intro c m hm
  have hbas : isBasic i = true := by cases i <;> simp_all [isDet, isBasic]
  refine ⟨opApply c i m, .op i m hbas (by rw [opApply_det c i hi]; exact hb _ hm), ?_⟩
  rw [opApply_det c i hi]
  exact ⟨hQ _ hm, le_rfl, rfl⟩

theorem seq {a b : Code} {P R Q : (ℕ → ℤ) → Prop} {T1 T2 : ℕ} (h1 : HT W a P R T1)
    (h2 : HT W b R Q T2) : HT W (.seq a b) P Q (T1 + T2) := by
  intro c m hm
  obtain ⟨m1, e1, r1, c1, k1⟩ := h1 c m hm
  obtain ⟨m2, e2, r2, c2, k2⟩ := h2 c m1 r1
  exact ⟨m2, .seq a b m m1 m2 e1 e2, r2, by omega, by rw [k2, k1]⟩

theorem ite {x y : ℕ} {a b : Code} {P Q : (ℕ → ℤ) → Prop} {T1 T2 T : ℕ}
    (h1 : HT W a (fun r => P r ∧ r x ≤ r y) Q T1) (h2 : HT W b (fun r => P r ∧ ¬ r x ≤ r y) Q T2)
    (hT : T1 + 1 ≤ T) (hT2 : T2 + 2 ≤ T) : HT W (.ite x y a b) P Q T := by
  intro c m hm
  by_cases hc : m.reg x ≤ m.reg y
  · obtain ⟨m', e, q, cc, k⟩ := h1 c m.tick ⟨hm, hc⟩
    exact ⟨m', .iteT x y a b m m' hc e, q, by simp [MS.tick] at cc; omega, by rw [k]; rfl⟩
  · obtain ⟨m', e, q, cc, k⟩ := h2 c m.tick ⟨hm, hc⟩
    exact ⟨m'.tick, .iteF x y a b m m' hc e, q, by simp [MS.tick] at cc ⊢; omega,
      by simp [MS.tick, k]⟩

/-- Loop rule: `Inv k` holds with `k` iterations remaining. -/
theorem loop {x y : ℕ} {body : Code} (Inv : ℕ → (ℕ → ℤ) → Prop) {Tb : ℕ}
    (hstop : ∀ r, Inv 0 r → ¬ r x ≤ r y) (hgo : ∀ k r, Inv (k + 1) r → r x ≤ r y)
    (hbody : ∀ k, HT W body (Inv (k + 1)) (Inv k) Tb) :
    ∀ k, HT W (.loop x y body) (Inv k) (Inv 0) (k * (Tb + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro c m hm
    exact ⟨m.tick.tick, .loopF x y body m (hstop _ hm), hm, by simp [MS.tick], rfl⟩
  | succ k ih =>
    intro c m hm
    obtain ⟨m1, e1, r1, c1, k1⟩ := hbody k c m.tick hm
    obtain ⟨m2, e2, r2, c2, k2⟩ := ih c m1.tick r1
    refine ⟨m2, .loopT x y body m m1 m2 (hgo k _ hm) e1 e2, r2, ?_, ?_⟩
    · simp [MS.tick] at c1 c2; nlinarith
    · rw [k2]; simp [MS.tick, k1]

end HT

/-! ## Width bounds -/

theorem allBnd_update {W : ℕ} {r : ℕ → ℤ} (h : AllBnd W r) (d : ℕ) (v : ℤ)
    (hv : Nat.size v.natAbs ≤ W) : AllBnd W (Function.update r d v) := by
  intro j
  by_cases hj : j = d
  · subst hj; simpa using hv
  · rw [Function.update_of_ne hj]; exact h j

theorem size_le_of_natAbs_le {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h

theorem natAbs_ediv_le (a b : ℤ) : (a / b).natAbs ≤ a.natAbs := Int.natAbs_ediv_le_natAbs a b

theorem natAbs_emod_le (a b : ℤ) : (a % b).natAbs ≤ max a.natAbs b.natAbs := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h1 := Int.emod_nonneg a hb
    have h2 := Int.emod_lt a hb
    have : (a % b).natAbs < b.natAbs := by omega
    exact (le_of_lt this).trans (le_max_right _ _)

theorem allBnd_regOp_auto {W : ℕ} (i : Instr) (r : ℕ → ℤ) (h : AllBnd W r)
    (hi : (∃ d a, i = .copy d a) ∨ (∃ d a, i = .load d a) ∨ (∃ a v, i = .store a v) ∨
      (∃ d a b, i = .div d a b) ∨ (∃ d a b, i = .mod d a b)) :
    AllBnd W (HT.regOp i r) := by
  rcases hi with ⟨d, a, rfl⟩ | ⟨d, a, rfl⟩ | ⟨a, v, rfl⟩ | ⟨d, a, b, rfl⟩ | ⟨d, a, b, rfl⟩
  · exact allBnd_update h _ _ (h a)
  · exact allBnd_update h _ _ (h _)
  · exact allBnd_update h _ _ (h v)
  · exact allBnd_update h _ _ ((Nat.size_le_size (natAbs_ediv_le _ _)).trans (h a))
  · refine allBnd_update h _ _ ((Nat.size_le_size (natAbs_emod_le _ _)).trans ?_)
    rcases le_total (r a).natAbs (r b).natAbs with hh | hh
    · rw [max_eq_right hh]; exact h b
    · rw [max_eq_left hh]; exact h a

/-! ## Straight-line code -/

/-- Sequence a list of basic instructions. -/
def Code.ofList : List Instr → Code
  | [] => .skip
  | i :: l => .seq (.op i) (Code.ofList l)

/-- Register effect of a list of deterministic instructions. -/
def regOps (l : List Instr) (r : ℕ → ℤ) : ℕ → ℤ := l.foldl (fun r i => HT.regOp i r) r

/-- Width side conditions along a straight-line run. -/
def StepsOK (W : ℕ) : List Instr → (ℕ → ℤ) → Prop
  | [], _ => True
  | i :: l, r => (AllBnd W r → AllBnd W (HT.regOp i r)) ∧ StepsOK W l (HT.regOp i r)

theorem HT.ops (W : ℕ) : ∀ (l : List Instr) (r0 : ℕ → ℤ), (∀ i ∈ l, HT.isDet i = true) →
    StepsOK W l r0 → HT W (Code.ofList l) (fun r => r = r0) (fun r => r = regOps l r0) l.length
  | [], r0, _, _ => by
    simpa [Code.ofList, regOps] using HT.skip (W := W) (fun r => r = r0)
  | i :: l, r0, hd, hs => by
    have h1 : HT W (.op i) (fun r => r = r0) (fun r => r = HT.regOp i r0) 1 :=
      HT.op (hd i (by simp)) (fun r hr => by rw [hr]) (fun r hr hb => by rw [hr] at hb ⊢; exact hs.1 hb)
    have h2 := HT.ops W l (HT.regOp i r0) (fun j hj => hd j (by simp [hj])) hs.2
    have := HT.seq h1 h2
    simpa [Code.ofList, regOps, List.foldl, Nat.add_comm] using this

theorem StepsOK.auto (W : ℕ) (i : Instr) (r : ℕ → ℤ)
    (hi : (∃ d a, i = .copy d a) ∨ (∃ d a, i = .load d a) ∨ (∃ a v, i = .store a v) ∨
      (∃ d a b, i = .div d a b) ∨ (∃ d a b, i = .mod d a b)) :
    AllBnd W r → AllBnd W (HT.regOp i r) := fun h => allBnd_regOp_auto i r h hi

theorem StepsOK.val (W : ℕ) (r : ℕ → ℤ) (d : ℕ) (v : ℤ) (hv : v.natAbs < 2 ^ W) :
    AllBnd W r → AllBnd W (Function.update r d v) :=
  fun h => allBnd_update h d v (Nat.size_le.mpr hv)

end KColoringFaster.RAM

namespace KColoringFaster.RAM

theorem StepsOK.val' (W : ℕ) (r : ℕ → ℤ) (d : ℕ) (v : ℤ) (B : ℕ) (hB : B < 2 ^ W)
    (hv1 : -(B : ℤ) ≤ v) (hv2 : v ≤ B) :
    AllBnd W r → AllBnd W (Function.update r d v) :=
  StepsOK.val W r d v (by omega)

theorem HT.of_forall {W : ℕ} {a : Code} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ r0, P r0 → HT W a (fun r => r = r0) Q T) : HT W a P Q T := by
  intro c m hm
  exact h m.reg hm c m rfl

end KColoringFaster.RAM

namespace KColoringFaster.RAM

open CongruencyTU

/-- Every register has absolute value at most `M`. -/
def AbsLe (M : ℕ) (r : ℕ → ℤ) : Prop := ∀ j, (r j).natAbs ≤ M

/-- Number of `add`/`sub`/`mul` instructions. -/
def growE : List Instr → ℕ
  | [] => 0
  | .add _ _ _ :: l => growE l + 1
  | .sub _ _ _ :: l => growE l + 1
  | .mul _ _ _ :: l => growE l + 1
  | _ :: l => growE l

theorem AbsLe.mono {M M' : ℕ} {r : ℕ → ℤ} (h : AbsLe M r) (hM : M ≤ M') : AbsLe M' r :=
  fun j => (h j).trans hM

theorem AbsLe.update {M : ℕ} {r : ℕ → ℤ} (h : AbsLe M r) (d : ℕ) {v : ℤ} (hv : v.natAbs ≤ M) :
    AbsLe M (Function.update r d v) := by
  intro j; rw [Function.update_apply]; split_ifs
  · exact hv
  · exact h j

/-- Growth factor of one instruction: arithmetic may square the magnitude bound. -/
def growI : Instr → ℕ → ℕ
  | .add _ _ _, M => M * M
  | .sub _ _ _, M => M * M
  | .mul _ _ _, M => M * M
  | _, M => M

theorem absLe_regOp (M : ℕ) (hM : 2 ≤ M) (i : Instr) (r : ℕ → ℤ) (hr : AbsLe M r)
    (hc : ∀ d v, i = .const d v → v.natAbs ≤ M) : AbsLe (growI i M) (HT.regOp i r) := by
  have hMM : 2 * M ≤ M * M := Nat.mul_le_mul_right M hM
  cases i with
  | const d v => exact hr.update d (hc d v rfl)
  | copy d a => exact hr.update d (hr a)
  | add d a b =>
    refine (hr.mono (Nat.le_mul_self M)).update d ?_
    have := hr a; have := hr b
    have := Int.natAbs_add_le (r a) (r b); omega
  | sub d a b =>
    refine (hr.mono (Nat.le_mul_self M)).update d ?_
    have := hr a; have := hr b
    have := Int.natAbs_sub_le (r a) (r b); omega
  | mul d a b =>
    refine (hr.mono (Nat.le_mul_self M)).update d ?_
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hr a) (hr b)
  | div d a b => exact hr.update d ((natAbs_ediv_le _ _).trans (hr a))
  | mod d a b =>
    refine hr.update d ((natAbs_emod_le _ _).trans ?_)
    exact max_le (hr a) (hr b)
  | load d a => exact hr.update d (hr _)
  | store a v => exact hr.update _ (hr v)
  | jle _ _ _ => exact hr
  | coin _ => exact hr
  | query _ => exact hr
  | halt => exact hr

/-- Magnitude bound after a straight-line list. -/
def growL : List Instr → ℕ → ℕ
  | [], M => M
  | i :: l, M => growL l (growI i M)

theorem le_growI (i : Instr) (M : ℕ) : M ≤ growI i M := by
  cases i <;> simp [growI, Nat.le_mul_self]

theorem le_growL : ∀ (l : List Instr) (M : ℕ), M ≤ growL l M
  | [], _ => le_rfl
  | i :: l, M => (le_growI i M).trans (le_growL l _)

theorem growL_mono : ∀ (l : List Instr) {M M' : ℕ}, M ≤ M' → growL l M ≤ growL l M'
  | [], _, _, h => h
  | i :: l, M, M', h => growL_mono l (by cases i <;> simp [growI] <;> first | exact h | exact Nat.mul_le_mul h h)

/-- Width conditions along straight-line code from a global magnitude bound. -/
theorem stepsOK_of_absLe (W : ℕ) : ∀ (l : List Instr) (M : ℕ) (r : ℕ → ℤ), 2 ≤ M →
    (∀ d v, Instr.const d v ∈ l → v.natAbs ≤ M) → AbsLe M r → growL l M < 2 ^ W →
    StepsOK W l r
  | [], _, _, _, _, _, _ => trivial
  | i :: l, M, r, hM, hc, hr, hW => by
    have h1 := absLe_regOp M hM i r hr (fun d v h => hc d v (by simp [h]))
    have hg : growI i M ≤ growL (i :: l) M := le_growL l _
    refine ⟨fun _ j => Nat.size_le.mpr (lt_of_le_of_lt ((h1 j).trans hg) hW), ?_⟩
    exact stepsOK_of_absLe W l (growI i M) _ (hM.trans (le_growI i M))
      (fun d v h => (hc d v (by simp [h])).trans (le_growI i M)) h1 hW

theorem absLe_regOps : ∀ (l : List Instr) (M : ℕ) (r : ℕ → ℤ), 2 ≤ M →
    (∀ d v, Instr.const d v ∈ l → v.natAbs ≤ M) → AbsLe M r → AbsLe (growL l M) (regOps l r)
  | [], _, _, _, _, hr => hr
  | i :: l, M, r, hM, hc, hr => by
    have h1 := absLe_regOp M hM i r hr (fun d v h => hc d v (by simp [h]))
    exact absLe_regOps l (growI i M) _ (hM.trans (le_growI i M))
      (fun d v h => (hc d v (by simp [h])).trans (le_growI i M)) h1

theorem allBnd_of_absLe {W M : ℕ} {r : ℕ → ℤ} (h : AbsLe M r) (hM : M < 2 ^ W) : AllBnd W r :=
  fun j => Nat.size_le.mpr (lt_of_le_of_lt (h j) hM)

theorem absLe_of_allBnd {W : ℕ} {r : ℕ → ℤ} (h : AllBnd W r) : AbsLe (2 ^ W) r :=
  fun j => le_of_lt (Nat.size_le.mp (h j))

/-- Crude closed bound: `growL l M ≤ M ^ (2 ^ |l|)`. -/
theorem growL_le_pow : ∀ (l : List Instr) (M : ℕ), 1 ≤ M → growL l M ≤ M ^ (2 ^ l.length)
  | [], M, _ => by simp [growL]
  | i :: l, M, hM => by
    have h1 : growI i M ≤ M ^ 2 := by
      cases i <;> simp [growI, sq] <;> exact Nat.le_mul_of_pos_right M hM
    have h2 : 1 ≤ growI i M := hM.trans (le_growI i M)
    calc growL (i :: l) M = growL l (growI i M) := rfl
      _ ≤ (growI i M) ^ (2 ^ l.length) := growL_le_pow l _ h2
      _ ≤ (M ^ 2) ^ (2 ^ l.length) := Nat.pow_le_pow_left h1 _
      _ = M ^ (2 ^ (i :: l).length) := by rw [← pow_mul]; simp [pow_succ, mul_comm]

end KColoringFaster.RAM


