-- Prove2me | Definitions.hex_86.hex_94.Def_CMatch_P2A
-- name    : CMatch_P2A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:18:57.699768+00:00
-- url     : https://prove2.me/theorems/8694d3b1-766b-5d10-87a5-6b437b398e86
-- title:
--   Catalytic matching: Phase 2 (part A)
-- statement:
--   Phase 2: weight blocks from the catalyst are tested with the threshold criterion of Lemma 3.10; an isolating block yields the perfect matching of the dummy graph which is output; otherwise blocks are compressed, with a self-reduction fallback. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_28.hex_f3.Def_CMatch_LKR
import Definitions.hex_8c.hex_aa.Def_CMatch_MATH2

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General Polynomial
noncomputable def Qm (x cat : List Bool) (n n2 : ℕ) (P : OPar) (N : ℕ) : Matrix (Fin N) (Fin N) ℤ[X] :=
  fun i j =>
    if P.md = 1 ∧ ((i.val = P.mi ∧ j.val = P.mj) ∨ (i.val = P.mj ∧ j.val = P.mi)) then 0
    else if P.md = 2 ∧ (i.val = P.mi ∨ i.val = P.mj ∨ j.val = P.mi ∨ j.val = P.mj) then
      (if i = j then 1 else 0)
    else if adjM x cat n n2 P i j then
      (if i.val < j.val then monomial (wV cat n2 P i j) (aV cat n2 P i j : ℤ)
       else -monomial (wV cat n2 P j i) (aV cat n2 P j i : ℤ))
    else 0
theorem matOf_wZ (x cat : List Bool) (n n2 σ : ℕ) (P : OPar) (N : ℕ) :
    matOf N (wZ x cat n n2 σ P) = (Qm x cat n n2 P N).map (eval (2 ^ σ : ℤ)) := by
  ext i j
  simp only [matOf, wZ, wZ0, Qm, Matrix.map_apply, Fin.val_eq_val]
  split_ifs <;> simp_all [eval_monomial, pow_mul]
theorem det_wZ (x cat : List Bool) (n n2 σ : ℕ) (P : OPar) (N : ℕ) :
    (matOf N (wZ x cat n n2 σ P)).det = eval (2 ^ σ : ℤ) (Qm x cat n n2 P N).det := by
  rw [matOf_wZ, ← coe_evalRingHom, RingHom.map_det]
  rfl
def modM {N : ℕ} {α : Type*} [Zero α] [One α] (md : ℕ) (i0 j0 : Fin N) (A : Matrix (Fin N) (Fin N) α) :
    Matrix (Fin N) (Fin N) α :=
  if md = 1 then zeroE A i0 j0 else if md = 2 then idRC A i0 j0 else A
theorem Qm_map {n d : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (n2 : ℕ) (P : OPar)
    (hadj : ∀ i j : Fin (n + d), adjM x cat n n2 P i j = true ↔ (dummyG G d).Adj i j)
    (i0 j0 : Fin (n + d)) (hi : P.mi = i0) (hj : P.mj = j0) :
    (mapRingHom (Int.castRingHom ℚ)).mapMatrix (Qm x cat n n2 P (n + d)) =
      modM P.md i0 j0
        (wmat (dummyG G d) (fun i j => (aV cat n2 P i j : ℚ)) (fun i j => wV cat n2 P i j)) := by
  apply Matrix.ext; intro p q
  by_cases h1 : P.md = 1 <;> by_cases h2 : P.md = 2 <;>
    simp only [modM, h1, h2, if_true, if_false] <;>
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Qm, wmat, zeroE, idRC, hi, hj,
      Fin.val_eq_val]
  all_goals
    try unfold idRC
    try unfold zeroE
    try unfold wmat
    have hA := hadj p q
    have hA' := hadj q p
    split_ifs <;> simp_all [Polynomial.map_monomial]
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General Polynomial
theorem lg_big (n : ℕ) : 4 * n * n + 4 * n + 4 < 2 ^ gLg n := by
  unfold gLg; exact Nat.lt_pow_succ_log_self (by norm_num) _
theorem l1_monomial (W : ℕ) (c : ℤ) :
    ∑ k ∈ (monomial W c).support, |(monomial W c).coeff k| = |c| := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [support_monomial _ hc]; simp
theorem l1_neg (p : ℤ[X]) :
    ∑ k ∈ (-p).support, |(-p).coeff k| = ∑ k ∈ p.support, |p.coeff k| := by
  simp [support_neg]
theorem Qm_l1 (x cat : List Bool) (n n2 : ℕ) (P : OPar) (N m : ℕ) (hm : 1 ≤ m)
    (ha : ∀ i j, i < N → j < N → aV cat n2 P i j ≤ m) (i j : Fin N) :
    ∑ k ∈ (Qm x cat n n2 P N i j).support, |(Qm x cat n n2 P N i j).coeff k| ≤ m := by
  unfold Qm
  have h1 : ∑ k ∈ (1 : ℤ[X]).support, |(1 : ℤ[X]).coeff k| ≤ m := by
    rw [show (1 : ℤ[X]) = monomial 0 1 by simp, l1_monomial]; simp; exact_mod_cast hm
  split_ifs <;> first
    | (simp; done)
    | exact h1
    | (rw [l1_monomial]; simpa using ha _ _ (by omega) (by omega))
    | (rw [l1_neg, l1_monomial]; simpa using ha _ _ (by omega) (by omega))
    | (rw [l1_monomial]; simpa using ha _ _ j.2 i.2)
    | (rw [l1_neg, l1_monomial]; simpa using ha _ _ j.2 i.2)
    | (rw [l1_monomial]; simpa using ha _ _ i.2 j.2)
    | (rw [l1_neg, l1_monomial]; simpa using ha _ _ i.2 j.2)
theorem two_pow_N (n N : ℕ) (hN : N ≤ gN2 n) :
    (N * 2 ^ gB n + 1) ^ N < 2 ^ (gs n - 1) := by
  have hl := lg_big n
  have h1 : N + 1 ≤ 2 ^ gLg n := by unfold gN2 at hN; nlinarith
  have h2 : N * 2 ^ gB n + 1 ≤ 2 ^ (gLg n + gB n) := by
    rw [pow_add]; have : 1 ≤ 2 ^ gB n := Nat.one_le_two_pow; nlinarith
  calc (N * 2 ^ gB n + 1) ^ N ≤ (2 ^ (gLg n + gB n)) ^ N := Nat.pow_le_pow_left h2 _
    _ = 2 ^ (N * (gLg n + gB n)) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (gs n - 1) := by
        apply Nat.pow_lt_pow_right (by norm_num)
        unfold gs
        have : N * (gLg n + gB n) ≤ gN2 n * (gLg n + gB n) := Nat.mul_le_mul_right _ hN
        omega
theorem Qm_coeff (hDP : DetPolyBound) (x cat : List Bool) (n : ℕ) (P : OPar) (N : ℕ)
    (hN : N ≤ gN2 n) (ha : ∀ i j, i < N → j < N → aV cat (gN2 n) P i j ≤ 2 ^ gB n) (k : ℕ) :
    |(Qm x cat n (gN2 n) P N).det.coeff k| < 2 ^ (gs n - 1) := by
  have := hDP (Qm x cat n (gN2 n) P N) (2 ^ gB n)
    (fun i j => by exact_mod_cast Qm_l1 x cat n (gN2 n) P N (2 ^ gB n) Nat.one_le_two_pow ha i j) k
  have h2 := two_pow_N n N hN
  calc _ ≤ _ := this
    _ < _ := by exact_mod_cast h2
theorem two_le_gs (n : ℕ) : 2 ≤ gs n := by unfold gs; omega
theorem wZ_abs (x cat : List Bool) (n σ : ℕ) (P : OPar) (hww : P.ww ≤ gB n)
    (ha : ∀ i j, aV cat (gN2 n) P i j ≤ 2 ^ gB n) (i j : ℕ) :
    |wZ x cat n (gN2 n) σ P i j| ≤ 2 ^ (gB n + σ * (2 ^ gB n - 1)) := by
  have hW : ∀ p q, wV cat (gN2 n) P p q ≤ 2 ^ gB n - 1 := by
    intro p q
    have := bitsVal_lt cat P.ww (P.wb + (p * gN2 n + q) * P.wst)
    have h2 : 2 ^ P.ww ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) hww
    unfold wV; omega
  have key : ∀ p q, (aV cat (gN2 n) P p q : ℤ) * 2 ^ (σ * wV cat (gN2 n) P p q) ≤
      2 ^ (gB n + σ * (2 ^ gB n - 1)) := by
    intro p q
    rw [pow_add]
    have e1 : (aV cat (gN2 n) P p q : ℤ) ≤ 2 ^ gB n := by exact_mod_cast ha p q
    have e2 : (2 : ℤ) ^ (σ * wV cat (gN2 n) P p q) ≤ 2 ^ (σ * (2 ^ gB n - 1)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (hW p q))
    have : (0 : ℤ) ≤ 2 ^ (σ * wV cat (gN2 n) P p q) := by positivity
    nlinarith
  have hpos : (1 : ℤ) ≤ 2 ^ (gB n + σ * (2 ^ gB n - 1)) := one_le_pow₀ (by norm_num)
  unfold wZ wZ0
  have key2 : ∀ p q, |(aV cat (gN2 n) P p q : ℤ) * 2 ^ (σ * wV cat (gN2 n) P p q)| ≤
      2 ^ (gB n + σ * (2 ^ gB n - 1)) := fun p q => by
    rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by norm_num) _))]
    exact key p q
  have key3 : ∀ p q, |-((aV cat (gN2 n) P p q : ℤ) * 2 ^ (σ * wV cat (gN2 n) P p q))| ≤
      2 ^ (gB n + σ * (2 ^ gB n - 1)) := fun p q => by rw [abs_neg]; exact key2 p q
  split_ifs
  · simp
  · simpa using hpos
  · simp
  · exact key2 _ _
  · exact key3 _ _
  · simp
theorem det_wZ_lt (x cat : List Bool) (n : ℕ) (P : OPar) (N : ℕ) (hN : N ≤ gN2 n)
    (hww : P.ww ≤ gB n) (ha : ∀ i j, aV cat (gN2 n) P i j ≤ 2 ^ gB n) :
    |(matOf N (wZ x cat n (gN2 n) (gs n) P)).det| < 2 ^ gK n := by
  set E := gB n + gs n * (2 ^ gB n - 1) with hE
  have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (A := matOf N (wZ x cat n (gN2 n) (gs n) P))
    (x := (2 : ℤ) ^ E) (fun i j => wZ_abs x cat n (gs n) P hww ha i j)
  simp only [Fintype.card_fin, nsmul_eq_mul] at h1
  have hl := lg_big n
  have hf : (N.factorial : ℤ) ≤ 2 ^ (gLg n * N) := by
    have a1 : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
    have a2 : N ^ N ≤ (2 ^ gLg n) ^ N := Nat.pow_le_pow_left (by unfold gN2 at hN; nlinarith) _
    rw [pow_mul]; exact_mod_cast a1.trans a2
  have hexp : gLg n * N + E * N < gK n := by
    have hb : 1 ≤ 2 ^ gB n := Nat.one_le_two_pow
    have k1 : gLg n * N + E * N ≤ gLg n * gN2 n + E * gN2 n := by
      gcongr
    have k2 : E * gN2 n ≤ gB n * gN2 n + gs n * (gN2 n * 2 ^ gB n) := by
      rw [hE, add_mul]
      have : gs n * (2 ^ gB n - 1) * gN2 n ≤ gs n * (gN2 n * 2 ^ gB n) := by
        rw [mul_assoc, mul_comm (2 ^ gB n - 1)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      omega
    unfold gK
    nlinarith
  calc |(matOf N (wZ x cat n (gN2 n) (gs n) P)).det|
      ≤ (N.factorial : ℤ) * (2 ^ E) ^ N := h1
    _ ≤ 2 ^ (gLg n * N) * (2 ^ E) ^ N := by gcongr
    _ = 2 ^ (gLg n * N + E * N) := by rw [← pow_mul, ← pow_add]
    _ < 2 ^ gK n := pow_lt_pow_right₀ (by norm_num) hexp
theorem padic_lt {D : ℤ} {K : ℕ} (hD : D ≠ 0) (hK : |D| < 2 ^ K) : padicValInt 2 D < K := by
  have hdvd : (2 : ℤ) ^ padicValInt 2 D ∣ D := padicValInt_dvd D
  have hle : (2 : ℤ) ^ padicValInt 2 D ≤ |D| := by
    have := Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd)
    exact this
  by_contra h
  push Not at h
  have : (2 : ℤ) ^ K ≤ 2 ^ padicValInt 2 D := pow_le_pow_right₀ (by norm_num) h
  linarith
theorem detVal_eq_K {D : ℤ} {K : ℕ} (hK : |D| < 2 ^ K) : detVal K D = K ↔ D = 0 := by
  unfold detVal
  constructor
  · intro h; by_contra hD; rw [if_neg hD] at h; have := padic_lt hD hK; omega
  · intro h; simp [h]
theorem detVal_ne {D : ℤ} {K : ℕ} (hD : D ≠ 0) : detVal K D = padicValInt 2 D := by
  unfold detVal; simp [hD]
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem rg_eq_iff {a b : ℕ} (ha : a < NR) (hb : b < NR) : rg a = rg b ↔ a = b := by
  constructor
  · intro h; have := congrArg Fin.val h; rwa [rg_val ha, rg_val hb] at this
  · rintro rfl; rfl
theorem setReg_reg' (s : St NR) (r : Reg) (v : ℕ) (q : Reg) :
    (setReg s r v).reg q = if q = r then v else s.reg q := by
  by_cases h : q = r
  · subst h; simp
  · rw [setReg_reg_ne _ _ h, if_neg h]
theorem Terminates.inv {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hR : RegOK w s) (hH : HeadsOK x s) :
    Terminates x w P s (fun s' => Q s' ∧ RegOK w s' ∧ HeadsOK x s' ∧
      s'.cat.length = s.cat.length) B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, he.regOK hR, he.heads hH.1 hH.2, he.catLen⟩, ht⟩
theorem Terminates.seq' {P Q : Prog NR} {s : St NR} {M F : St NR → Prop} {B₁ B₂ B : ℕ}
    (h₁ : Terminates x w P s M B₁) (h₂ : ∀ s', M s' → Terminates x w Q s' F B₂)
    (hB : B₁ + B₂ ≤ B) : Terminates x w (.seq P Q) s F B :=
  (Terminates.seq h₁ h₂).mono (fun _ h => h) hB
theorem Terminates.ite' {c : Cond NR} {P Q : Prog NR} {s : St NR} {F : St NR → Prop} {B B' : ℕ}
    (hT : c.eval x s = true → Terminates x w P s F B)
    (hF : c.eval x s = false → Terminates x w Q s F B) (hB : B + 1 ≤ B') :
    Terminates x w (.ite c P Q) s F B' :=
  (Terminates.ite hT hF).mono (fun _ h => h) hB
theorem Terminates.op'' {o : Op NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Q (o.sem x w s)) (hB : 1 ≤ B) : Terminates x w (.op o) s Q B :=
  Terminates.op h hB
theorem Terminates.skip' {s : St NR} {Q : St NR → Prop} {B : ℕ} (h : Q s) :
    Terminates x w (.skip : Prog NR) s Q B := Terminates.skip h
theorem T_op_seq {o : Op NR} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P (o.sem x w s) Q B) : Terminates x w (.seq (.op o) P) s Q (B + 1) := by
  have := Terminates.seq (Terminates.op (x := x) (w := w) (o := o) (s := s)
    (Q := fun s' => s' = o.sem x w s) rfl le_rfl) (fun s' hs' => hs' ▸ h)
  exact this.mono (fun _ h => h) (by omega)
theorem T_op {o : Op NR} {s : St NR} {Q : St NR → Prop} (h : Q (o.sem x w s)) :
    Terminates x w (.op o) s Q 1 := Terminates.op h le_rfl
def Kp (M : Reg → Prop) (s s' : St NR) : Prop := ∀ q, ¬ M q → s'.reg q = s.reg q
theorem Kp.refl (M : Reg → Prop) (s : St NR) : Kp M s s := fun _ _ => rfl
theorem Kp.trans {M : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : Kp M s₁ s₂) (h₂ : Kp M s₂ s₃) :
    Kp M s₁ s₃ := fun q hq => (h₂ q hq).trans (h₁ q hq)
theorem Kp.setReg {M : Reg → Prop} {s₁ s₂ : St NR} (h : Kp M s₁ s₂) {r : Reg} (hr : M r) (v : ℕ) :
    Kp M s₁ (setReg s₂ r v) := fun q hq => by
  have hne : q ≠ r := by rintro rfl; exact hq hr
  rw [setReg_reg_ne _ _ hne]; exact h q hq
theorem Kp.mono {M M' : Reg → Prop} {s₁ s₂ : St NR} (h : Kp M s₁ s₂) (hM : ∀ q, M q → M' q) :
    Kp M' s₁ s₂ := fun q hq => h q (fun h' => hq (hM q h'))
theorem Kp.of_frame {M S : Reg → Prop} {s s' : St NR} (h : ∀ q, ¬ S q → s'.reg q = s.reg q)
    (hS : ∀ q, S q → M q) : Kp M s s' := fun q hq => h q (fun h' => hq (hS q h'))
theorem forUpE {i n : Reg} {body : Prog NR} (I : ℕ → St NR → Prop) (N B : ℕ)
    (hN : N < 2 ^ w) (hin : i ≠ n)
    (hbody : ∀ k s, k < N → I k s → s.reg i = k → s.reg n = N →
      Terminates x w body s (fun s' => I (k + 1) (setReg s' i (k + 1)) ∧ s'.reg i = k ∧
        s'.reg n = N) B) :
    ∀ s, I 0 s → s.reg i = 0 → s.reg n = N →
      Terminates x w (forUp i n body) s (fun s' => I N s' ∧ s'.reg i = N ∧ s'.reg n = N)
        ((N + 1) * (B + 2)) := by
  intro s hI hi hn
  have key := Terminates.loop (x := x) (w := w) (c := .lt i n) (p := .seq body (.op (.inc i)))
    (fun s => ∃ k, k ≤ N ∧ I k s ∧ s.reg i = k ∧ s.reg n = N) (fun s => N - s.reg i) (B + 1)
    (by
      rintro s ⟨k, hk, hIk, hik, hnk⟩ hc
      simp only [Cond.eval, decide_eq_true_eq] at hc
      have hkN : k < N := by omega
      have h1 := hbody k s hkN hIk hik hnk
      refine (Terminates.seq h1 (fun s' hs' => Terminates.op ?_ le_rfl)).mono (fun s' h => h) le_rfl
      obtain ⟨hI', hi', hn'⟩ := hs'
      have he : Op.sem x w (.inc i) s' = setReg s' i (k + 1) := by
        simp [Op.sem, hi', Nat.mod_eq_of_lt (show k + 1 < 2 ^ w by omega)]
      rw [he]
      refine ⟨⟨k + 1, by omega, hI', ?_, ?_⟩, ?_⟩
      · simp
      · rw [setReg_reg_ne _ _ (Ne.symm hin)]; exact hn'
      · simp; omega)
    s ⟨0, Nat.zero_le _, hI, hi, hn⟩
  refine key.mono ?_ ?_
  · rintro s' ⟨⟨k, hk, hIk, hik, hnk⟩, hc⟩
    simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
    have : k = N := by omega
    subst this
    exact ⟨hIk, hik, hnk⟩
  · simp [hi]
def forC (i n : Reg) (body : Prog NR) : Prog NR := .seq (.op (.clr i)) (forUp i n body)
theorem forC_spec {i n : Reg} {body : Prog NR} (I : ℕ → St NR → Prop) (N B : ℕ)
    (hN : N < 2 ^ w) (hin : i ≠ n)
    (hbody : ∀ k s, k < N → I k s → s.reg i = k → s.reg n = N →
      Terminates x w body s (fun s' => I (k + 1) (setReg s' i (k + 1)) ∧ s'.reg i = k ∧
        s'.reg n = N) B)
    (s : St NR) (hI : I 0 (setReg s i 0)) (hn : s.reg n = N) :
    Terminates x w (forC i n body) s (fun s' => I N s' ∧ s'.reg i = N ∧ s'.reg n = N)
      ((N + 1) * (B + 2) + 1) := by
  refine Terminates.seq' (Terminates.op (Q := fun s' => s' = setReg s i 0) rfl le_rfl) ?_
    (B₂ := (N + 1) * (B + 2)) (by omega)
  rintro s' rfl
  exact forUpE I N B hN hin hbody _ hI (by simp) (by rw [setReg_reg_ne _ _ (Ne.symm hin)]; exact hn)
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
def Bb (L C w n : ℕ) : ℕ := 2 ^ gB n + L + C + gK n + w + 16
theorem pc_eq (n L C w k : ℕ) : pc n L C w k = Bb L C w n ^ k := rfl
theorem two_b_eq (n : ℕ) : 2 ^ gB n = (2 ^ gLg n) ^ 8 := by
  unfold gB; rw [← pow_mul, mul_comm]
structure Sz (n L C w : ℕ) : Prop where
  b16 : 16 ≤ Bb L C w n
  hb : 2 ^ gB n ≤ Bb L C w n
  hC : C ≤ Bb L C w n
  hK : gK n ≤ Bb L C w n
  hw : w ≤ Bb L C w n
  hL : L ≤ Bb L C w n
  hS : 2 * gS n + 2 ≤ 2 ^ gB n
  hN2 : gN2 n + 3 ≤ 2 ^ gB n
  hLT : n * n + n + 1 ≤ 2 ^ gLg n
  hsK : gs n ≤ gK n
  hbb : gB n ≤ 2 ^ gB n
  hlb : gLg n ≤ gB n
  hlg1 : 1 ≤ gLg n
  hLC : L ≤ C
  hw2 : (2 ^ gB n + C + gK n + 16) ^ 8 < 2 ^ w
theorem sz_of (n L C w : ℕ) (hn : 1 ≤ n) (hLn : L = n + 1 + n * n) (hU : gU n ≤ C)
    (hW : WideOK n C w) : Sz n L C w := by
  have hl := P2.lg_big n
  have hT : 1 ≤ 2 ^ gLg n := Nat.one_le_two_pow
  have hT8 : 2 ^ gLg n ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by unfold gB; omega)
  have hT2 : 2 ^ gLg n * 2 ^ gLg n ≤ 2 ^ gB n := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold gB; omega)
  have hbb : gB n ≤ 2 ^ gB n := (Nat.lt_two_pow_self).le
  have hlg1 : 1 ≤ gLg n := by unfold gLg; omega
  refine ⟨by unfold Bb; omega, by unfold Bb; omega, by unfold Bb; omega, by unfold Bb; omega,
    by unfold Bb; omega, by unfold Bb; omega, ?_, ?_, ?_, ?_, hbb, by unfold gB; omega, hlg1, ?_, hW⟩
  · have h5 : (4*n*n+4*n+5)*(4*n*n+4*n+5) ≤ 2 ^ gLg n * 2 ^ gLg n := Nat.mul_le_mul hl hl
    unfold gS gN2; nlinarith
  · unfold gN2; nlinarith
  · nlinarith
  · have := Nat.le_mul_of_pos_right (gs n) (show 0 < gN2 n * 2 ^ gB n + 1 by omega)
    unfold gK; omega
  · have : gESZ n ≤ gU n := by unfold gU; omega
    have h2 : 64 * (gN2 n + 3) ^ 3 * (gK n + 1) ≥ n + 1 + n * n := by
      unfold gN2
      have : (2 * n + 3) ^ 3 ≥ n + 1 + n * n := by nlinarith
      nlinarith
    unfold gESZ at this; omega
theorem Sz.lt_w {n L C w : ℕ} (h : Sz n L C w) {v : ℕ}
    (hv : v ≤ (2 ^ gB n + C + gK n + 16) ^ 8) : v < 2 ^ w := lt_of_le_of_lt hv h.hw2
theorem Sz.base_le {n L C w : ℕ} (_h : Sz n L C w) : 1 ≤ 2 ^ gB n + C + gK n + 16 :=
  le_trans (by norm_num) (Nat.le_add_left 16 (2 ^ gB n + C + gK n))
theorem Sz.pow_le {n L C w : ℕ} (h : Sz n L C w) (k : ℕ) (hk : k ≤ 8) :
    (2 ^ gB n + C + gK n + 16) ^ k ≤ (2 ^ gB n + C + gK n + 16) ^ 8 :=
  Nat.pow_le_pow_right h.base_le hk
theorem Bb_pow_mono {n L C w : ℕ} (h : Sz n L C w) {k k' : ℕ} (hk : k ≤ k') :
    Bb L C w n ^ k ≤ Bb L C w n ^ k' := Nat.pow_le_pow_right (by have := h.b16; omega) hk
theorem rk_cost_le {n L C w N : ℕ} (h : Sz n L C w) (hN : N ≤ gN2 n) :
    rkCost N (gK n) (C + w + entCost L C w + 2) ≤ Bb L C w n ^ 35 := by
  have hN2 : N + 2 ≤ Bb L C w n := by have := h.hN2; have := h.hb; omega
  have hK2 : gK n + 2 ≤ Bb L C w n := by unfold Bb; generalize 2 ^ gB n = T; omega
  have hm : C + w + entCost L C w + 2 ≤ 1002 * Bb L C w n := by
    unfold entCost Bb; generalize 2 ^ gB n = T; omega
  have h16 := h.b16
  unfold rkCost engCost
  generalize Bb L C w n = B at *
  calc 1000 * (N + 2) * (gK n + 2) *
        (1000000 * (N + 2) ^ 16 * (gK n + 2) ^ 3 * (200 * (N + 2) * (C + w + entCost L C w + 2)))
      ≤ 1000 * B * B * (1000000 * B ^ 16 * B ^ 3 * (200 * B * (1002 * B))) := by gcongr
    _ = 200400000000000 * B ^ 23 := by ring
    _ ≤ 16 ^ 12 * B ^ 23 := by gcongr; norm_num
    _ ≤ B ^ 12 * B ^ 23 := by gcongr
    _ = B ^ 35 := by ring
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General Polynomial
noncomputable def DZ (x cat : List Bool) (n : ℕ) (P : OPar) (md i j : ℕ) : ℤ :=
  (matOf P.N (wZ x cat n (gN2 n) (gs n) { P with md := md, mi := i, mj := j })).det
def thrZ (x cat : List Bool) (n : ℕ) (P : OPar) (i j : ℕ) : Prop :=
  DZ x cat n P 1 i j ≠ 0 ∧ DZ x cat n P 2 i j ≠ 0 ∧
  padicValInt 2 (DZ x cat n P 1 i j) / gs n =
    padicValInt 2 (DZ x cat n P 2 i j) / gs n + 2 * wV cat (gN2 n) P i j
def inMZ (x cat : List Bool) (n : ℕ) (P : OPar) (i j : ℕ) : Prop :=
  adjM x cat n (gN2 n) P i j = true ∧
  ¬ (DZ x cat n P 1 i j ≠ 0 ∧
     padicValInt 2 (DZ x cat n P 1 i j) / gs n = padicValInt 2 (DZ x cat n P 0 0 0) / gs n)
theorem kG_true {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (k : ℕ → ℕ → Bool)
    (hk : ∀ a b, k a b = true) : kG G d k = dummyG G d := by
  ext p q; simp [kG, dummyG, hk]
theorem keepM_mf0 {cat : List Bool} {n2 : ℕ} {P : OPar} (h : P.mf = 0) (a b : ℕ) :
    keepM cat n2 P a b = true := by simp [keepM, h]
structure GoodH {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (d : ℕ) (P : OPar) : Prop where
  hx : x = graphBits G
  hN : P.N = n + d
  hd : P.d = d
  hdn : d ≤ n
  hmf : P.mf = 0
  hpe : P.pe = 0
  hzf : P.zf = 0
  hww : P.ww ≤ gB n
  ha1 : ∀ i j, i < P.N → j < P.N → 1 ≤ aV cat (gN2 n) P i j
  ha2 : ∀ i j, aV cat (gN2 n) P i j ≤ 2 ^ gB n
  hrk : (M1 x cat n P).rank = n + d
theorem poly_map_eq_zero (p : ℤ[X]) : p.map (Int.castRingHom ℚ) = 0 ↔ p = 0 :=
  Polynomial.map_eq_zero_iff (RingHom.injective_int _)
theorem ntd_map (p : ℤ[X]) : (p.map (Int.castRingHom ℚ)).natTrailingDegree = p.natTrailingDegree := by
  unfold natTrailingDegree trailingDegree
  rw [support_map_of_injective _ (RingHom.injective_int _)]
section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (x cat : List Bool) (d : ℕ)
theorem adj_bridge (hB : Bridge1) (P : OPar) (hx : x = graphBits G) (hN : P.N = n + d) (hd : P.d = d)
    (hmf : P.mf = 0) (hpe : P.pe = 0) (hzf : P.zf = 0)
    (ha1 : ∀ i j, i < P.N → j < P.N → 1 ≤ aV cat (gN2 n) P i j) :
    (∀ i j : Fin (n + d), adjM x cat n (gN2 n) P i j = true ↔ (dummyG G d).Adj i j) ∧
    (tmat (dummyG G d) (fun i j => (aV cat (gN2 n) P i.val j.val : ℚ))).rank = (M1 x cat n P).rank := by
  obtain ⟨N, dd, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, mi, mj⟩ := P
  simp only at hN hd hmf hpe hzf ha1 ⊢
  subst hN hd hmf hpe hzf
  have hBr := hB G x cat ⟨n + dd, dd, sb, st, sw, sp, 0, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩
    rfl hx (by simp)
  simp only [ne_eq, not_true_eq_false, false_and, dite_false] at hBr
  rw [kG_true G dd _ (fun a b => keepM_mf0 rfl a b)] at hBr
  refine ⟨fun i j => ?_, by rw [← hBr]⟩
  have e := congrFun (congrFun hBr i) j
  simp only [M1, matOf, Matrix.map_apply, tutteZ, tmat, ne_eq, not_true_eq_false, false_and,
    if_false] at e
  generalize (⟨n + dd, dd, sb, st, sw, sp, 0, pi, py, 0, zu, 0, mb, mst, wb, wst, ww, md, mi, mj⟩ : OPar)
    = P0 at e ha1 ⊢
  have hpos : ∀ p q : Fin (n + dd), (1 : ℚ) ≤ (aV cat (gN2 n) P0 p q : ℚ) :=
    fun p q => by exact_mod_cast ha1 p q p.2 q.2
  have hirr : ¬ (dummyG G dd).Adj i i := (dummyG G dd).loopless.irrefl i
  rcases lt_trichotomy i j with h | h | h
  · have h' : (i : ℕ) < j := h
    have hp := hpos i j
    by_cases ha : (dummyG G dd).Adj i j <;> by_cases hb : adjM x cat n (gN2 n) P0 i j = true
    · simp only [ha, hb]
    · exfalso; simp only [ha, hb, h, h', if_true, if_false, Bool.false_eq_true] at e
      push_cast at e; linarith
    · exfalso; simp only [ha, hb, h, h', if_true, if_false] at e
      push_cast at e; linarith
    · simp only [ha, hb, Bool.false_eq_true]
  · subst h
    have hp := hpos i i
    by_cases hb : adjM x cat n (gN2 n) P0 i i = true
    · exfalso; simp only [hirr, hb, lt_irrefl, if_true, if_false] at e
      push_cast at e; linarith
    · simp only [hirr, hb, Bool.false_eq_true]
  · have h' : ¬ (i : ℕ) < j := by have : (j : ℕ) < i := h; omega
    have h2 : ¬ i < j := fun h3 => h' h3
    have hp := hpos j i
    by_cases ha : (dummyG G dd).Adj i j <;> by_cases hb : adjM x cat n (gN2 n) P0 i j = true
    · simp only [ha, hb]
    · exfalso; simp only [ha, hb, h2, h', if_true, if_false, Bool.false_eq_true] at e
      push_cast at e; linarith
    · exfalso; simp only [ha, hb, h2, h', if_true, if_false] at e
      push_cast at e; linarith
    · simp only [ha, hb, Bool.false_eq_true]
theorem dz_poly (hDP : DetPolyBound) (hT : TdegViaEval) (P : OPar) (hN : P.N = n + d)
    (hdn : d ≤ n)
    (hadj : ∀ i j : Fin (n + d), adjM x cat n (gN2 n) P i j = true ↔ (dummyG G d).Adj i j)
    (ha2 : ∀ i j, aV cat (gN2 n) P i j ≤ 2 ^ gB n) (md : ℕ) (i j : Fin (n + d)) :
    (DZ x cat n P md i j = 0 ↔ (modM md i j (wmat (dummyG G d) (fun p q => (aV cat (gN2 n) P p q : ℚ))
        (fun p q => wV cat (gN2 n) P p q))).det = 0) ∧
    (DZ x cat n P md i j ≠ 0 → padicValInt 2 (DZ x cat n P md i j) / gs n =
      (modM md i j (wmat (dummyG G d) (fun p q => (aV cat (gN2 n) P p q : ℚ))
        (fun p q => wV cat (gN2 n) P p q))).det.natTrailingDegree) := by
  obtain ⟨N, dd, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md', mi, mj⟩ := P
  simp only at hN
  subst hN
  set P' : OPar := ⟨n + d, dd, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md, i, j⟩
  have hD : DZ x cat n ⟨n + d, dd, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md', mi, mj⟩
      md i j = eval (2 ^ gs n : ℤ) (Qm x cat n (gN2 n) P' (n + d)).det := by
    unfold DZ; rw [det_wZ]
  have hmap := Qm_map G x cat (gN2 n) P' (fun p q => hadj p q) i j rfl rfl
  have hA : (modM md i j (wmat (dummyG G d) (fun p q => (aV cat (gN2 n)
        ⟨n + d, dd, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md', mi, mj⟩ p q : ℚ))
        (fun p q => wV cat (gN2 n)
          ⟨n + d, dd, sb, st, sw, sp, pe, pi, py, zf, zu, mf, mb, mst, wb, wst, ww, md', mi, mj⟩ p q))).det =
      (Qm x cat n (gN2 n) P' (n + d)).det.map (Int.castRingHom ℚ) := by
    have h1 := congrArg Matrix.det hmap
    rw [← RingHom.map_det] at h1
    exact h1.symm
  have hN2 : n + d ≤ gN2 n := by unfold gN2; omega
  have hc := Qm_coeff hDP x cat n P' (n + d) hN2 (fun p q _ _ => ha2 p q)
  obtain ⟨t1, t2, -⟩ := hT _ (gs n) (two_le_gs n) hc
  rw [hA, hD]
  constructor
  · rw [poly_map_eq_zero]; exact t1
  · intro hne
    rw [ntd_map]
    apply t2
    intro h0; apply hne; rw [h0]; simp
theorem modM_one {N : ℕ} {α : Type*} [Zero α] [One α] (i j : Fin N) (A : Matrix (Fin N) (Fin N) α) :
    modM 1 i j A = zeroE A i j := by simp [modM]
theorem modM_two {N : ℕ} {α : Type*} [Zero α] [One α] (i j : Fin N) (A : Matrix (Fin N) (Fin N) α) :
    modM 2 i j A = idRC A i j := by simp [modM]
theorem modM_zero {N : ℕ} {α : Type*} [Zero α] [One α] (i j : Fin N) (A : Matrix (Fin N) (Fin N) α) :
    modM 0 i j A = A := by simp [modM]
theorem thr_iff (hDP : DetPolyBound) (hT : TdegViaEval) (P : OPar) (hN : P.N = n + d)
    (hdn : d ≤ n)
    (hadj : ∀ i j : Fin (n + d), adjM x cat n (gN2 n) P i j = true ↔ (dummyG G d).Adj i j)
    (ha2 : ∀ i j, aV cat (gN2 n) P i j ≤ 2 ^ gB n) (i j : Fin (n + d)) :
    thr (dummyG G d) (fun p q => (aV cat (gN2 n) P p q : ℚ)) (fun p q => wV cat (gN2 n) P p q) i j ↔
      thrZ x cat n P i j := by
  obtain ⟨z1, v1⟩ := dz_poly G x cat d hDP hT P hN hdn hadj ha2 1 i j
  obtain ⟨z2, v2⟩ := dz_poly G x cat d hDP hT P hN hdn hadj ha2 2 i j
  rw [modM_one] at z1 v1
  rw [modM_two] at z2 v2
  unfold thr thrZ
  constructor
  · rintro ⟨a, b, c⟩
    have hz1 : DZ x cat n P 1 i j ≠ 0 := fun h => a (z1.1 h)
    have hz2 : DZ x cat n P 2 i j ≠ 0 := fun h => b (z2.1 h)
    exact ⟨hz1, hz2, by rw [v1 hz1, v2 hz2]; exact c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨fun h => a (z1.2 h), fun h => b (z2.2 h), by rw [← v1 a, ← v2 b]; exact c⟩
theorem dz0_ne (hDP : DetPolyBound) (hT : TdegViaEval) (P : OPar) (hN : P.N = n + d)
    (hdn : d ≤ n) (hn : 0 < n + d)
    (hadj : ∀ i j : Fin (n + d), adjM x cat n (gN2 n) P i j = true ↔ (dummyG G d).Adj i j)
    (ha2 : ∀ i j, aV cat (gN2 n) P i j ≤ 2 ^ gB n)
    (hrk : (tmat (dummyG G d) (fun i j => (aV cat (gN2 n) P i.val j.val : ℚ))).rank = n + d) :
    DZ x cat n P 0 0 0 ≠ 0 := by
  obtain ⟨z0, -⟩ := dz_poly G x cat d hDP hT P hN hdn hadj ha2 0 ⟨0, hn⟩ ⟨0, hn⟩
  rw [modM_zero] at z0
  intro h
  have h1 := z0.1 h
  have h2 := det_ne_zero_of_rank _ hrk
  apply h2
  rw [← tmat_eq_eval _ _ (fun p q => wV cat (gN2 n) P p q), ← RingHom.map_det, h1]
  simp
theorem inM_iff (hDP : DetPolyBound) (hT : TdegViaEval) (P : OPar) (hN : P.N = n + d)
    (hdn : d ≤ n) (hn : 0 < n + d)
    (hadj : ∀ i j : Fin (n + d), adjM x cat n (gN2 n) P i j = true ↔ (dummyG G d).Adj i j)
    (ha2 : ∀ i j, aV cat (gN2 n) P i j ≤ 2 ^ gB n) (hD0 : DZ x cat n P 0 0 0 ≠ 0)
    (i j : Fin (n + d)) :
    inM (dummyG G d) (fun p q => (aV cat (gN2 n) P p q : ℚ)) (fun p q => wV cat (gN2 n) P p q) i j ↔
      inMZ x cat n P i j := by
  obtain ⟨z1, v1⟩ := dz_poly G x cat d hDP hT P hN hdn hadj ha2 1 i j
  obtain ⟨-, v0⟩ := dz_poly G x cat d hDP hT P hN hdn hadj ha2 0 ⟨0, hn⟩ ⟨0, hn⟩
  rw [modM_one] at z1 v1
  rw [modM_zero] at v0
  have v0' := v0 hD0
  unfold inM inMZ
  rw [hadj i j]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨a, fun ⟨c, e⟩ => b ⟨fun h => c (z1.2 h), ?_⟩⟩
    rw [← v1 c]; rw [e]; exact v0'
  · rintro ⟨a, b⟩
    refine ⟨a, fun ⟨c, e⟩ => b ⟨fun h => c (z1.1 h), ?_⟩⟩
    have hc : DZ x cat n P 1 i j ≠ 0 := fun h => c (z1.1 h)
    rw [v1 hc, e]; exact v0'.symm
theorem good_pm (hB : Bridge1) (hP2 : Phase2Dichotomy) (hDP : DetPolyBound) (hT : TdegViaEval)
    (P : OPar) (hG : GoodH G x cat d P) (hn : 1 ≤ n)
    (hno : ∀ i j, i < j → j < n + d → adjM x cat n (gN2 n) P i j = true → ¬ thrZ x cat n P i j) :
    IsPMPairs (dummyG G d) (fun p q : Fin (n + d) => p < q ∧ inMZ x cat n P p.val q.val) := by
  obtain ⟨hx, hN, hd, hdn, hmf, hpe, hzf, hww, ha1, ha2, hrk⟩ := hG
  obtain ⟨hadj, hrk'⟩ := adj_bridge G x cat d hB P hx hN hd hmf hpe hzf ha1
  rw [hrk] at hrk'
  have hn0 : 0 < n + d := by omega
  have hD0 := dz0_ne G x cat d hDP hT P hN hdn hn0 hadj ha2 hrk'
  have key := hP2 (dummyG G d) (fun p q => (aV cat (gN2 n) P p q : ℚ)) (fun p q => wV cat (gN2 n) P p q)
    (fun i j hij _ => by
      have := ha1 i j (by rw [hN]; exact i.2) (by rw [hN]; exact j.2)
      exact_mod_cast (show (aV cat (gN2 n) P i j : ℚ) ≠ 0 by positivity))
    hrk' (fun i j hij hadjij => by
      rw [thr_iff G x cat d hDP hT P hN hdn hadj ha2]
      exact hno i j hij j.2 ((hadj i j).2 hadjij))
  have e : (fun p q : Fin (n + d) => p < q ∧
      inM (dummyG G d) (fun p q => (aV cat (gN2 n) P p q : ℚ)) (fun p q => wV cat (gN2 n) P p q) p q) =
      (fun p q : Fin (n + d) => p < q ∧ inMZ x cat n P p.val q.val) := by
    funext p q; rw [inM_iff G x cat d hDP hT P hN hdn hn0 hadj ha2 hD0]
  rw [← e]; exact key
end
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def adjP (L : LibOps) (ri rj out t : Reg) (cb : ℕ) : Prog NR :=
  .ite (.lt ri RN)
    (.ite (.lt rj RN)
      (.seq (L.mul t ri RN cb) (.seq (.op (.add t rj)) (.seq (.op (.add t RN))
        (.seq (.op (.inc t)) (.seq (.op (.inc t)) (L.readIn out t cb))))))
      (.seq (.op (.clr out)) (.ite (.lt rj RDim) (.op (.inc out)) .skip)))
    (.seq (.op (.clr out)) (.ite (.lt ri RDim) (.ite (.lt rj RN) (.op (.inc out)) .skip) .skip))
def dvP (L : LibOps) (R : RankOps) (ent2 : EntCode) (md : ℕ) (ri rj out : Reg) (cb : ℕ) : Prog NR :=
  .seq (L.setK RMd md cb) (.seq (.op (.mov RMi ri)) (.seq (.op (.mov RMj rj)) (R.vdet ent2 oScr out cb)))
theorem lt_NR {k : ℕ} (h : k < 512) : k < NR := h
theorem fixed_lt {k : ℕ} (hk : k < 64) : (rg k).val < 64 := by rw [rg_val (lt_NR (by omega))]; exact hk
theorem not_scr_of_lt {q : Reg} {cb k : ℕ} (h : q.val < cb) : ¬ Scr cb k q := by
  unfold Scr; omega
theorem RN_val : RN.val = 1 := rfl
theorem det_matOf_congr {N N' : ℕ} (h : N = N') (M : ℕ → ℕ → ℤ) :
    (matOf N M).det = (matOf N' M).det := by subst h; rfl
theorem setReg_setReg (s : St NR) (r : Reg) (a b : ℕ) : setReg (setReg s r a) r b = setReg s r b := by
  simp [setReg]
theorem post_set {cb : ℕ} (s : St NR) (out t : Reg) (v : ℕ) (hR : RegOK w s) (hH : HeadsOK x s)
    (hq : out = out) (hv : v < 2 ^ w) :
    Kp (fun q => q = out ∨ q = t ∨ Scr cb libScr q) s (setReg s out v) ∧ (setReg s out v).cat = s.cat ∧
      (setReg s out v).out = s.out ∧ RegOK w (setReg s out v) ∧ HeadsOK x (setReg s out v) :=
  ⟨(Kp.refl _ s).setReg (Or.inl rfl) v, rfl, rfl, hR.setReg hv, hH⟩
theorem RDim_val : RDim.val = 16 := rfl
theorem adjP_spec (L : LibOps) (hL : LibOK L) (n d : ℕ) (ri rj out t : Reg) (cb : ℕ) (s : St NR)
    (hcb : 64 ≤ cb) (hcb2 : cb + libScr ≤ NR)
    (hloc : ∀ q ∈ [ri, rj, out, t], 64 ≤ q.val ∧ q.val < cb) (hot : out ≠ t) (hor : out ≠ ri)
    (hoj : out ≠ rj) (hti : t ≠ ri)
    (htj : t ≠ rj)
    (hR : RegOK w s) (hH : HeadsOK x s) (hw1 : 1 ≤ w) (hn : s.reg RN = n) (hD : s.reg RDim = n + d)
    (hx : x.length = n + 1 + n * n) (hbig : 4 * (x.length + 2) * (x.length + 2) < 2 ^ w) :
    Terminates x w (adjP L ri rj out t cb) s
      (fun s' => s'.reg out = (if adjX x n d (s.reg ri) (s.reg rj) then 1 else 0) ∧
        Kp (fun q => q = out ∨ q = t ∨ Scr cb libScr q) s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
        RegOK w s' ∧ HeadsOK x s')
      (20 * (w + 2) + 10 * (2 * x.length + 6) + 20) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hloc
  obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, ⟨ho1, ho2⟩, ⟨ht1, ht2⟩⟩ := hloc
  have hRN : RN.val < cb := by rw [RN_val]; omega
  have hRD : RDim.val < cb := by rw [RDim_val]; omega
  have hne : ∀ q : Reg, q.val < 64 → ∀ r : Reg, 64 ≤ r.val → q ≠ r := by
    intro q hq r hr h; subst h; omega
  have hp : 0 < 2 ^ w := by positivity
  have hLw : x.length + 2 < 2 ^ w := by nlinarith
  have hRi : ∀ q : Reg, q.val < cb → ¬ Scr cb libScr q := fun q h => not_scr_of_lt h
  have hih := hH.1
  unfold adjP
  refine Terminates.ite' (B := 20 * (w + 2) + 10 * (2 * x.length + 6) + 19) (fun hc1 => ?_)
    (fun hc1 => ?_) (by omega)
  · simp only [Cond.eval, decide_eq_true_eq, hn] at hc1
    refine Terminates.ite' (B := 20 * (w + 2) + 10 * (2 * x.length + 6) + 18) (fun hc2 => ?_)
      (fun hc2 => ?_) le_rfl
    · simp only [Cond.eval, decide_eq_true_eq, hn] at hc2
      have hov : 2 * (s.reg ri * s.reg RN) < 2 ^ w := by
        rw [hn]
        have : s.reg ri * n ≤ x.length := by rw [hx]; nlinarith
        nlinarith
      refine Terminates.seq' (Terminates.inv (hL.mul x w t ri RN cb s hcb2 (hRi _ ht2) (hRi _ hi2)
        (hRi _ hRN) hR hov) hR hH) (fun s1 hs1 => ?_) (B₂ := 4 + 10 * (2 * x.length + 4)) (by omega)
      obtain ⟨⟨h1t, ⟨h1f, h1c, h1o⟩, -⟩, h1R, h1H, -⟩ := hs1
      have e1 : ∀ q : Reg, q ≠ t → q.val < cb → s1.reg q = s.reg q := fun q hq hq2 =>
        h1f q (by rintro (h | h); exact hq h; exact hRi _ hq2 h)
      have hj1 : s1.reg rj = s.reg rj := e1 _ (Ne.symm htj) hj2
      have hN1 : s1.reg RN = n := by rw [e1 _ (hne _ (by rw [RN_val]; omega) _ ht1) hRN, hn]
      refine (T_op_seq (T_op_seq (T_op_seq (T_op_seq (B := 10 * (2 * x.length + 4)) ?_)))).mono
        (fun _ h => h) (by omega)
      set s2 := Op.sem x w (.inc t) (Op.sem x w (.inc t) (Op.sem x w (.add t RN)
        (Op.sem x w (.add t rj) s1))) with hs2
      have hpv : s.reg ri * n + s.reg rj + n + 2 ≤ x.length + 1 := by
        rw [hx]; nlinarith
      have h2t : s2.reg t = n + 2 + s.reg ri * n + s.reg rj := by
        have hne1 : RN ≠ t := hne _ (by rw [RN_val]; omega) _ ht1
        simp only [hs2, Op.sem, setReg_reg_self, setReg_reg_ne _ _ (Ne.symm htj),
          setReg_reg_ne _ _ hne1, h1t, hj1, hN1]
        rw [hn] at *
        have a1 : (s.reg ri * n + s.reg rj) % 2 ^ w = s.reg ri * n + s.reg rj :=
          Nat.mod_eq_of_lt (by omega)
        have a2 : (s.reg ri * n + s.reg rj + n) % 2 ^ w = s.reg ri * n + s.reg rj + n :=
          Nat.mod_eq_of_lt (by omega)
        have a3 : (s.reg ri * n + s.reg rj + n + 1) % 2 ^ w = s.reg ri * n + s.reg rj + n + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have a4 : (s.reg ri * n + s.reg rj + n + 1 + 1) % 2 ^ w = s.reg ri * n + s.reg rj + n + 1 + 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [a1, a2, a3, a4]
        ring
      have e2 : ∀ q : Reg, q ≠ t → s2.reg q = s1.reg q := fun q hq => by
        simp only [hs2, Op.sem, setReg_reg_ne _ _ hq]
      have h2R : RegOK w s2 := by simp only [hs2]; exact ((h1R.sem _).sem _ |>.sem _).sem _
      have h2ih : s2.ih = s1.ih := by simp [hs2, Op.sem]
      refine (Terminates.inv (hL.readIn x w out t cb s2 hcb2 (hRi _ ho2) (hRi _ ht2) h2R hw1
        (by rw [h2ih]; exact h1H.1) (by rw [h2t]; omega)) h2R ?_).mono ?_
        (by rw [h2ih, h2t]; have := h1H.1; omega)
      · exact ⟨by rw [h2ih]; exact h1H.1, by simp only [hs2, Op.sem]; exact h1H.2⟩
      · rintro s3 ⟨⟨h3o, ⟨h3f, h3c, h3oo⟩, -, -⟩, h3R, h3H, -⟩
        refine ⟨?_, ?_, ?_, ?_, h3R, h3H⟩
        · rw [h3o, h2t]; unfold adjX; rw [if_pos (And.intro hc1 hc2)]
        · intro q hq
          simp only [not_or] at hq
          rw [h3f q (by rintro (h | h); exact hq.1 h; exact hq.2.2 h), e2 q hq.2.1,
            h1f q (by rintro (h | h); exact hq.2.1 h; exact hq.2.2 h)]
        · rw [h3c]; simp only [hs2, Op.sem, setReg_cat]; exact h1c
        · rw [h3oo]; simp only [hs2, Op.sem, setReg_out]; exact h1o
    · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, hn] at hc2
      have hval : adjX x n d (s.reg ri) (s.reg rj) = decide (s.reg rj < n + d) := by
        unfold adjX; rw [if_neg (by omega)]; simp only [decide_eq_decide]; omega
      refine (T_op_seq (Terminates.ite' (B := 1) (fun hc3 => T_op ?_)
        (fun hc3 => Terminates.skip' ?_) le_rfl)).mono (fun _ h => h) (by omega)
      · simp only [Cond.eval, decide_eq_true_eq, Op.sem, setReg_reg_ne _ _ hoj.symm,
          setReg_reg_ne _ _ (hne _ (by rw [RDim_val]; omega) _ ho1), hD] at hc3
        simp only [Op.sem, setReg_setReg, setReg_reg_self, zero_add, Nat.one_mod_two_pow hw1]
        refine ⟨by rw [hval, decide_eq_true hc3]; rfl, post_set _ _ _ _ hR hH rfl (by omega)⟩
      · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, Op.sem, setReg_reg_ne _ _ hoj.symm,
          setReg_reg_ne _ _ (hne _ (by rw [RDim_val]; omega) _ ho1), hD] at hc3
        simp only [Op.sem, setReg_reg_self]
        refine ⟨by rw [hval, decide_eq_false (by omega)]; rfl, post_set _ _ _ _ hR hH rfl hp⟩
  · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, hn] at hc1
    refine (T_op_seq (Terminates.ite' (B := 2) (fun hc3 => Terminates.ite' (B := 1)
      (fun hc4 => T_op ?_) (fun hc4 => Terminates.skip' ?_) le_rfl)
      (fun hc3 => Terminates.skip' ?_) le_rfl)).mono (fun _ h => h) (by omega)
    · simp only [Cond.eval, decide_eq_true_eq, Op.sem, setReg_reg_ne _ _ hor.symm,
        setReg_reg_ne _ _ (hne _ (by rw [RDim_val]; omega) _ ho1), hD] at hc3
      simp only [Cond.eval, decide_eq_true_eq, Op.sem, setReg_reg_ne _ _ hoj.symm,
        setReg_reg_ne _ _ (hne _ (by rw [RN_val]; omega) _ ho1), hn] at hc4
      have hval : adjX x n d (s.reg ri) (s.reg rj) = true := by
        unfold adjX; rw [if_neg (by omega)]; simp only [decide_eq_true_eq]; omega
      simp only [Op.sem, setReg_setReg, setReg_reg_self, zero_add, Nat.one_mod_two_pow hw1]
      refine ⟨by rw [hval]; rfl, post_set _ _ _ _ hR hH rfl (by omega)⟩
    · simp only [Cond.eval, decide_eq_true_eq, Op.sem, setReg_reg_ne _ _ hor.symm,
        setReg_reg_ne _ _ (hne _ (by rw [RDim_val]; omega) _ ho1), hD] at hc3
      simp only [Cond.eval, decide_eq_false_iff_not, not_lt, Op.sem, setReg_reg_ne _ _ hoj.symm,
        setReg_reg_ne _ _ (hne _ (by rw [RN_val]; omega) _ ho1), hn] at hc4
      have hval : adjX x n d (s.reg ri) (s.reg rj) = false := by
        unfold adjX; rw [if_neg (by omega)]; simp only [decide_eq_false_iff_not]; omega
      simp only [Op.sem, setReg_reg_self]
      refine ⟨by rw [hval]; rfl, post_set _ _ _ _ hR hH rfl hp⟩
    · simp only [Cond.eval, decide_eq_false_iff_not, not_lt, Op.sem, setReg_reg_ne _ _ hor.symm,
        setReg_reg_ne _ _ (hne _ (by rw [RDim_val]; omega) _ ho1), hD] at hc3
      have hval : adjX x n d (s.reg ri) (s.reg rj) = false := by
        unfold adjX; rw [if_neg (by omega)]; simp only [decide_eq_false_iff_not]; omega
      simp only [Op.sem, setReg_reg_self]
      refine ⟨by rw [hval]; rfl, post_set _ _ _ _ hR hH rfl hp⟩
end CatalyticMatching.Impl.P2
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def Ready2 (n w : ℕ) (P : OPar) : Prop :=
  OParOK n w P ∧ P.mf = 0 ∧ P.pe = 0 ∧ P.ww ≤ gB n ∧
  (∀ e, e < gS n → P.wb + e * P.wst + P.ww ≤ gEB n)
theorem ready_upd {n w : ℕ} {P : OPar} (h : Ready2 n w P) (md i j : ℕ) (hmd : md ≤ 2) :
    OPar2OK n w { P with md := md, mi := i, mj := j } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hmd, h.2.2.2.2⟩
theorem aV_le {n w : ℕ} {P : OPar} (h : OParOK n w P) (hpe : P.pe = 0) (hsw : P.sw ≤ gB n)
    (cat : List Bool) (i j : ℕ) : aV cat (gN2 n) P i j ≤ 2 ^ gB n := by
  unfold aV srcV
  rw [if_neg (by omega)]
  have h1 := bitsVal_lt cat P.sw (P.sb + (i * gN2 n + j) * P.st)
  have h2 : 2 ^ P.sw ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) hsw
  have h3 := h.2.2.2.1
  omega
theorem opar_upd (s s' : St NR)
    (h : ∀ q : Reg, q.val < 64 → q ≠ RMd → q ≠ RMi → q ≠ RMj → s'.reg q = s.reg q) :
    opar s' = { opar s with md := s'.reg RMd, mi := s'.reg RMi, mj := s'.reg RMj } := by
  unfold opar
  have e : ∀ k, k < 33 → s'.reg (rg k) = s.reg (rg k) := fun k hk =>
    h _ (by rw [rg_val (lt_NR (by omega))]; omega)
      (by intro e; have := congrArg Fin.val e; rw [rg_val (lt_NR (by omega)), show RMd.val = 33 from rfl] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [rg_val (lt_NR (by omega)), show RMi.val = 34 from rfl] at this; omega)
      (by intro e; have := congrArg Fin.val e; rw [rg_val (lt_NR (by omega)), show RMj.val = 35 from rfl] at this; omega)
  simp only [RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPi, RPy, RZf, RZu, RMf, RMb, RMst, RWb, RWst, RWw,
    e 16 (by norm_num), e 17 (by norm_num), e 18 (by norm_num), e 19 (by norm_num),
    e 20 (by norm_num), e 21 (by norm_num), e 22 (by norm_num), e 23 (by norm_num),
    e 24 (by norm_num), e 25 (by norm_num), e 26 (by norm_num), e 27 (by norm_num),
    e 28 (by norm_num), e 29 (by norm_num), e 30 (by norm_num), e 31 (by norm_num),
    e 32 (by norm_num)]
theorem stdpre_of {n : ℕ} {s s' : St NR} (hS : StdPre x w n s)
    (hk : ∀ q : Reg, q.val < 16 → s'.reg q = s.reg q) (hR : RegOK w s') (hH : HeadsOK x s')
    (hlen : s'.cat.length = s.cat.length) : StdPre x w n s' := by
  obtain ⟨h1, h2, hG, -, -, h6, h7⟩ := hS
  refine ⟨h1, h2, ?_, hR, hH, hlen ▸ h6, hlen ▸ h7⟩
  have e : ∀ k, k < 16 → s'.reg (rg k) = s.reg (rg k) := fun k hk' =>
    hk _ (by rw [rg_val (lt_NR (by omega))]; omega)
  unfold Globals at *
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg] at hG ⊢
  simp only [e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num), e 4 (by norm_num),
    e 5 (by norm_num), e 6 (by norm_num), e 7 (by norm_num), e 8 (by norm_num), e 9 (by norm_num),
    e 10 (by norm_num), e 11 (by norm_num), e 12 (by norm_num), e 13 (by norm_num),
    e 14 (by norm_num)]
  exact hG
theorem oinv_pstable (n : ℕ) (s0 : St NR) (cb tot sz : ℕ) (out : Reg) (hcb : 64 ≤ cb)
    (hout : 64 ≤ out.val) : PStable (OInv n s0) cb tot (gEB n) sz [out] := by
  intro s s' hs hreg hlen hout' hcat
  refine ⟨fun q hq => ?_, hlen.trans hs.2.1, fun i hi => (hcat i (Or.inl hi)).trans (hs.2.2 i hi)⟩
  rw [hreg q (by simp; intro h; subst h; omega) (by unfold Scr; omega)]
  exact hs.1 q hq
theorem globals_RK {n : ℕ} {s : St NR} (h : Globals n s) : s.reg RK = gK n := h.2.2.2.2.2.2.1
theorem globals_REB {n : ℕ} {s : St NR} (h : Globals n s) : s.reg REB = gEB n :=
  h.2.2.2.2.2.2.2.2.1
theorem globals_Rs {n : ℕ} {s : St NR} (h : Globals n s) : s.reg Rs = gs n := h.2.2.2.2.2.2.2.1
theorem globals_RN {n : ℕ} {s : St NR} (h : Globals n s) : s.reg RN = n := h.1
theorem stdpre_sz {n : ℕ} {s : St NR} (h : StdPre x w n s) : Sz n x.length s.cat.length w :=
  sz_of n x.length s.cat.length w h.1 h.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
theorem dvP_spec (L : LibOps) (hL : LibOK L) (E : EngOps) (hE : EngOK E) (R : RankOps)
    (hR : RankOK E R) (ent1 ent2 : EntCode) (hO : OracleOK ent1 ent2)
    (n d md : ℕ) (hmd : md ≤ 2) (ri rj out : Reg) (cb : ℕ) (s : St NR)
    (hcb : 64 ≤ cb) (hcb2 : cb + 216 ≤ NR)
    (hloc : ∀ q ∈ [ri, rj, out], 64 ≤ q.val ∧ q.val < cb)
    (hS : StdPre x w n s) (hDd : s.reg RDd = d) (hD : s.reg RDim = n + d) (hdn : d ≤ n)
    (hrd : Ready2 n w (opar s)) :
    Terminates x w (dvP L R ent2 md ri rj out cb) s
      (fun s' => s'.reg out = detVal (gK n) (DZ x s.cat n (opar s) md (s.reg ri) (s.reg rj)) ∧
        Kp (fun q => q = RMd ∨ q = RMi ∨ q = RMj ∨ q = out ∨ Scr cb 216 q) s s' ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s' ∧
        s'.reg RMd = md ∧ s'.reg RMi = s.reg ri ∧ s'.reg RMj = s.reg rj)
      (Bb x.length s.cat.length w n ^ 36) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hloc
  obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, ⟨ho1, ho2⟩⟩ := hloc
  have hz := stdpre_sz hS
  have hRs := hS.2.2.2.1
  have hHs := hS.2.2.2.2.1
  have hbase : 16 ≤ 2 ^ gB n + s.cat.length + gK n + 16 := Nat.le_add_left 16 _
  have hT0 := Nat.zero_le (2 ^ gB n)
  have hb8 : ∀ v, v ≤ 2 ^ gB n + s.cat.length + gK n + 16 → v < 2 ^ w := fun v hv =>
    hz.lt_w (le_trans hv (by simpa using hz.pow_le 1 (by norm_num)))
  have hRi : ∀ q : Reg, q.val < cb → ¬ Scr cb libScr q := fun q h => not_scr_of_lt h
  have hv33 : RMd.val = 33 := rfl
  have hv34 : RMi.val = 34 := rfl
  have hv35 : RMj.val = 35 := rfl
  have hne : ∀ q r : Reg, q.val ≠ r.val → q ≠ r := fun q r h e => h (congrArg Fin.val e)
  unfold dvP
  refine Terminates.seq' (Terminates.inv (hL.setK x w RMd md cb s (by show cb + 8 ≤ NR; omega) (hRi _ (by omega)) hRs
    (hb8 md (by omega))) hRs hHs) (fun s1 hs1 => ?_)
    (B₂ := Bb x.length s.cat.length w n ^ 35 + 2) ?_
  rotate_left
  · have h1 : 10 * (Nat.log 2 md + 2) ≤ 30 := by
      have : Nat.log 2 md ≤ 1 := by
        rcases Nat.eq_zero_or_pos md with h | h
        · simp [h]
        · have := Nat.log_lt_of_lt_pow (b := 2) (x := 2) (y := md) (by omega) (by norm_num; omega)
          omega
      omega
    have h2 : Bb x.length s.cat.length w n ^ 35 * 16 ≤ Bb x.length s.cat.length w n ^ 36 := by
      rw [show Bb x.length s.cat.length w n ^ 36 = Bb x.length s.cat.length w n ^ 35 *
        Bb x.length s.cat.length w n from pow_succ _ 35]
      exact Nat.mul_le_mul_left _ hz.b16
    have h3 : 16 ≤ Bb x.length s.cat.length w n ^ 35 :=
      le_trans hz.b16 (Nat.le_self_pow (by norm_num) _)
    generalize Bb x.length s.cat.length w n ^ 35 = A at *
    generalize Bb x.length s.cat.length w n ^ 36 = C at *
    omega
  obtain ⟨⟨h1v, ⟨h1f, h1c, h1o⟩, -⟩, h1R, h1H, h1len⟩ := hs1
  have e1 : ∀ q : Reg, q ≠ RMd → q.val < cb → s1.reg q = s.reg q := fun q hq hq2 =>
    h1f q (by rintro (h | h); exact hq h; exact hRi _ hq2 h)
  refine (T_op_seq (T_op_seq ?_)).mono (fun _ h => h) le_rfl
  set s3 := Op.sem x w (.mov RMj rj) (Op.sem x w (.mov RMi ri) s1) with hs3
  have hri1 : s1.reg ri = s.reg ri := e1 _ (hne _ _ (by omega)) hi2
  have hrj1 : s1.reg rj = s.reg rj := e1 _ (hne _ _ (by omega)) hj2
  have h3k : ∀ q : Reg, q.val < cb → q ≠ RMd → q ≠ RMi → q ≠ RMj → s3.reg q = s.reg q := by
    intro q hq a b c
    simp only [hs3, Op.sem, setReg_reg_ne _ _ b, setReg_reg_ne _ _ c]
    exact e1 q a hq
  have h3md : s3.reg RMd = md := by
    simp only [hs3, Op.sem, setReg_reg_ne _ _ (hne _ _ (by omega : RMd.val ≠ RMi.val)),
      setReg_reg_ne _ _ (hne _ _ (by omega : RMd.val ≠ RMj.val))]; exact h1v
  have h3mi : s3.reg RMi = s.reg ri := by
    simp only [hs3, Op.sem, setReg_reg_ne _ _ (hne _ _ (by omega : RMi.val ≠ RMj.val)),
      setReg_reg_self]; exact hri1
  have h3mj : s3.reg RMj = s.reg rj := by
    simp only [hs3, Op.sem, setReg_reg_self]
    rw [setReg_reg_ne _ _ (hne _ _ (by omega : rj.val ≠ RMi.val))]; exact hrj1
  have h3R : RegOK w s3 := by simp only [hs3]; exact (h1R.sem _).sem _
  have h3H : HeadsOK x s3 := by simp only [hs3, Op.sem, setReg_ih, setReg_ch, setReg_cat]; exact h1H
  have h3c : s3.cat = s.cat := by simp only [hs3, Op.sem, setReg_cat]; exact h1c
  have h3o : s3.out = s.out := by simp only [hs3, Op.sem, setReg_out]; exact h1o
  have hopar : opar s3 = { opar s with md := md, mi := s.reg ri, mj := s.reg rj } := by
    rw [opar_upd s s3 (fun q hq a b c => h3k q (by omega) a b c), h3md, h3mi, h3mj]
  have hS3 : StdPre x w n s3 :=
    stdpre_of hS (fun q hq => h3k q (by omega) (hne _ _ (by omega)) (hne _ _ (by omega))
      (hne _ _ (by omega))) h3R h3H (by rw [h3c])
  have hG3 := hS3.2.2.1
  have hD3 : s3.reg RDim = n + d := by
    rw [h3k RDim (by rw [RDim_val]; omega) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)), hD]
  have hrd3 : OPar2OK n w (opar s3) := by rw [hopar]; exact ready_upd hrd md _ _ hmd
  have hrd3' := hrd3
  obtain ⟨⟨hN', hd', hsw', hsp', hpe', -, -, -, -, h2sw, -⟩, -, hpe0, hww, -⟩ := hrd3'
  have hent := hO.ent2 x w n s3 hS3 hrd3
  have hN2 : n + d ≤ gN2 n := by unfold gN2; omega
  have hdet : |(matOf (s3.reg RDim) (wZ x s3.cat n (gN2 n) (gs n) (opar s3))).det| <
      2 ^ s3.reg RK := by
    rw [globals_RK hG3, hD3]
    refine det_wZ_lt x s3.cat n (opar s3) (n + d) hN2 hww (fun i j => ?_)
    unfold aV srcV
    rw [if_neg (by omega)]
    have := bitsVal_lt s3.cat (opar s3).sw ((opar s3).sb + (i * gN2 n + j) * (opar s3).st)
    omega
  have hsize : s3.reg REB + E.size (s3.reg RDim) (s3.reg RK) ≤ s3.cat.length := by
    rw [globals_REB hG3, globals_RK hG3, hD3, h3c]
    have h1 := hE.size_le (n + d) (gK n)
    have h2 : 64 * (n + d + 2) ^ 3 * (gK n + 1) ≤ gESZ n := by
      have : n + d + 2 ≤ gN2 n + 3 := by omega
      unfold gESZ; gcongr
    have h3 := hS.2.2.2.2.2.1
    unfold gU at h3; omega
  have hpre : RkPre E x w (OInv n s3) oScr cb out s3 := by
    refine ⟨hcb, by omega, not_scr_of_lt ho2, ho1, ?_, ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩, h3R, h3H,
      ?_, hsize, ?_, ?_⟩
    · rw [globals_REB hG3]; exact oinv_pstable n s3 cb (rkScr + oScr) _ out hcb ho1
    · rw [globals_RK hG3]; unfold gK; omega
    · rw [h3c]; exact hb8 _ (by omega)
    · rw [hD3]
      have : n + d + 2 ≤ 2 ^ gB n + s.cat.length + gK n + 16 := by have := hz.hN2; omega
      exact hz.lt_w (le_trans (Nat.pow_le_pow_left this 3) (hz.pow_le 3 (by norm_num)))
  refine ((hR.vdet x w ent2 oScr (OInv n s3) _ _ out cb s3 hpre hent hdet).mono ?_ ?_)
  · rintro s4 ⟨h4v, h4f, h4c, h4o, h4R, h4H⟩
    have e4 : ∀ q, q ≠ out → ¬ Scr cb (rkScr + oScr) q → s4.reg q = s3.reg q := h4f
    refine ⟨?_, ?_, by rw [h4c, h3c], by rw [h4o, h3o], h4R, h4H, ?_, ?_, ?_⟩
    · rw [h4v, globals_RK hG3, hopar, h3c, hD3]
      unfold DZ
      congr 1
      exact det_matOf_congr hD.symm _
    · intro q hq
      simp only [not_or] at hq
      obtain ⟨a, b, c, dd, f⟩ := hq
      have hq2 : ¬ Scr cb 216 q := f
      by_cases hql : q.val < cb
      · rw [e4 q dd hq2, h3k q hql a b c]
      · rw [e4 q dd hq2]
        simp only [hs3, Op.sem, setReg_reg_ne _ _ b, setReg_reg_ne _ _ c]
        exact h1f q (by
          rintro (h | h); exact a h
          exact hq2 ⟨h.1, by have h2 : q.val < cb + 8 := h.2; omega⟩)
    · rw [e4 RMd (hne _ _ (by omega)) (not_scr_of_lt (by rw [hv33]; omega)), h3md]
    · rw [e4 RMi (hne _ _ (by omega)) (not_scr_of_lt (by rw [hv34]; omega)), h3mi]
    · rw [e4 RMj (hne _ _ (by omega)) (not_scr_of_lt (by rw [hv35]; omega)), h3mj]
  · rw [hD3, globals_RK hG3, h3c]
    exact rk_cost_le hz hN2
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
theorem getD_bitsSet (c : List Bool) (a len v i : ℕ) :
    (bitsSet c a len v).getD i false =
      if a ≤ i ∧ i < a + len ∧ i < c.length then v.testBit (i - a) else c.getD i false := by
  by_cases hi : i < c.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [bitsSet_length]; exact hi)]
    simp only [bitsSet, List.getElem_mapIdx, Option.getD_some]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    by_cases h : a ≤ i ∧ i < a + len
    · rw [if_pos h, if_pos ⟨h.1, h.2, hi⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  · have h1 : (bitsSet c a len v).getD i false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [bitsSet_length]; omega)]; rfl
    have h2 : c.getD i false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1, if_neg (by omega), h2]
theorem getD_bitsSet_out {c : List Bool} {a len v i : ℕ} (h : i < a ∨ a + len ≤ i) :
    (bitsSet c a len v).getD i false = c.getD i false := by
  rw [getD_bitsSet, if_neg (by omega)]
theorem getD_bitsSet_in {c : List Bool} {a len v t : ℕ} (ht : t < len) (hl : a + t < c.length) :
    (bitsSet c a len v).getD (a + t) false = v.testBit t := by
  rw [getD_bitsSet, if_pos ⟨by omega, by omega, hl⟩]; congr 1; omega
theorem bitsVal_bitsSet_self {c : List Bool} {a len v : ℕ} (hl : a + len ≤ c.length)
    (hv : v < 2 ^ len) : bitsVal (bitsSet c a len v) a len = v := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < len
  · rw [KA.testBit_bitsVal _ _ _ _ ht, getD_bitsSet_in ht (by omega)]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsVal_lt _ _ _) (Nat.pow_le_pow_right
      (by norm_num) (show len ≤ t by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega)))]
def blkA (n k : ℕ) : ℕ := gRC n + k * gBS n
def comp (n : ℕ) (c : List Bool) (a e : ℕ) : List Bool :=
  bitsSet (bitsSet c (a + e * gB n) (gB n) (bitsVal c a (gB n))) a (gLg n) e
def decomp (n : ℕ) (c : List Bool) (a e W : ℕ) : List Bool :=
  bitsSet (bitsSet c a (gB n) (bitsVal c (a + e * gB n) (gB n))) (a + e * gB n) (gB n) W
structure CompOK (n : ℕ) (c0 c : List Bool) (a e : ℕ) : Prop where
  hdr : bitsVal c a (gLg n) = e
  slot : ∀ t, t < gB n → c.getD (a + e * gB n + t) false = c0.getD (a + t) false
  rest : ∀ i, a + gB n ≤ i → i < a + gBS n → (i < a + e * gB n ∨ a + e * gB n + gB n ≤ i) →
    c.getD i false = c0.getD i false
theorem gBS_eq (n : ℕ) : gBS n = gS n * gB n := rfl
theorem comp_ok {n : ℕ} {c : List Bool} {a e : ℕ} (he1 : 1 ≤ e) (heS : e < gS n)
    (hl : a + gBS n ≤ c.length) (he : e < 2 ^ gLg n) (hlb : gLg n ≤ gB n) :
    CompOK n c (comp n c a e) a e ∧ (comp n c a e).length = c.length ∧
      ∀ i, (i < a ∨ a + gBS n ≤ i) → (comp n c a e).getD i false = c.getD i false := by
  have hslot : (e + 1) * gB n ≤ gBS n := by rw [gBS_eq]; exact Nat.mul_le_mul_right _ (by omega)
  have hb1 : gB n ≤ e * gB n := by nlinarith
  have hb2 : e * gB n + gB n ≤ gBS n := by nlinarith
  refine ⟨⟨?_, fun t ht => ?_, fun i h1 h2 h3 => ?_⟩, by simp [comp, bitsSet_length], fun i hi => ?_⟩
  · unfold comp
    exact bitsVal_bitsSet_self (by rw [bitsSet_length]; omega) he
  · unfold comp
    rw [getD_bitsSet_out (by omega), show a + e * gB n + t = (a + e * gB n) + t by ring,
      getD_bitsSet_in (c := c) (a := a + e * gB n) ht (by omega), KA.testBit_bitsVal _ _ _ _ ht]
  · unfold comp
    rw [getD_bitsSet_out (by omega), getD_bitsSet_out (by omega)]
  · unfold comp
    rw [getD_bitsSet_out (by omega), getD_bitsSet_out (by omega)]
theorem decomp_ok {n : ℕ} {c0 c : List Bool} {a e : ℕ} (h : CompOK n c0 c a e) (he1 : 1 ≤ e)
    (heS : e < gS n) (hl : a + gBS n ≤ c.length) (hlen : c.length = c0.length) :
    (decomp n c a e (bitsVal c0 (a + e * gB n) (gB n))).length = c.length ∧
    ∀ i, (decomp n c a e (bitsVal c0 (a + e * gB n) (gB n))).getD i false =
      if a ≤ i ∧ i < a + gBS n then c0.getD i false else c.getD i false := by
  have hslot : (e + 1) * gB n ≤ gBS n := by rw [gBS_eq]; exact Nat.mul_le_mul_right _ (by omega)
  have hb1 : gB n ≤ e * gB n := by nlinarith
  have hb2 : e * gB n + gB n ≤ gBS n := by nlinarith
  refine ⟨by simp [decomp, bitsSet_length], fun i => ?_⟩
  unfold decomp
  by_cases hi : a ≤ i ∧ i < a + gBS n
  · rw [if_pos hi]
    by_cases h0 : i < a + gB n
    · obtain ⟨t, rfl⟩ : ∃ t, i = a + t := ⟨i - a, by omega⟩
      rw [getD_bitsSet_out (by omega), getD_bitsSet_in (c := c) (a := a) (show t < gB n by omega) (by omega),
        KA.testBit_bitsVal _ _ _ _ (by omega), h.slot t (by omega)]
    · by_cases hs : a + e * gB n ≤ i ∧ i < a + e * gB n + gB n
      · obtain ⟨t, rfl⟩ : ∃ t, i = a + e * gB n + t := ⟨i - (a + e * gB n), by omega⟩
        rw [getD_bitsSet_in (by omega) (by rw [bitsSet_length]; omega),
          KA.testBit_bitsVal _ _ _ _ (by omega)]
      · rw [getD_bitsSet_out (by omega), getD_bitsSet_out (by omega)]
        exact h.rest i (by omega) hi.2 (by omega)
  · rw [if_neg hi, getD_bitsSet_out (by omega), getD_bitsSet_out (by omega)]
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem forC2_spec {i j ni nj : Reg} {body : Prog NR} (J : ℕ → ℕ → St NR → Prop) (N M B : ℕ)
    (hN : N < 2 ^ w) (hM : M < 2 ^ w) (hij : i ≠ j) (hin : i ≠ ni) (hjn : j ≠ nj)
    (hinj : i ≠ nj) (hjni : j ≠ ni)
    (hJi : ∀ k l s v, v ≤ N → J k l s → J k l (setReg s i v))
    (hJj : ∀ k l s v, v ≤ M → J k l s → J k l (setReg s j v))
    (hrow : ∀ k s, J k M s → J (k + 1) 0 s)
    (hbody : ∀ k l s, k < N → l < M → J k l s → s.reg i = k → s.reg j = l → s.reg ni = N →
      s.reg nj = M → Terminates x w body s (fun s' => J k (l + 1) s' ∧ s'.reg i = k ∧
        s'.reg j = l ∧ s'.reg ni = N ∧ s'.reg nj = M) B)
    (s : St NR) (h0 : J 0 0 s) (hni : s.reg ni = N) (hnj : s.reg nj = M) :
    Terminates x w (forC i ni (forC j nj body)) s (fun s' => J N 0 s' ∧ s'.reg ni = N ∧ s'.reg nj = M)
      ((N + 1) * ((M + 1) * (B + 2) + 3) + 1) := by
  have key := forC_spec (x := x) (w := w) (i := i) (n := ni) (body := forC j nj body)
    (fun k s => J k 0 s ∧ s.reg nj = M) N ((M + 1) * (B + 2) + 1) hN hin
    (fun k s hk hI hik hnk => by
      have inner := forC_spec (x := x) (w := w) (i := j) (n := nj) (body := body)
        (fun l s => J k l s ∧ s.reg i = k ∧ s.reg ni = N) M B hM hjn
        (fun l s' hl hI' hjl hnl => by
          refine (hbody k l s' hk hl hI'.1 hI'.2.1 hjl hI'.2.2 hnl).mono ?_ le_rfl
          rintro s'' ⟨h1, h2, h3, h4, h5⟩
          refine ⟨⟨hJj _ _ _ _ (by omega) h1, ?_, ?_⟩, h3, h5⟩
          · rw [setReg_reg_ne _ _ hij]; exact h2
          · rw [setReg_reg_ne _ _ (Ne.symm hjni)]; exact h4)
        s ⟨hJj _ _ _ _ (Nat.zero_le _) hI.1, by rw [setReg_reg_ne _ _ hij]; exact hik,
          by rw [setReg_reg_ne _ _ (Ne.symm hjni)]; exact hnk⟩ hI.2
      refine inner.mono ?_ le_rfl
      rintro s' ⟨⟨h1, h2, h3⟩, h4, h5⟩
      refine ⟨⟨hJi _ _ _ _ (by omega) (hrow _ _ h1), by rw [setReg_reg_ne _ _ (Ne.symm hinj)]; exact h5⟩, h2, h3⟩)
    s ⟨hJi _ _ _ _ (Nat.zero_le _) h0, by rw [setReg_reg_ne _ _ (Ne.symm hinj)]; exact hnj⟩ hni
  refine key.mono ?_ (le_of_eq (by ring))
  rintro s' ⟨⟨h1, h2⟩, -, h3⟩
  exact ⟨h1, h3, h2⟩
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def TB (tb : ℕ) : Prop := 64 ≤ tb ∧ tb + p2Tot ≤ NR
def lc (tb k : ℕ) : Reg := rg (tb + k)
theorem p2Tot_eq : p2Tot = 344 := rfl
theorem TB.le {tb : ℕ} (h : TB tb) : tb + 344 ≤ 512 := h.2
theorem lc_val {tb k : ℕ} (h : TB tb) (hk : k < 64) : (lc tb k).val = tb + k := by
  unfold lc; rw [rg_val (lt_NR (by have := h.le; omega))]
theorem lc_eq_iff {tb k k' : ℕ} (h : TB tb) (hk : k < 64) (hk' : k' < 64) :
    lc tb k = lc tb k' ↔ k = k' := by
  constructor
  · intro e; have := congrArg Fin.val e; rw [lc_val h hk, lc_val h hk'] at this; omega
  · rintro rfl; rfl
theorem lc_ne_rg {tb k m : ℕ} (h : TB tb) (hk : k < 64) (hm : m < 64) : lc tb k ≠ rg m := by
  intro e; have := congrArg Fin.val e; rw [lc_val h hk, rg_val (lt_NR (by omega))] at this
  have := h.1; omega
theorem rg_ne_lc {tb k m : ℕ} (h : TB tb) (hk : k < 64) (hm : m < 64) : rg m ≠ lc tb k :=
  fun e => lc_ne_rg h hk hm e.symm
theorem lc_ge {tb k : ℕ} (h : TB tb) (hk : k < 64) : 64 ≤ (lc tb k).val := by
  rw [lc_val h hk]; have := h.1; omega
theorem lc_lt {tb k : ℕ} (h : TB tb) (hk : k < 64) : (lc tb k).val < tb + 64 := by
  rw [lc_val h hk]; omega
theorem lc_nscr {tb k m : ℕ} (h : TB tb) (hk : k < 64) : ¬ Scr (tb + 64) m (lc tb k) :=
  not_scr_of_lt (lc_lt h hk)
theorem rg_nscr {tb m j : ℕ} (h : TB tb) (hm : m < 64) : ¬ Scr (tb + 64) j (rg m) := by
  apply not_scr_of_lt; rw [rg_val (lt_NR (by omega))]; have := h.1; omega
theorem TB.cb {tb : ℕ} (h : TB tb) : tb + 64 + 280 ≤ NR := by have := h.le; omega
theorem rg_val' {m : ℕ} (hm : m < 512) : (rg m).val = m := rg_val (lt_NR hm)
theorem rg_ne_rg {a b : ℕ} (ha : a < 512) (hb : b < 512) (h : a ≠ b) : rg a ≠ rg b := by
  intro e; have := congrArg Fin.val e; rw [rg_val' ha, rg_val' hb] at this; exact h this
theorem Sz.base_lt_w {n L C w : ℕ} (h : Sz n L C w) : 2 ^ gB n + C + gK n + 16 < 2 ^ w :=
  h.lt_w (by simpa using h.pow_le 1 (by norm_num))
theorem Sz.twob_lt {n L C w : ℕ} (h : Sz n L C w) : 2 ^ gB n < 2 ^ w :=
  lt_of_le_of_lt (show 2 ^ gB n ≤ 2 ^ gB n + C + gK n + 16 by omega) h.base_lt_w
theorem Sz.b_lt_w {n L C w : ℕ} (h : Sz n L C w) : gB n < w :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).1 h.twob_lt
structure Src where
  sb : ℕ
  st : ℕ
  sw : ℕ
  sp : ℕ
def pA (n d : ℕ) (a : Src) (wb : ℕ) : OPar :=
  ⟨n + d, d, a.sb, a.st, a.sw, a.sp, 0, 0, 0, 0, 0, 0, 0, 0, wb, gB n, gB n, 0, 0, 0⟩
def PA (n d : ℕ) (a : Src) (s : St NR) : Prop :=
  s.reg RDim = n + d ∧ s.reg RDd = d ∧ s.reg RSb = a.sb ∧ s.reg RSt = a.st ∧ s.reg RSw = a.sw ∧
  s.reg RSp = a.sp ∧ s.reg RPe = 0 ∧ s.reg RPy = 0 ∧ s.reg RZf = 0 ∧ s.reg RMf = 0 ∧
  s.reg RWst = gB n ∧ s.reg RWw = gB n
def AOK (n : ℕ) (a : Src) : Prop :=
  a.sw ≤ gB n ∧ a.sp ≤ 1 ∧ ∀ e, e < gS n → a.sb + e * a.st + a.sw ≤ gRC n
theorem wZ_pA_congr (x cat : List Bool) (n n2 σ : ℕ) (P Q : OPar)
    (h2 : P.d = Q.d) (h3 : P.sb = Q.sb) (h4 : P.st = Q.st) (h5 : P.sw = Q.sw)
    (h6 : P.sp = Q.sp) (hpe : P.pe = 0) (hpe' : Q.pe = 0) (hmf : P.mf = 0) (hmf' : Q.mf = 0)
    (h9 : P.wb = Q.wb) (h10 : P.wst = Q.wst) (h11 : P.ww = Q.ww) (h12 : P.md = Q.md)
    (h13 : P.mi = Q.mi) (h14 : P.mj = Q.mj) :
    wZ x cat n n2 σ P = wZ x cat n n2 σ Q := by
  funext i j
  simp only [wZ, wZ0, adjM, keepM, aV, wV, srcV, h2, h3, h4, h5, h6, hpe, hpe', hmf, hmf', h9, h10,
    h11, h12, h13, h14, decide_true, Bool.true_or, ne_eq, not_true_eq_false, false_and, if_false]
theorem DZ_canon {n d : ℕ} {a : Src} {s : St NR} (h : PA n d a s) (cat : List Bool) (md i j : ℕ) :
    DZ x cat n (opar s) md i j = DZ x cat n (pA n d a (s.reg RWb)) md i j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, h10, h11, h12⟩ := h
  unfold DZ
  have hN : (opar s).N = (pA n d a (s.reg RWb)).N := h1
  have e : wZ x cat n (gN2 n) (gs n) { opar s with md := md, mi := i, mj := j } =
      wZ x cat n (gN2 n) (gs n) { pA n d a (s.reg RWb) with md := md, mi := i, mj := j } :=
    wZ_pA_congr x cat n _ _ _ _ h2 h3 h4 h5 h6 h7 rfl h10 rfl rfl h11 h12 rfl rfl rfl
  rw [det_matOf_congr hN, e]
theorem pA_N (n d : ℕ) (a : Src) (wb : ℕ) : (pA n d a wb).N = n + d := rfl
theorem ready_PA {n d : ℕ} {a : Src} {s : St NR} (h : PA n d a s) (ha : AOK n a) (hdn : d ≤ n)
    (hz : Sz n x.length s.cat.length w) (r : ℕ) (hr : r < 2 * gS n) (hwb : s.reg RWb = blkA n r) :
    Ready2 n w (opar s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  obtain ⟨ha1, ha2, ha3⟩ := ha
  have hT0 := Nat.zero_le (2 ^ gB n)
  have hbw : gB n < w := hz.b_lt_w
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show s.reg RDim = n + s.reg RDd; rw [h1, h2]
  · show s.reg RDd ≤ n; rw [h2]; exact hdn
  · show s.reg RSw < w; rw [h5]; omega
  · show s.reg RSp ≤ 1; rw [h6]; exact ha2
  · show s.reg RPe ≤ 1; rw [h7]; omega
  · show s.reg RZf ≤ 1; rw [h9]; omega
  · show s.reg RMf ≤ 1; rw [h10]; omega
  · intro e he
    show s.reg RSb + e * s.reg RSt + s.reg RSw ≤ gEB n
    rw [h3, h4, h5]; have := ha3 e he; unfold gEB; unfold gRC at this; omega
  · intro hmf; exact absurd h10 hmf
  · show 2 ^ s.reg RSw ≤ 2 ^ gB n; rw [h5]; exact Nat.pow_le_pow_right (by norm_num) ha1
  · show s.reg RPy ≤ 2 ^ gB n; rw [h8]; omega
  · exact h10
  · exact h7
  · show s.reg RWw ≤ gB n; rw [h12]
  · intro e he
    show s.reg RWb + e * s.reg RWst + s.reg RWw ≤ gEB n
    rw [hwb, h11, h12]; unfold blkA gRC gEB
    have : e * gB n + gB n ≤ gBS n := by
      unfold gBS; have := Nat.mul_le_mul_right (gB n) (show e + 1 ≤ gS n by omega); nlinarith
    have : (r + 1) * gBS n ≤ 2 * gS n * gBS n := Nat.mul_le_mul_right _ (by omega)
    nlinarith
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def SP (x : List Bool) (w : ℕ) (M : Reg → Prop) (s s' : St NR) : Prop :=
  Kp M s s' ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s'
theorem SP.trans {M : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : SP x w M s₁ s₂) (h₂ : SP x w M s₂ s₃) :
    SP x w M s₁ s₃ :=
  ⟨Kp.trans h₁.1 h₂.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1, h₂.2.2.2.2⟩
theorem SP.mono {M M' : Reg → Prop} {s s' : St NR} (h : SP x w M s s') (hM : ∀ q, M q → M' q) :
    SP x w M' s s' := ⟨h.1.mono hM, h.2⟩
theorem SP.refl (M : Reg → Prop) {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) : SP x w M s s :=
  ⟨Kp.refl _ _, rfl, rfl, hR, hH⟩
theorem SP.reg {M : Reg → Prop} {s s' : St NR} (h : SP x w M s s') {q : Reg} (hq : ¬ M q) :
    s'.reg q = s.reg q := h.1 q hq
theorem SP.set {M : Reg → Prop} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) {r : Reg} (hr : M r)
    {v : ℕ} (hv : v < 2 ^ w) : SP x w M s (setReg s r v) :=
  ⟨(Kp.refl _ _).setReg hr v, rfl, rfl, hR.setReg hv, hH⟩
abbrev cbOf (tb : ℕ) : ℕ := tb + 64
def MP (tb : ℕ) (q : Reg) : Prop := q = RMd ∨ q = RMi ∨ q = RMj ∨ Scr tb 344 q
theorem MP_lc {tb k : ℕ} (h : TB tb) (hk : k < 64) : MP tb (lc tb k) := by
  right; right; right; unfold Scr; rw [lc_val h hk]; omega
theorem MP_scr {tb j : ℕ} {q : Reg} (hq : Scr (tb + 64) j q) (hj : j ≤ 280) : MP tb q := by
  right; right; right; unfold Scr at *; omega
theorem nMP_lt {tb : ℕ} {q : Reg} (h : TB tb) (hq : q.val < 64) (h1 : q ≠ RMd) (h2 : q ≠ RMi)
    (h3 : q ≠ RMj) : ¬ MP tb q := by
  rintro (e | e | e | e)
  · exact h1 e
  · exact h2 e
  · exact h3 e
  · unfold Scr at e; have := h.1; omega
theorem nMP_low {tb : ℕ} {q : Reg} (h : TB tb) (hq : q.val < 33) : ¬ MP tb q := by
  rintro (e | e | e | e)
  · have := congrArg Fin.val e; rw [show RMd.val = 33 from rfl] at this; omega
  · have := congrArg Fin.val e; rw [show RMi.val = 34 from rfl] at this; omega
  · have := congrArg Fin.val e; rw [show RMj.val = 35 from rfl] at this; omega
  · unfold Scr at e; have := h.1; omega
theorem lc_ne {tb k k' : ℕ} (h : TB tb) (hk : k < 64 := by norm_num) (hk' : k' < 64 := by norm_num)
    (hne : k ≠ k' := by norm_num) : lc tb k ≠ lc tb k' := fun e => hne ((lc_eq_iff h hk hk').1 e)
section
variable (L : LibOps) (hL : LibOK L) {tb : ℕ} (hT : TB tb)
include hL hT
theorem T_setK {M : Reg → Prop} (hM : ∀ q, Scr (tb + 64) 8 q → M q) (r : Reg) (hr : M r)
    (hrs : ¬ Scr (tb + 64) libScr r) (k : ℕ) (hk : k < 2 ^ w) (s : St NR) (hR : RegOK w s)
    (hH : HeadsOK x s) :
    Terminates x w (L.setK r k (tb + 64)) s (fun s' => s'.reg r = k ∧ SP x w M s s')
      (10 * (Nat.log 2 k + 2)) := by
  refine (Terminates.inv (hL.setK x w r k (tb + 64) s (by have := hT.le; show _ + 8 ≤ 512; omega)
    hrs hR hk) hR hH).mono ?_ le_rfl
  rintro s' ⟨⟨h1, ⟨hf, hc, ho⟩, -⟩, hR', hH', -⟩
  exact ⟨h1, fun q hq => hf q (by rintro (e | e); exact hq (e ▸ hr); exact hq (hM q e)), hc, ho,
    hR', hH'⟩
theorem T_mul {M : Reg → Prop} (hM : ∀ q, Scr (tb + 64) 8 q → M q) (r a b : Reg) (hr : M r)
    (hrs : ¬ Scr (tb + 64) libScr r) (has : ¬ Scr (tb + 64) libScr a)
    (hbs : ¬ Scr (tb + 64) libScr b) (s : St NR) (hR : RegOK w s) (hH : HeadsOK x s)
    (hov : 2 * (s.reg a * s.reg b) < 2 ^ w) :
    Terminates x w (L.mul r a b (tb + 64)) s (fun s' => s'.reg r = s.reg a * s.reg b ∧ SP x w M s s')
      (20 * (w + 2)) := by
  refine (Terminates.inv (hL.mul x w r a b (tb + 64) s (by have := hT.le; show _ + 8 ≤ 512; omega)
    hrs has hbs hR hov) hR hH).mono ?_ le_rfl
  rintro s' ⟨⟨h1, ⟨hf, hc, ho⟩, -⟩, hR', hH', -⟩
  exact ⟨h1, fun q hq => hf q (by rintro (e | e); exact hq (e ▸ hr); exact hq (hM q e)), hc, ho,
    hR', hH'⟩
theorem T_divmod {M : Reg → Prop} (hM : ∀ q, Scr (tb + 64) 8 q → M q) (q m a b : Reg) (hq : M q)
    (hm : M m) (hqs : ¬ Scr (tb + 64) libScr q) (hms : ¬ Scr (tb + 64) libScr m)
    (has : ¬ Scr (tb + 64) libScr a) (hbs : ¬ Scr (tb + 64) libScr b) (hqm : q ≠ m) (s : St NR)
    (hR : RegOK w s) (hH : HeadsOK x s) (hb : 0 < s.reg b) :
    Terminates x w (L.divmod q m a b (tb + 64)) s
      (fun s' => s'.reg q = s.reg a / s.reg b ∧ s'.reg m = s.reg a % s.reg b ∧ SP x w M s s')
      (20 * (s.reg a / s.reg b + 2)) := by
  refine (Terminates.inv (hL.divmod x w q m a b (tb + 64) s
    (by have := hT.le; show _ + 8 ≤ 512; omega) hqs hms has hbs hqm hb hR) hR hH).mono ?_ le_rfl
  rintro s' ⟨⟨h1, h2, ⟨hf, hc, ho⟩, -⟩, hR', hH', -⟩
  exact ⟨h1, h2, fun r hr => hf r (by
    rintro (e | e | e); exact hr (e ▸ hq); exact hr (e ▸ hm); exact hr (hM r e)), hc, ho, hR', hH'⟩
theorem T_readBits {M : Reg → Prop} (hM : ∀ q, Scr (tb + 64) 8 q → M q) (d a len : Reg) (hd : M d)
    (hds : ¬ Scr (tb + 64) libScr d) (has : ¬ Scr (tb + 64) libScr a)
    (hls : ¬ Scr (tb + 64) libScr len) (s : St NR) (hR : RegOK w s) (hH : HeadsOK x s)
    (hlw : s.reg len < w) (hal : s.reg a + s.reg len ≤ s.cat.length) :
    Terminates x w (L.readBits d a len (tb + 64)) s
      (fun s' => s'.reg d = bitsVal s.cat (s.reg a) (s.reg len) ∧ SP x w M s s')
      (10 * (s.ch + s.reg a + s.reg len + 2)) := by
  refine (Terminates.inv (hL.readBits x w d a len (tb + 64) s
    (by have := hT.le; show _ + 8 ≤ 512; omega) hds has hls hR hlw hH.2 hal) hR hH).mono ?_ le_rfl
  rintro s' ⟨⟨h1, ⟨hf, hc, ho⟩, -⟩, hR', hH', -⟩
  exact ⟨h1, fun q hq => hf q (by rintro (e | e); exact hq (e ▸ hd); exact hq (hM q e)), hc, ho,
    hR', hH'⟩
theorem T_writeBits {M : Reg → Prop} (hM : ∀ q, Scr (tb + 64) 8 q → M q) (a len v : Reg)
    (has : ¬ Scr (tb + 64) libScr a) (hls : ¬ Scr (tb + 64) libScr len)
    (hvs : ¬ Scr (tb + 64) libScr v) (s : St NR) (hR : RegOK w s) (hH : HeadsOK x s)
    (hlw : s.reg len < w) (hal : s.reg a + s.reg len ≤ s.cat.length) :
    Terminates x w (L.writeBits a len v (tb + 64)) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg a) (s.reg len) (s.reg v) ∧ Kp M s s' ∧
        s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s')
      (10 * (s.ch + s.reg a + s.reg len + 2)) := by
  refine (Terminates.inv (hL.writeBits x w a len v (tb + 64) s
    (by have := hT.le; show _ + 8 ≤ 512; omega) has hls hvs hR hlw hH.2 hal) hR hH).mono ?_ le_rfl
  rintro s' ⟨⟨h1, hf, ho, -⟩, hR', hH', -⟩
  exact ⟨h1, fun q hq => hf q (fun e => hq (hM q e)), ho, hR', hH'⟩
end
theorem T_set_op {M : Reg → Prop} {o : Op NR} {s : St NR} (r : Reg) (v : ℕ)
    (he : o.sem x w s = setReg s r v) (hr : M r) (hv : v < 2 ^ w) (hR : RegOK w s)
    (hH : HeadsOK x s) {Q : St NR → Prop} (hQ : ∀ s', s' = setReg s r v → SP x w M s s' → Q s') :
    Terminates x w (.op o) s Q 1 :=
  T_op (by rw [he]; exact hQ _ rfl (SP.set hR hH hr hv))
theorem sem_mov (s : St NR) (r t : Reg) : Op.sem x w (.mov r t) s = setReg s r (s.reg t) := rfl
theorem sem_clr (s : St NR) (r : Reg) : Op.sem x w (.clr r) s = setReg s r 0 := rfl
theorem sem_add (s : St NR) (r t : Reg) (h : s.reg r + s.reg t < 2 ^ w) :
    Op.sem x w (.add r t) s = setReg s r (s.reg r + s.reg t) := by
  simp [Op.sem, Nat.mod_eq_of_lt h]
theorem sem_inc (s : St NR) (r : Reg) (h : s.reg r + 1 < 2 ^ w) :
    Op.sem x w (.inc r) s = setReg s r (s.reg r + 1) := by
  simp [Op.sem, Nat.mod_eq_of_lt h]
theorem sem_sub (s : St NR) (r t : Reg) : Op.sem x w (.sub r t) s = setReg s r (s.reg r - s.reg t) :=
  rfl
theorem sem_shr (s : St NR) (r : Reg) : Op.sem x w (.shr r) s = setReg s r (s.reg r / 2) := rfl
theorem eval_lt (s : St NR) (r t : Reg) : (Cond.lt r t).eval x s = decide (s.reg r < s.reg t) := rfl
theorem eval_zero (s : St NR) (r : Reg) : (Cond.zero r).eval x s = (s.reg r == 0) := rfl
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
structure Ctx (x : List Bool) (w n d : ℕ) (a : Src) (wb tb : ℕ) (s : St NR) : Prop where
  hT : TB tb
  hS : StdPre x w n s
  hP : PA n d a s
  hwb : s.reg RWb = wb
  ha : AOK n a
  hdn : d ≤ n
  hr : ∃ r, r < 2 * gS n ∧ wb = blkA n r
theorem Ctx.sp {n d : ℕ} {a : Src} {wb tb : ℕ} {s s' : St NR} (h : Ctx x w n d a wb tb s)
    (h' : SP x w (MP tb) s s') : Ctx x w n d a wb tb s' := by
  have e : ∀ q : Reg, q.val < 33 → s'.reg q = s.reg q := fun q hq => h'.1 q (nMP_low h.hT hq)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := h.hP
  refine ⟨h.hT, stdpre_of h.hS (fun q hq => e q (by omega)) h'.2.2.2.1 h'.2.2.2.2
    (by rw [h'.2.1]), ?_, by rw [e RWb (by decide), h.hwb], h.ha, h.hdn, h.hr⟩
  exact ⟨(e RDim (by decide)).trans p1, (e RDd (by decide)).trans p2, (e RSb (by decide)).trans p3,
    (e RSt (by decide)).trans p4, (e RSw (by decide)).trans p5, (e RSp (by decide)).trans p6,
    (e RPe (by decide)).trans p7, (e RPy (by decide)).trans p8, (e RZf (by decide)).trans p9,
    (e RMf (by decide)).trans p10, (e RWst (by decide)).trans p11, (e RWw (by decide)).trans p12⟩
section
variable {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (h : Ctx x w n d a wb tb s)
include h
theorem Ctx.sz : Sz n x.length s.cat.length w := stdpre_sz h.hS
theorem Ctx.RN : s.reg RN = n := h.hS.2.2.1.1
theorem Ctx.RN2 : s.reg RN2 = gN2 n := h.hS.2.2.1.2.1
theorem Ctx.RB : s.reg RB = gB n := h.hS.2.2.1.2.2.2.2.1
theorem Ctx.RK : s.reg RK = gK n := globals_RK h.hS.2.2.1
theorem Ctx.Rs : s.reg Rs = gs n := globals_Rs h.hS.2.2.1
theorem Ctx.RDim : s.reg RDim = n + d := h.hP.1
theorem Ctx.RDd : s.reg RDd = d := h.hP.2.1
theorem Ctx.R : RegOK w s := h.hS.2.2.2.1
theorem Ctx.H : HeadsOK x s := h.hS.2.2.2.2.1
theorem Ctx.xlen : x.length = n + 1 + n * n := h.hS.2.1
theorem Ctx.n1 : 1 ≤ n := h.hS.1
theorem Ctx.ready : Ready2 n w (opar s) := by
  obtain ⟨r, hr, hwb⟩ := h.hr
  exact ready_PA h.hP h.ha h.hdn h.sz r hr (h.hwb.trans hwb)
theorem Ctx.cat_ge : gEB n ≤ s.cat.length := by
  have := h.hS.2.2.2.2.2.1; unfold gU at this; omega
theorem Ctx.N2 : n + d ≤ gN2 n := by have := h.hdn; unfold gN2; omega
theorem Ctx.blk : wb + gBS n ≤ gEB n := by
  obtain ⟨r, hr, hwb⟩ := h.hr
  rw [hwb]; unfold blkA gRC gEB
  have : (r + 1) * gBS n ≤ 2 * gS n * gBS n := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem Ctx.DZ (cat : List Bool) (md i j : ℕ) :
    DZ x cat n (opar s) md i j = DZ x cat n (pA n d a wb) md i j := by
  rw [DZ_canon h.hP, h.hwb]
end
theorem Sz.mul_ok {n L C w a b : ℕ} (h : Sz n L C w) (ha : a ≤ 2 ^ gB n + C + gK n + 16)
    (hb : b ≤ 2 ^ gB n + C + gK n + 16) : 2 * (a * b) < 2 ^ w := by
  apply h.lt_w
  have h16 : 16 ≤ 2 ^ gB n + C + gK n + 16 := Nat.le_add_left _ _
  generalize 2 ^ gB n + C + gK n + 16 = T at *
  calc 2 * (a * b) ≤ T * (T * T) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul ha hb)
    _ = T ^ 3 := by ring
    _ ≤ T ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
theorem Sz.le_base {n L C w : ℕ} (h : Sz n L C w) : C ≤ 2 ^ gB n + C + gK n + 16 := by
  have := Nat.zero_le (2 ^ gB n); omega
theorem Sz.K_le_base {n L C w : ℕ} (h : Sz n L C w) : gK n ≤ 2 ^ gB n + C + gK n + 16 := by
  have := Nat.zero_le (2 ^ gB n); omega
theorem Sz.b_le_base {n L C w : ℕ} (h : Sz n L C w) : 2 ^ gB n ≤ 2 ^ gB n + C + gK n + 16 := by omega
theorem Sz.Bb_ge {n L C w : ℕ} (h : Sz n L C w) :
    2 ^ gB n + C + gK n + 16 + L + w ≤ Bb L C w n := by
  have := Nat.zero_le (2 ^ gB n); unfold Bb; omega
theorem DZ_lt {n d : ℕ} {a : Src} (ha : AOK n a) (hdn : d ≤ n) (cat : List Bool) (wb md i j : ℕ) :
    |DZ x cat n (pA n d a wb) md i j| < 2 ^ gK n := by
  unfold DZ
  refine det_wZ_lt x cat n _ (n + d) (by unfold gN2; omega) le_rfl (fun i j => ?_)
  unfold aV srcV
  simp only [pA, ne_eq, not_true_eq_false, false_and, if_false]
  have h1 := bitsVal_lt cat a.sw (a.sb + (i * gN2 n + j) * a.st)
  have h2 : 2 ^ a.sw ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) ha.1
  have := ha.2.1
  omega
theorem thr_test {D1 D2 : ℤ} {K σ W : ℕ} (h1 : |D1| < 2 ^ K) (h2 : |D2| < 2 ^ K) :
    (detVal K D1 < K ∧ detVal K D2 < K ∧ detVal K D1 / σ = detVal K D2 / σ + W + W) ↔
    (D1 ≠ 0 ∧ D2 ≠ 0 ∧ padicValInt 2 D1 / σ = padicValInt 2 D2 / σ + 2 * W) := by
  have k1 : detVal K D1 < K ↔ D1 ≠ 0 := by
    constructor
    · intro h e; rw [(detVal_eq_K h1).2 e] at h; omega
    · intro e; rw [detVal_ne e]; exact padic_lt e h1
  have k2 : detVal K D2 < K ↔ D2 ≠ 0 := by
    constructor
    · intro h e; rw [(detVal_eq_K h2).2 e] at h; omega
    · intro e; rw [detVal_ne e]; exact padic_lt e h2
  constructor
  · rintro ⟨a, b, c⟩
    have a' := k1.1 a; have b' := k2.1 b
    rw [detVal_ne a', detVal_ne b'] at c
    exact ⟨a', b', by omega⟩
  · rintro ⟨a, b, c⟩
    refine ⟨k1.2 a, k2.2 b, ?_⟩
    rw [detVal_ne a, detVal_ne b]; omega
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable (L : LibOps) (R : RankOps) (ent2 : EntCode) (tb : ℕ)
def wvP : Prog NR :=
  .seq (L.mul (lc tb 14) (lc tb 4) RN2 (tb + 64)) (.seq (.op (.add (lc tb 14) (lc tb 5)))
    (.seq (L.mul (lc tb 21) (lc tb 14) RB (tb + 64)) (.seq (.op (.add (lc tb 21) RWb))
      (L.readBits (lc tb 22) (lc tb 21) RB (tb + 64)))))
def setP : Prog NR :=
  .seq (.op (.clr (lc tb 10))) (.seq (.op (.inc (lc tb 10))) (.op (.mov (lc tb 6) (lc tb 14))))
def cmpP : Prog NR :=
  .seq (L.divmod (lc tb 15) (lc tb 13) (lc tb 7) Rs (tb + 64))
    (.seq (L.divmod (lc tb 16) (lc tb 13) (lc tb 8) Rs (tb + 64))
      (.seq (.op (.add (lc tb 16) (lc tb 22))) (.seq (.op (.add (lc tb 16) (lc tb 22)))
        (.ite (.lt (lc tb 15) (lc tb 16)) .skip
          (.ite (.lt (lc tb 16) (lc tb 15)) .skip (setP tb))))))
def testP : Prog NR := .ite (.lt (lc tb 7) RK) (.ite (.lt (lc tb 8) RK) (cmpP L tb) .skip) .skip
def innerP : Prog NR :=
  .seq (dvP L R ent2 1 (lc tb 4) (lc tb 5) (lc tb 7) (tb + 64))
    (.seq (dvP L R ent2 2 (lc tb 4) (lc tb 5) (lc tb 8) (tb + 64)) (.seq (wvP L tb) (testP L tb)))
def bodyT : Prog NR :=
  .ite (.lt (lc tb 4) (lc tb 5))
    (.seq (adjP L (lc tb 4) (lc tb 5) (lc tb 11) (lc tb 12) (tb + 64))
      (.ite (.zero (lc tb 11)) .skip (innerP L R ent2 tb)))
    .skip
def thrScan : Prog NR :=
  .seq (.op (.clr (lc tb 10))) (forC (lc tb 4) RDim (forC (lc tb 5) RDim (bodyT L R ent2 tb)))
end
def MB (tb : ℕ) (q : Reg) : Prop :=
  q = RMd ∨ q = RMi ∨ q = RMj ∨ Scr (tb + 6) 17 q ∨ Scr (tb + 30) 314 q
theorem MB_cb {tb : ℕ} {j : ℕ} (hj : j ≤ 280) (q : Reg) (hq : Scr (tb + 64) j q) : MB tb q := by
  right; right; right; right; unfold Scr at *; omega
theorem MB_MP {tb : ℕ} (q : Reg) (hq : MB tb q) : MP tb q := by
  rcases hq with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right; unfold Scr at *; omega
  · right; right; right; unfold Scr at *; omega
theorem MB_lc {tb k : ℕ} (h : TB tb) (hk : 6 ≤ k) (hk' : k < 23) : MB tb (lc tb k) := by
  right; right; right; left; unfold Scr; rw [lc_val h (by omega)]; omega
theorem nMB_lc {tb k : ℕ} (h : TB tb) (hk : k < 6 ∨ (23 ≤ k ∧ k < 30)) : ¬ MB tb (lc tb k) := by
  rintro (e | e | e | e | e)
  · have := congrArg Fin.val e; rw [lc_val h (by omega), show RMd.val = 33 from rfl] at this
    have := h.1; omega
  · have := congrArg Fin.val e; rw [lc_val h (by omega), show RMi.val = 34 from rfl] at this
    have := h.1; omega
  · have := congrArg Fin.val e; rw [lc_val h (by omega), show RMj.val = 35 from rfl] at this
    have := h.1; omega
  · unfold Scr at e; rw [lc_val h (by omega)] at e; omega
  · unfold Scr at e; rw [lc_val h (by omega)] at e; omega
theorem nMB_low {tb : ℕ} {q : Reg} (h : TB tb) (hq : q.val < 33) : ¬ MB tb q :=
  fun e => nMP_low h hq (MB_MP q e)
theorem Mr_MB {tb k : ℕ} (h : TB tb) (hk : 6 ≤ k) (hk' : k < 23) (q : Reg)
    (hq : q = lc tb k ∨ Scr (tb + 64) 8 q) : MB tb q :=
  hq.elim (fun e => e ▸ MB_lc h hk hk') (MB_cb (by norm_num) q)
theorem Mr2_MB {tb k k' : ℕ} (h : TB tb) (hk : 6 ≤ k) (hk' : k < 23) (hl : 6 ≤ k') (hl' : k' < 23)
    (q : Reg) (hq : q = lc tb k ∨ q = lc tb k' ∨ Scr (tb + 64) 8 q) : MB tb q := by
  rcases hq with e | e | e
  · exact e ▸ MB_lc h hk hk'
  · exact e ▸ MB_lc h hl hl'
  · exact MB_cb (by norm_num) q e
def M3w (tb : ℕ) (q : Reg) : Prop :=
  q = lc tb 14 ∨ q = lc tb 21 ∨ q = lc tb 22 ∨ Scr (tb + 64) 8 q
theorem M3w_MB {tb : ℕ} (h : TB tb) (q : Reg) (hq : M3w tb q) : MB tb q := by
  rcases hq with e | e | e | e
  · exact e ▸ MB_lc h (by norm_num) (by norm_num)
  · exact e ▸ MB_lc h (by norm_num) (by norm_num)
  · exact e ▸ MB_lc h (by norm_num) (by norm_num)
  · exact MB_cb (by norm_num) q e
theorem pow_step {B : ℕ} (hB : 16 ≤ B) (k : ℕ) {l : ℕ} (hl : l = k + 1 := by norm_num) :
    16 * B ^ k ≤ B ^ l := by
  subst hl; rw [pow_succ]; nlinarith [Nat.zero_le (B ^ k)]
theorem setP_spec {tb : ℕ} (hT : TB tb) {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s)
    (hw : 1 ≤ w) :
    Terminates x w (setP tb) s
      (fun s' => s'.reg (lc tb 10) = 1 ∧ s'.reg (lc tb 6) = s.reg (lc tb 14) ∧
        SP x w (fun q => q = lc tb 10 ∨ q = lc tb 6) s s') 3 := by
  have h1 : (1 : ℕ) < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set s1 := setReg s (lc tb 10) 0 with hs1
  set s2 := setReg s1 (lc tb 10) 1 with hs2
  have e2 : Op.sem x w (.inc (lc tb 10)) s1 = s2 := by
    rw [sem_inc s1 (lc tb 10) (by rw [hs1, setReg_reg_self]; simpa using h1)]
    simp [hs1, hs2]
  unfold setP
  refine T_op_seq (T_op_seq (T_op ?_))
  rw [sem_clr, ← hs1, e2, sem_mov]
  have h14 : s2.reg (lc tb 14) = s.reg (lc tb 14) := by
    simp only [hs2, hs1]; rw [setReg_reg_ne _ _ (lc_ne hT), setReg_reg_ne _ _ (lc_ne hT)]
  have h21 : SP x w (fun q => q = lc tb 10 ∨ q = lc tb 6) s s2 :=
    (SP.set hR hH (Or.inl rfl) (Nat.two_pow_pos w)).trans
      (SP.set (hR.setReg (Nat.two_pow_pos w)) hH (Or.inl rfl) h1)
  refine ⟨?_, by rw [setReg_reg_self, h14],
    h21.trans (SP.set h21.2.2.2.1 h21.2.2.2.2 (Or.inr rfl) (by rw [h14]; exact hR _))⟩
  rw [setReg_reg_ne _ _ (lc_ne hT), hs2, setReg_reg_self]
theorem detVal_le {D : ℤ} {K : ℕ} (h : |D| < 2 ^ K) : detVal K D ≤ K := by
  by_cases hD : D = 0
  · rw [(detVal_eq_K h).2 hD]
  · rw [detVal_ne hD]; exact (padic_lt hD h).le
def ThrAt (x cat : List Bool) (n d : ℕ) (a : Src) (wb i j : ℕ) : Prop :=
  thrZ x cat n (pA n d a wb) i j
theorem dvMB {tb k : ℕ} (h : TB tb) (hk : 6 ≤ k) (hk' : k < 23) (q : Reg)
    (hq : q = RMd ∨ q = RMi ∨ q = RMj ∨ q = lc tb k ∨ Scr (tb + 64) 216 q) : MB tb q := by
  rcases hq with e | e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact e ▸ MB_lc h hk hk'
  · exact MB_cb (by norm_num) q e
def TS (x cat : List Bool) (n d : ℕ) (a : Src) (wb tf te k l : ℕ) : Prop :=
  (tf = 0 ∧ ∀ i j, (i < k ∨ (i = k ∧ j < l)) → i < j → j < n + d → adjX x n d i j = true →
    ¬ ThrAt x cat n d a wb i j) ∨
  (tf = 1 ∧ ∃ i j, i < j ∧ j < n + d ∧ adjX x n d i j = true ∧ ThrAt x cat n d a wb i j ∧
    te = i * gN2 n + j)
def MS (tb : ℕ) (q : Reg) : Prop :=
  q = RMd ∨ q = RMi ∨ q = RMj ∨ Scr (tb + 4) 19 q ∨ Scr (tb + 30) 314 q
theorem MB_MS {tb : ℕ} (q : Reg) (hq : MB tb q) : MS tb q := by
  rcases hq with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right; left; unfold Scr at *; omega
  · right; right; right; right; exact h
theorem MS_MP {tb : ℕ} (q : Reg) (hq : MS tb q) : MP tb q := by
  rcases hq with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · right; right; right; unfold Scr at *; omega
  · right; right; right; unfold Scr at *; omega
theorem MS_lc {tb k : ℕ} (h : TB tb) (hk : 4 ≤ k) (hk' : k < 23) : MS tb (lc tb k) := by
  right; right; right; left; unfold Scr; rw [lc_val h (by omega)]; omega
theorem loop2_cost {B N X : ℕ} (hB : 16 ≤ B) (hN : N + 1 ≤ B) (hX : X ≤ 4 * B ^ 36) :
    (N + 1) * ((N + 1) * (X + 2) + 3) + 1 + 1 ≤ B ^ 40 := by
  have hY : 1 ≤ B ^ 36 := Nat.one_le_pow _ _ (by omega)
  calc (N + 1) * ((N + 1) * (X + 2) + 3) + 1 + 1 = (N + 1) * ((N + 1) * (X + 2) + 3) + 2 := by ring
    _ ≤ B * (B * (4 * B ^ 36 + 2) + 3) + 2 := by gcongr
    _ ≤ B * (B * (B * B * B ^ 36)) := by
        have e1 : B * B ≤ B * B * B ^ 36 := Nat.le_mul_of_pos_right _ hY
        have e2 : B ≤ B * B := Nat.le_mul_self B
        have e4 : 16 * (B * B * B ^ 36) ≤ B * (B * B * B ^ 36) := Nat.mul_le_mul_right _ hB
        have e5 : 16 * (B * (B * B * B ^ 36)) ≤ B * (B * (B * B * B ^ 36)) :=
          Nat.mul_le_mul_right _ hB
        have : B * (B * (4 * B ^ 36 + 2) + 3) + 2 = 4 * (B * B * B ^ 36) + 2 * (B * B) + 3 * B + 2 := by
          ring
        rw [this]
        generalize B * B * B ^ 36 = Z at *
        generalize B * B = B2 at *
        omega
    _ = B ^ 40 := by ring
theorem Sz.lt_w3 {n L C w : ℕ} (h : Sz n L C w) {v : ℕ}
    (hv : v ≤ 3 * (2 ^ gB n + C + gK n + 16)) : v < 2 ^ w := by
  apply h.lt_w
  have h16 : 16 ≤ 2 ^ gB n + C + gK n + 16 := Nat.le_add_left _ _
  generalize 2 ^ gB n + C + gK n + 16 = T at *
  calc v ≤ T * T := le_trans hv (Nat.mul_le_mul_right _ (by omega))
    _ = T ^ 2 := by ring
    _ ≤ T ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
end CatalyticMatching.Impl.P2
end

section
namespace CatalyticMatching.Impl.P2
open CatalyticMatching.Impl CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
section
variable (L : LibOps) (hL : LibOK L) (R : RankOps) (ent2 : EntCode)
include hL
theorem wvP_spec {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (hc : Ctx x w n d a wb tb s)
    (hk : s.reg (lc tb 4) < n + d) (hl : s.reg (lc tb 5) < n + d) :
    Terminates x w (wvP L tb) s
      (fun s' => s'.reg (lc tb 14) = s.reg (lc tb 4) * gN2 n + s.reg (lc tb 5) ∧
        s'.reg (lc tb 22) = wV s.cat (gN2 n) (pA n d a wb) (s.reg (lc tb 4)) (s.reg (lc tb 5)) ∧
        SP x w (M3w tb) s s')
      (Bb x.length s.cat.length w n ^ 3) := by
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hN2 := hc.N2
  have hblk := hc.blk
  have hcat := hc.cat_ge
  have hT0 := Nat.zero_le (2 ^ gB n)
  have hbb := hz.hbb
  have hS2 := hz.hS
  have hBg := hz.Bb_ge
  have hB16 := hz.b16
  have hbl := hz.b_le_base
  have hcl := hz.le_base
  have hbw := hz.base_lt_w
  have hN2b := hz.hN2
  set k := s.reg (lc tb 4) with hk_def
  set l := s.reg (lc tb 5) with hl_def
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  have hkn : k * gN2 n + l < gS n := by
    unfold gS; have : (k + 1) * gN2 n ≤ gN2 n * gN2 n := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hidx : (k * gN2 n + l) * gB n + gB n ≤ gBS n := by
    unfold gBS; have := Nat.mul_le_mul_right (gB n) (show k * gN2 n + l + 1 ≤ gS n by omega)
    nlinarith
  unfold wvP
  refine Terminates.seq' (T_mul L hL hT (M := fun q => q = lc tb 14 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 14) (lc tb 4) RN2
    (Or.inl rfl) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) s hc.R hc.H (hz.mul_ok (by omega) (by rw [hc.RN2]; omega)))
    (fun s1 hs1 => ?_) (B₂ := 2 + 20 * (w + 2) + 10 * (C + C + 2)) ?_
  rotate_left
  · have : 20 * (w + 2) + (2 + 20 * (w + 2) + 10 * (C + C + 2)) ≤ 256 * B := by omega
    have := pow_step hB16 1 (l := 2); have := pow_step hB16 2 (l := 3)
    generalize B ^ 3 = B3 at *; generalize B ^ 2 = B2 at *; simp only [pow_one] at *; omega
  obtain ⟨h1v, h1⟩ := hs1
  rw [hc.RN2, ← hk_def] at h1v
  have h1j : s1.reg (lc tb 5) = l := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  have h1' : SP x w (MB tb) s s1 := h1.mono (Mr_MB hT (by norm_num) (by norm_num))
  have hc1 : Ctx x w n d a wb tb s1 := hc.sp (h1'.mono MB_MP)
  refine (T_op_seq (B := 1 + 20 * (w + 2) + 10 * (C + C + 2)) ?_).mono (fun _ h => h) (by omega)
  rw [sem_add s1 (lc tb 14) (lc tb 5) (by rw [h1v, h1j]; omega)]
  set s2 := setReg s1 (lc tb 14) (s1.reg (lc tb 14) + s1.reg (lc tb 5)) with hs2
  have h2v : s2.reg (lc tb 14) = k * gN2 n + l := by simp [hs2, h1v, h1j]
  have h12 : SP x w (fun q => q = lc tb 14 ∨ Scr (tb + 64) 8 q) s1 s2 :=
    SP.set h1.2.2.2.1 h1.2.2.2.2 (Or.inl rfl) (by rw [h1v, h1j]; omega)
  have h12' := h12.mono (Mr_MB hT (by norm_num) (by norm_num))
  have hc2 : Ctx x w n d a wb tb s2 := hc1.sp (h12'.mono MB_MP)
  refine Terminates.seq' (T_mul L hL hT (M := fun q => q = lc tb 21 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 21) (lc tb 14) RB
    (Or.inl rfl) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) s2 hc2.R hc2.H
    (hz.mul_ok (by rw [h2v]; omega) (by rw [hc2.RB]; omega)))
    (fun s3 hs3 => ?_) (B₂ := 1 + 10 * (C + C + 2)) (by omega)
  obtain ⟨h3v, h3⟩ := hs3
  rw [h2v, hc2.RB] at h3v
  have h3' := h3.mono (Mr_MB hT (by norm_num) (by norm_num))
  have hc3 : Ctx x w n d a wb tb s3 := hc2.sp (h3'.mono MB_MP)
  refine (T_op_seq (B := 10 * (C + C + 2)) ?_).mono (fun _ h => h) (by omega)
  have h3w : s3.reg RWb = wb := hc3.hwb
  have hadd : (k * gN2 n + l) * gB n + wb ≤ C := by nlinarith
  rw [sem_add s3 (lc tb 21) RWb (by rw [h3v, h3w]; omega)]
  set s4 := setReg s3 (lc tb 21) (s3.reg (lc tb 21) + s3.reg RWb) with hs4
  have h4v : s4.reg (lc tb 21) = (k * gN2 n + l) * gB n + wb := by simp [hs4, h3v, h3w]
  have h34 : SP x w (fun q => q = lc tb 21 ∨ Scr (tb + 64) 8 q) s3 s4 :=
    SP.set h3.2.2.2.1 h3.2.2.2.2 (Or.inl rfl) (by rw [h3v, h3w]; omega)
  have h34' := h34.mono (Mr_MB hT (by norm_num) (by norm_num))
  have hc4 : Ctx x w n d a wb tb s4 := hc3.sp (h34'.mono MB_MP)
  have h4c : s4.cat = s.cat := by rw [h34.2.1, h3.2.1, h12.2.1, h1.2.1]
  have h4b : s4.reg RB = gB n := hc4.RB
  refine (T_readBits L hL hT (M := fun q => q = lc tb 22 ∨ Scr (tb + 64) 8 q)
    (fun q hq => Or.inr hq) (lc tb 22) (lc tb 21) RB
    (Or.inl rfl) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) s4 hc4.R hc4.H (by rw [h4b]; exact hz.b_lt_w)
    (by rw [h4v, h4b, h4c, ← hC]; omega)).mono ?_ ?_
  · rintro s5 ⟨h5v, h5⟩
    have h5' := h5.mono (Mr_MB hT (by norm_num) (by norm_num))
    refine ⟨?_, ?_, (((h1.mono (fun q hq => hq.elim Or.inl (fun e => Or.inr (Or.inr (Or.inr e))))).trans
      (h12.mono (fun q hq => hq.elim Or.inl (fun e => Or.inr (Or.inr (Or.inr e)))))).trans
      ((h3.mono (fun q hq => hq.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr (Or.inr e))))).trans
      (h34.mono (fun q hq => hq.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr (Or.inr e))))))).trans
      (h5.mono (fun q hq => hq.elim (fun e => Or.inr (Or.inr (Or.inl e))) (fun e => Or.inr (Or.inr (Or.inr e)))))⟩
    · rw [h5.reg (q := lc tb 14) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h34.reg (q := lc tb 14) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)),
        h3.reg (q := lc tb 14) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2v]
    · rw [h5v, h4v, h4b, h4c]
      unfold wV; simp only [pA]; rw [add_comm]
  · have := hc4.H.2
    rw [h4v, h4b, h4c] at *
    rw [h4c] at this
    omega
theorem cmpP_spec {n d : ℕ} {a : Src} {wb tb : ℕ} {s : St NR} (hc : Ctx x w n d a wb tb s)
    (h7 : s.reg (lc tb 7) ≤ gK n) (h8 : s.reg (lc tb 8) ≤ gK n)
    (h22 : s.reg (lc tb 22) < 2 ^ gB n) :
    Terminates x w (cmpP L tb) s
      (fun s' => SP x w (MB tb) s s' ∧
        (s.reg (lc tb 7) / gs n = s.reg (lc tb 8) / gs n + s.reg (lc tb 22) + s.reg (lc tb 22) →
          s'.reg (lc tb 10) = 1 ∧ s'.reg (lc tb 6) = s.reg (lc tb 14)) ∧
        (¬ s.reg (lc tb 7) / gs n = s.reg (lc tb 8) / gs n + s.reg (lc tb 22) + s.reg (lc tb 22) →
          s'.reg (lc tb 10) = s.reg (lc tb 10) ∧ s'.reg (lc tb 6) = s.reg (lc tb 6)))
      (Bb x.length s.cat.length w n ^ 3) := by
  have hT := hc.hT
  have hT1 := hT.1
  have hT2 := hT.le
  have hz := hc.sz
  have hT0 := Nat.zero_le (2 ^ gB n)
  have hBg := hz.Bb_ge
  have hB16 := hz.b16
  have hbl := hz.b_le_base
  have hKl := hz.K_le_base
  have hbw := hz.base_lt_w
  have hσ : 0 < gs n := by unfold gs; omega
  set C := s.cat.length with hC
  set B := Bb x.length C w n with hB
  unfold cmpP
  refine Terminates.seq' (T_divmod L hL hT
    (M := fun q => q = lc tb 15 ∨ q = lc tb 13 ∨ Scr (tb + 64) 8 q) (fun q hq => Or.inr (Or.inr hq))
    (lc tb 15) (lc tb 13) (lc tb 7) Rs (Or.inl rfl) (Or.inr (Or.inl rfl))
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (lc_ne hT) s hc.R hc.H (by rw [hc.Rs]; exact hσ))
    (fun s1 hs1 => ?_) (B₂ := 20 * (gK n + 2) + 20) ?_
  rotate_left
  · rw [hc.Rs]
    have : (s.reg (lc tb 7)) / gs n ≤ gK n := le_trans (Nat.div_le_self _ _) h7
    have : 20 * (gK n + 2) + (20 * (gK n + 2) + 20) ≤ 256 * B := by omega
    have := pow_step hB16 1 (l := 2); have := pow_step hB16 2 (l := 3)
    have : 20 * ((s.reg (lc tb 7)) / gs n + 2) ≤ 20 * (gK n + 2) := by omega
    generalize B ^ 3 = B3 at *; generalize B ^ 2 = B2 at *; simp only [pow_one] at *; omega
  obtain ⟨h1q, -, h1⟩ := hs1
  rw [hc.Rs] at h1q
  have h1' := h1.mono (Mr2_MB hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc1 : Ctx x w n d a wb tb s1 := hc.sp (h1'.mono MB_MP)
  have h18 : s1.reg (lc tb 8) = (s.reg (lc tb 8)) := h1.reg (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))
  refine Terminates.seq' (T_divmod L hL hT
    (M := fun q => q = lc tb 16 ∨ q = lc tb 13 ∨ Scr (tb + 64) 8 q) (fun q hq => Or.inr (Or.inr hq))
    (lc tb 16) (lc tb 13) (lc tb 8) Rs (Or.inl rfl) (Or.inr (Or.inl rfl))
    (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num)) (lc_nscr hT (by norm_num))
    (rg_nscr hT (by norm_num)) (lc_ne hT) s1 hc1.R hc1.H (by rw [hc1.Rs]; exact hσ))
    (fun s2 hs2 => ?_) (B₂ := 10) ?_
  rotate_left
  · rw [hc1.Rs, h18]
    have : (s.reg (lc tb 8)) / gs n ≤ gK n := le_trans (Nat.div_le_self _ _) h8
    omega
  obtain ⟨h2q, -, h2⟩ := hs2
  rw [hc1.Rs, h18] at h2q
  have h2' := h2.mono (Mr2_MB hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc2 : Ctx x w n d a wb tb s2 := hc1.sp (h2'.mono MB_MP)
  have h222 : s2.reg (lc tb 22) = (s.reg (lc tb 22)) := by rw [h2.reg (q := lc tb 22) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1.reg (q := lc tb 22) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))]
  have h215 : s2.reg (lc tb 15) = (s.reg (lc tb 7)) / gs n := by rw [h2.reg (q := lc tb 15) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1q]
  have hq8 : (s.reg (lc tb 8)) / gs n ≤ gK n := le_trans (Nat.div_le_self _ _) h8
  refine (T_op_seq (T_op_seq (B := 8) ?_)).mono (fun _ h => h) (by omega)
  have a1 : s2.reg (lc tb 16) + s2.reg (lc tb 22) < 2 ^ w := by
    rw [h2q, h222]; exact hz.lt_w3 (by omega)
  rw [sem_add s2 (lc tb 16) (lc tb 22) a1]
  set s3 := setReg s2 (lc tb 16) (s2.reg (lc tb 16) + s2.reg (lc tb 22)) with hs3
  have h3q : s3.reg (lc tb 16) = s.reg (lc tb 8) / gs n + s.reg (lc tb 22) := by
    rw [hs3, setReg_reg_self, h2q, h222]
  have h322 : s3.reg (lc tb 22) = s.reg (lc tb 22) := by
    rw [hs3, setReg_reg_ne _ _ (lc_ne hT), h222]
  have a2 : s3.reg (lc tb 16) + s3.reg (lc tb 22) < 2 ^ w := by
    rw [h3q, h322]; exact hz.lt_w3 (by omega)
  rw [sem_add s3 (lc tb 16) (lc tb 22) a2]
  set s4 := setReg s3 (lc tb 16) (s3.reg (lc tb 16) + s3.reg (lc tb 22)) with hs4
  have h4q : s4.reg (lc tb 16) = (s.reg (lc tb 8)) / gs n + (s.reg (lc tb 22)) + (s.reg (lc tb 22)) := by
    rw [hs4, setReg_reg_self, h3q, h322]
  have h415 : s4.reg (lc tb 15) = (s.reg (lc tb 7)) / gs n := by
    rw [hs4, setReg_reg_ne _ _ (lc_ne hT), hs3, setReg_reg_ne _ _ (lc_ne hT), h215]
  have h3R : RegOK w s3 := hc2.R.setReg a1
  have h4R : RegOK w s4 := h3R.setReg a2
  have h24 : SP x w (fun q => q = lc tb 16 ∨ q = lc tb 13 ∨ Scr (tb + 64) 8 q) s2 s4 :=
    (SP.set hc2.R hc2.H (Or.inl rfl) a1).trans (SP.set h3R hc2.H (Or.inl rfl) a2)
  have h24' := h24.mono (Mr2_MB hT (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hc4 : Ctx x w n d a wb tb s4 := hc2.sp (h24'.mono MB_MP)
  have h04 : SP x w (MB tb) s s4 := (h1'.trans h2').trans h24'
  have keep10 : s4.reg (lc tb 10) = s.reg (lc tb 10) := by
    rw [h24.reg (q := lc tb 10) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2.reg (q := lc tb 10) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1.reg (q := lc tb 10) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))]
  have keep6 : s4.reg (lc tb 6) = s.reg (lc tb 6) := by
    rw [h24.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1.reg (q := lc tb 6) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))]
  have keep14 : s4.reg (lc tb 14) = s.reg (lc tb 14) := by
    rw [h24.reg (q := lc tb 14) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h2.reg (q := lc tb 14) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega)), h1.reg (q := lc tb 14) (by (simp (disch := first | assumption | norm_num) only [not_or, Scr, ← Fin.val_inj, Ne, lc_val, rg_val', RMd, RMi, RMj, RN, RN2, RB, RK, Rs, RWb, RDim, RDd, RSb, RSt, RSw, RSp, RPe, RPy, RZf, RMf, RMb, RMst, RWst, RWw, RPi, RZu, MP] <;> omega))]
  refine Terminates.ite' (B := 5) (fun hc1 => Terminates.skip' ?_) (fun hc1 => ?_) (by norm_num)
  · simp only [eval_lt, decide_eq_true_eq, h4q, h415] at hc1
    exact ⟨h04, fun e => by omega, fun _ => ⟨keep10, keep6⟩⟩
  simp only [eval_lt, decide_eq_false_iff_not, not_lt, h4q, h415] at hc1
  refine Terminates.ite' (B := 4) (fun hc2 => Terminates.skip' ?_) (fun hc2 => ?_) (by omega)
  · simp only [eval_lt, decide_eq_true_eq, h4q, h415] at hc2
    exact ⟨h04, fun e => by omega, fun _ => ⟨keep10, keep6⟩⟩
  simp only [eval_lt, decide_eq_false_iff_not, not_lt, h4q, h415] at hc2
  refine (setP_spec hT h4R hc4.H (by have := hz.b_lt_w; omega)).mono ?_ (by omega)
  rintro s5 ⟨h5a, h5b, h5⟩
  refine ⟨h04.trans (h5.mono (fun q hq => hq.elim (fun e => e ▸ MB_lc hT (by norm_num) (by norm_num))
    (fun e => e ▸ MB_lc hT (by norm_num) (by norm_num)))), fun _ => ⟨h5a, by rw [h5b, keep14]⟩,
    fun e => absurd (by omega) e⟩
end
end CatalyticMatching.Impl.P2
end


