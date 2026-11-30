-- Prove2me | Definitions.hex_d4.hex_7a.Def_DetPermanentApprox_P_08_evB
-- name    : DetPermanentApprox_P_08_evB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:42:04.29146+00:00
-- url     : https://prove2.me/theorems/d47af763-4ebf-494b-b918-6151cb6c6c44
-- title:
--   Matching enumeration on the real RAM, part 2: complete evaluation program
-- statement:
--   The complete enumeration program computing the edge weights $w_{ic}=C_{ic}x_ix_c$, the matching sums $M_j$ and vertex-covering sums for $1\le j\le m$, with cost $600(m+1)^2(n+1)^{2m+2}$, and bit-length bounds for its written values.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Definitions.hex_4c.hex_80.Def_DetPermanentApprox_Alg_Eval
import Definitions.hex_91.hex_a7.Def_DetPermanentApprox_RAM_Bits
import Definitions.hex_b0.hex_c1.Def_DetPermanentApprox_P_07_evA

-- ===== Sol_BGLUE_ev_stages =====
section

/-!
# RAMEVAL: all stages `j = 1..m` and the closed-form cost bound
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

/-- Stages `j = 1, …, k` (offsets `o = 0, …, k-1`). -/
def stages (pb rb kC kM kDM m : ℕ) : ℕ → Stmt
  | 0 => skip
  | k + 1 => seq (stages pb rb kC kM kDM m k) (stage pb rb kC kM kDM m k)

theorem not_mem_Rset_of {n m o kM kDM k : ℕ} (hkM : kM < 64) (hkDM : kDM < 64) (h1 : k ≠ kM)
    (h2 : k ≠ kDM) (hk : k < 64) (idx : ℤ) : addr k idx ∉ Rset n m o kM kDM := by
  intro ha
  rcases ha with h | ⟨z, -, -, h⟩
  · exact h1 ((addr_inj hk hkM).1 h).1
  · exact h2 ((addr_inj hk hkDM).1 h).1

theorem idx_mod {m o o' : ℕ} {z z' : ℤ} (hz : 0 ≤ z) (hz' : 0 ≤ z') (ho : o < m) (ho' : o' < m)
    (h : z * m + o = z' * m + o') : o = o' := by
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hoi : (o : ℤ) < m := by exact_mod_cast ho
  have hoi' : (o' : ℤ) < m := by exact_mod_cast ho'
  rcases lt_trichotomy z z' with hl | rfl | hl
  · have : z + 1 ≤ z' := hl
    nlinarith [mul_nonneg (sub_nonneg.2 this) hm0, (by positivity : (0 : ℤ) ≤ o')]
  · exact_mod_cast (by linarith : (o : ℤ) = o')
  · have : z' + 1 ≤ z := hl
    nlinarith [mul_nonneg (sub_nonneg.2 this) hm0, (by positivity : (0 : ℤ) ≤ o)]

theorem Rset_disj {n m o o' kM kDM : ℕ} (hkM : kM < 64) (hkDM : kDM < 64) (hMD : kM ≠ kDM)
    (ho : o < m) (ho' : o' < m) (hne : o ≠ o') {a : ℤ} (ha : a ∈ Rset n m o kM kDM) :
    a ∉ Rset n m o' kM kDM := by
  intro hb
  rcases ha with rfl | ⟨z, hz0, -, rfl⟩ <;> rcases hb with h | ⟨z', hz0', -, h⟩
  · have := ((addr_inj hkM hkM).1 h).2; exact hne (by exact_mod_cast this)
  · exact hMD ((addr_inj hkM hkDM).1 h).1
  · exact hMD ((addr_inj hkDM hkM).1 h).1.symm
  · exact hne (idx_mod hz0 hz0' ho ho' ((addr_inj hkDM hkDM).1 h).2)

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop} {pb rb kC kM kDM m n : ℕ}
  {Cf wf : ℕ → ℕ → ℝ} {E Ew : ℕ} {wmax Vmax : ℝ}

theorem stages_spec (henv : ∀ o < m, Env okR okP n m o kC kM kDM wf E Ew wmax Vmax)
    (hMD : kM ≠ kDM) (hV2 : (((n : ℝ) + 1) ^ 2 * wmax) ^ m * (2 * m + 1) ≤ Vmax)
    {σ : St} (hσ : RegBound okR okP σ) (hN : σ.ptrs (preg pb 0 6) = n)
    (hC : ∀ i c, i < n → c < n → σ.mem (addr kC (i * n + c)) = Cf i c)
    (hW : ∀ i c, i < n → c < n → σ.mem (addr (kC + 1) (i * n + c)) = wf i c) :
    ∀ k ≤ m, ∃ y t, Exec (RegBound okR okP) (stages pb rb kC kM kDM m k) σ y t ∧
      t ≤ ∑ o ∈ Finset.range k, costS n m o ∧ RegBound okR okP y ∧
      (∀ o < k, ∀ a ∈ Rset n m o kM kDM,
        y.mem a = contrib n m o kM kDM Cf wf (o + 1) 0 ii0 (cc0 n) a) ∧
      (∀ a, (∀ o < k, a ∉ Rset n m o kM kDM) → y.mem a = σ.mem a) ∧
      (∀ p, (p < pb ∨ pb + 12 * (m + 1) ≤ p ∨ p = preg pb 0 6) → y.ptrs p = σ.ptrs p) ∧
      (∀ r, (r < rb ∨ rb + m + 2 ≤ r) → y.regs r = σ.regs r)
  | 0, _ => ⟨σ, 0, .skip hσ, by simp, hσ, fun o ho => absurd ho (by omega), fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  | k + 1, hk => by
    obtain ⟨y, t, e, ht, hy, hyR, hyo, hyp, hyr⟩ := stages_spec henv hMD hV2 hσ hN hC hW k (by omega)
    have env := henv k (by omega)
    have hkC := env.hkC; have hkM := env.hkM; have hkDM := env.hkDM
    have hout : ∀ k' idx, k' ≠ kM → k' ≠ kDM → k' < 64 → y.mem (addr k' idx) = σ.mem (addr k' idx) :=
      fun k' idx h1 h2 h3 => hyo _ fun o _ => not_mem_Rset_of hkM hkDM h1 h2 h3 idx
    obtain ⟨y', t', e', ht', hy', hR', hO', hp', hr'⟩ := stage_spec (pb := pb) (rb := rb) (Cf := Cf) env hMD hV2
      hy ((hyp _ (Or.inr (Or.inr rfl))).trans hN)
      (fun i c hi hc => by
        rw [hout _ _ env.hM1.symm env.hD1.symm (by omega)]; exact hC i c hi hc)
      (fun i c hi hc => by
        rw [hout _ _ env.hM2.symm env.hD2.symm hkC]; exact hW i c hi hc)
    refine ⟨y', t + t', .seq e e', ?_, hy', ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; omega
    · intro o ho a ha
      by_cases hok : o = k
      · subst hok; exact hR' a ha
      · rw [hO' a (Rset_disj hkM hkDM hMD (by omega) (by omega) hok ha)]
        exact hyR o (by omega) a ha
    · intro a ha
      rw [hO' a (ha k (by omega))]
      exact hyo a fun o ho => ha o (by omega)
    · intro p hp; rw [hp' p hp, hyp p hp]
    · intro r hr; rw [hr' r hr, hyr r hr]

end

/-! ## Closed-form cost bounds -/

theorem costG_le (n m : ℕ) : ∀ d, costG n m d ≤ 300 * (m + 1) * (n + 1) ^ (2 * d + 2)
  | 0 => by
    simp only [costG, Nat.mul_zero, Nat.zero_add]
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | d + 1 => by
    have ih := costG_le n m d
    set X := 300 * (m + 1) * (n + 1) ^ (2 * d + 2)
    have hX : 300 * (m + 1) * (n + 1) ^ 2 ≤ X := by
      simp only [X]
      have : (n + 1) ^ 2 ≤ (n + 1) ^ (2 * d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mul_le_mul_left _ this
    have hgoal : 300 * (m + 1) * (n + 1) ^ (2 * (d + 1) + 2) = (n + 1) ^ 2 * X := by
      simp only [X]; ring
    rw [hgoal]
    simp only [costG]
    have h1 : n * (n * (costG n m d + 67 * m + 74) + 64 * m + 6) ≤
        n * n * X + n * n * (67 * m + 74) + n * (64 * m + 6) := by
      have := Nat.mul_le_mul_left (n * n) ih
      nlinarith
    have h2 : (n + 1) ^ 2 * X = n * n * X + (2 * n + 1) * X := by ring
    have h3 : n * n * (67 * m + 74) + n * (64 * m + 6) + (64 * m + 67 * n + 8) ≤
        75 * (m + 1) * (n + 1) ^ 2 := by nlinarith
    have h4 : 75 * (m + 1) * (n + 1) ^ 2 ≤ (2 * n + 1) * X := by nlinarith
    omega

theorem costS_le (n m o : ℕ) (ho : o < m) : costS n m o ≤ 450 * (m + 1) * (n + 1) ^ (2 * m + 2) := by
  have h1 := costG_le n m (o + 1)
  have h2 : (n + 1) ^ (2 * (o + 1) + 2) ≤ (n + 1) ^ (2 * m + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (n + 1) ^ 2 ≤ (n + 1) ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  simp only [costS]
  have h5 : 300 * (m + 1) * (n + 1) ^ (2 * (o + 1) + 2) ≤ 300 * (m + 1) * (n + 1) ^ (2 * m + 2) :=
    Nat.mul_le_mul_left _ h2
  have h6 : 2 * (n * (64 * m + 4) + 1) + 12 ≤ 150 * (m + 1) * (n + 1) ^ 2 := by
    have e : 150 * (m + 1) * (n + 1) ^ 2 = 150 * (m * n * n) + 300 * (m * n) + 150 * m +
      150 * (n * n) + 300 * n + 150 := by ring
    have e' : 2 * (n * (64 * m + 4) + 1) + 12 = 128 * (m * n) + 8 * n + 14 := by ring
    rw [e, e']; omega
  have h7 : 150 * (m + 1) * (n + 1) ^ 2 ≤ 150 * (m + 1) * (n + 1) ^ (2 * m + 2) :=
    Nat.mul_le_mul_left _ h3
  have e : 450 * (m + 1) * (n + 1) ^ (2 * m + 2) = 300 * (m + 1) * (n + 1) ^ (2 * m + 2) +
    150 * (m + 1) * (n + 1) ^ (2 * m + 2) := by ring
  rw [e]; linarith

theorem sum_costS_le (n m : ℕ) :
    ∑ o ∈ Finset.range m, costS n m o ≤ 450 * m * (m + 1) * (n + 1) ^ (2 * m + 2) := by
  calc ∑ o ∈ Finset.range m, costS n m o
      ≤ ∑ _o ∈ Finset.range m, 450 * (m + 1) * (n + 1) ^ (2 * m + 2) :=
        Finset.sum_le_sum fun o ho => costS_le n m o (Finset.mem_range.1 ho)
    _ = 450 * m * (m + 1) * (n + 1) ^ (2 * m + 2) := by simp; ring

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_wloop =====
section

/-!
# RAMEVAL: the edge-weight loop `w_ic = C_ic · x_i · x_{n+c}`

Pointer scratch registers: level-1 fields `preg pb 1 f` (`0` row, `1` column, `2` matrix address,
`3` address of `x_i`, `4` address of `x_{n+c}`, `5` address of `x_n`); real scratch `rb`, `rb+1`.
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM
open scoped BigOperators

def wcol (pb rb : ℕ) : Stmt :=
  seqs [blk [.load rb (preg pb 1 2), .load (rb + 1) (preg pb 1 3), .mul rb rb (rb + 1),
      .load (rb + 1) (preg pb 1 4), .mul rb rb (rb + 1), .pdec (preg pb 1 2),
      .store (preg pb 1 2) rb, .pinc (preg pb 1 2)],
    pdecs (preg pb 1 2) 64, pdecs (preg pb 1 4) 64, op (.pinc (preg pb 1 1))]

def wrow (pb rb : ℕ) : Stmt :=
  seqs [blk [.pset (preg pb 1 1) 0, .pcopy (preg pb 1 4) (preg pb 1 5)],
    whilePgt (preg pb 0 6) (preg pb 1 1) (wcol pb rb), pdecs (preg pb 1 3) 64,
    op (.pinc (preg pb 1 0))]

def wloop (pb rb kC kX : ℕ) : Stmt :=
  seqs [blk [.pset (preg pb 1 0) 0, .pset (preg pb 1 2) (addr kC 0), .pset (preg pb 1 3) (addr kX 0),
      .pset (preg pb 1 5) (addr kX 0), .pset (preg pb 1 1) 0],
    advance (preg pb 0 6) (preg pb 1 1) (preg pb 1 5) 64,
    whilePgt (preg pb 0 6) (preg pb 1 0) (wrow pb rb)]

theorem idx_inj {n i c i' c' : ℕ} (hc : c < n) (hc' : c' < n) (h : i' * n + c' = i * n + c) :
    i' = i ∧ c' = c := by
  have h1 : (i' * n + c') / n = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc', zero_add]
  have h2 : (i * n + c) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]
  have hi : i' = i := by rw [← h1, ← h2, h]
  subst hi
  exact ⟨rfl, by omega⟩

/-- Cells of the `w` array written before position `(i, c)`. -/
def Wr (n i c i' c' : ℕ) : Prop := i' < n ∧ c' < n ∧ (i' < i ∨ (i' = i ∧ c' < c))

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop} {pb rb kC kX m n : ℕ} {Cf : ℕ → ℕ → ℝ} {xf : ℕ → ℝ}

/-- Hypotheses of the edge-weight loop. -/
structure WEnv (okR : ℝ → Prop) (okP : ℤ → Prop) (kC kX m n : ℕ) (Cf : ℕ → ℕ → ℝ)
    (xf : ℕ → ℝ) : Prop where
  hP : ∀ z : ℤ, |z| ≤ PB n m → okP z
  hR1 : ∀ i c, i < n → c < n → okR (Cf i c * xf i)
  hR2 : ∀ i c, i < n → c < n → okR (Cf i c * xf i * xf (n + c))
  hkC : kC + 1 < 64
  hkX : kX < 64
  hX1 : kX ≠ kC
  hX2 : kX ≠ kC + 1

theorem WEnv.okP_addr (env : WEnv okR okP kC kX m n Cf xf) {k : ℕ} (hk : k < 64)
    (idx s : ℤ) (h1 : 0 ≤ idx) (h2 : idx ≤ n * n + 2 * n) (hs : 0 ≤ s) (hs' : s ≤ 64) :
    okP (addr k idx - s) := by
  apply env.hP
  simp only [addr, PB]
  have hn : (0 : ℤ) ≤ n := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  have hk' : (k : ℤ) < 64 := by exact_mod_cast hk
  rw [abs_le]; constructor <;> nlinarith

theorem WEnv.okP_cnt (env : WEnv okR okP kC kX m n Cf xf) (z : ℤ) (h1 : -1 ≤ z)
    (h2 : z ≤ n + 1) : okP z := by
  apply env.hP
  simp only [PB]
  have hn : (0 : ℤ) ≤ n := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  rw [abs_le]; constructor <;> nlinarith

/-- Column-loop invariant of the edge-weight loop. -/
def WK (okR : ℝ → Prop) (okP : ℤ → Prop) (pb rb kC kX n : ℕ) (Cf : ℕ → ℕ → ℝ) (xf : ℕ → ℝ) (σ : St) (i c : ℕ) (y : St) : Prop :=
  RegBound okR okP y ∧
  (∀ p, (p < pb + 12 ∨ pb + 24 ≤ p ∨ p = preg pb 1 5) → y.ptrs p = σ.ptrs p) ∧
  (∀ r, r ≠ rb → r ≠ rb + 1 → y.regs r = σ.regs r) ∧
  y.ptrs (preg pb 1 0) = i ∧ y.ptrs (preg pb 1 1) = c ∧
  y.ptrs (preg pb 1 2) = addr kC (i * n + c) ∧ y.ptrs (preg pb 1 3) = addr kX i ∧
  y.ptrs (preg pb 1 4) = addr kX (n + c) ∧
  (∀ i' c', Wr n i c i' c' → y.mem (addr (kC + 1) (i' * n + c')) = Cf i' c' * xf i' * xf (n + c')) ∧
  (∀ a, (¬ ∃ i' c', Wr n i c i' c' ∧ a = addr (kC + 1) (i' * n + c')) → y.mem a = σ.mem a)

theorem wcol_spec (env : WEnv okR okP kC kX m n Cf xf) {σ : St}
    (hσC : ∀ i c, i < n → c < n → σ.mem (addr kC (i * n + c)) = Cf i c)
    (hσx : ∀ v, v < 2 * n → σ.mem (addr kX v) = xf v)
    {i c : ℕ} (hi : i < n) (hc : c < n) {y : St}
    (hK : WK okR okP pb rb kC kX n Cf xf σ i c y) :
    ∃ y', Exec (RegBound okR okP) (wcol pb rb) y y' (8 + (64 + (64 + (1 + 0)))) ∧
      WK okR okP pb rb kC kX n Cf xf σ i (c + 1) y' := by
  obtain ⟨hb, hp, hr, hI, hC, hA, hX1, hX2, hW, hO⟩ := hK
  have hkC := env.hkC; have hkX := env.hkX
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hi' : (i : ℤ) < n := by exact_mod_cast hi
  have hc' : (c : ℤ) < n := by exact_mod_cast hc
  -- untouched cells
  have hnotW : ∀ k idx, k ≠ kC + 1 → k < 64 → y.mem (addr k idx) = σ.mem (addr k idx) := by
    intro k idx hk hk64
    apply hO
    rintro ⟨i', c', -, h⟩
    exact hk ((addr_inj hk64 (by omega)).1 h).1
  have hCv : y.mem (addr kC (i * n + c)) = Cf i c := by
    rw [hnotW kC _ (by omega) (by omega)]; exact_mod_cast hσC i c hi hc
  have hx1 : y.mem (addr kX i) = xf i := by
    rw [hnotW kX _ env.hX2 hkX]; exact_mod_cast hσx i (by omega)
  have hx2 : y.mem (addr kX (n + c)) = xf (n + c) := by
    rw [hnotW kX _ env.hX2 hkX]; exact_mod_cast hσx (n + c) (by omega)
  have hrb : rb ≠ rb + 1 := by omega
  set L := [RAMInstr.load rb (preg pb 1 2), .load (rb + 1) (preg pb 1 3), .mul rb rb (rb + 1),
      .load (rb + 1) (preg pb 1 4), .mul rb rb (rb + 1), .pdec (preg pb 1 2),
      .store (preg pb 1 2) rb, .pinc (preg pb 1 2)]
  have hB : BOK okR okP L y := by
    simp only [L, BOK_cons, BOK_nil, isStraight_load', isStraight_mul', isStraight_pdec',
      isStraight_store', isStraight_pinc', wok_load, wok_mul, wok_pdec, wok_store, wok_pinc,
      opEff_load, opEff_mul, opEff_pdec, opEff_store, true_and, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [update_self, update_of_ne hrb, update_of_ne hrb.symm, hA, hX1, hCv, hx1]
      exact env.hR1 i c hi hc
    · simp only [update_self, update_of_ne hrb, update_of_ne hrb.symm, hA, hX1, hX2, hCv, hx1, hx2]
      exact env.hR2 i c hi hc
    · rw [hA]; exact env.okP_addr (by omega) _ _ (by positivity) (by nlinarith) (by norm_num)
        (by norm_num)
    · rw [update_self, hA]
      have := env.okP_addr (k := kC) (by omega) (i * n + c) 0 (by positivity) (by nlinarith) le_rfl
        (by norm_num)
      simpa using this
  have e1 := exec_blk L hb hB
  set y1 := runB L y
  have hy1 : y1.regs rb = Cf i c * xf i * xf (n + c) ∧
      (∀ r, r ≠ rb → r ≠ rb + 1 → y1.regs r = y.regs r) ∧ y1.ptrs = y.ptrs ∧
      y1.mem = update y.mem (addr (kC + 1) (i * n + c)) (Cf i c * xf i * xf (n + c)) := by
    simp only [y1, L, runB_cons, runB_nil, opEff_load, opEff_mul, opEff_pdec, opEff_store,
      opEff_pinc]
    refine ⟨?_, fun r h1 h2 => ?_, ?_, ?_⟩
    · simp only [update_self, update_of_ne hrb, update_of_ne hrb.symm, hA, hX1, hX2, hCv, hx1, hx2]
    · simp only [update_of_ne h1, update_of_ne h2]
    · simp only [update_self, update_idem, sub_add_cancel, update_eq_self]
    · rw [update_self, hA]
      have : addr kC (i * n + c) - 1 = addr (kC + 1) (i * n + c) := by
        simp only [addr]; push_cast; ring
      rw [this]
      congr 1
      simp only [update_self, update_of_ne hrb, update_of_ne hrb.symm, hA, hX1, hX2, hCv, hx1, hx2]
  obtain ⟨hy1R, hy1r, hy1p, hy1m⟩ := hy1
  have e2 := exec_pdecs (q := preg pb 1 2) (k := 64) e1.finish (fun u hu => by
    rw [hy1p, hA]
    exact env.okP_addr (by omega) _ _ (by positivity) (by nlinarith) (by positivity)
      (by exact_mod_cast hu))
  set y2 : St := ⟨y1.regs, update y1.ptrs (preg pb 1 2) (y1.ptrs (preg pb 1 2) - (64 : ℕ)), y1.mem⟩
  have e3 := exec_pdecs (q := preg pb 1 4) (k := 64) e2.finish (fun u hu => by
    simp only [y2]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hy1p, hX2]
    exact env.okP_addr hkX _ _ (by positivity) (by nlinarith) (by positivity)
      (by exact_mod_cast hu))
  set y3 : St := ⟨y2.regs, update y2.ptrs (preg pb 1 4) (y2.ptrs (preg pb 1 4) - (64 : ℕ)), y2.mem⟩
  have e4 := exec_opw (isStraight_pinc (preg pb 1 1)) e3.finish (by
    simp only [wok_pinc, y3, y2]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hy1p, hC]; exact env.okP_cnt _ (by omega) (by omega))
  refine ⟨_, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.skip e4.finish)))), e4.finish, ?_, ?_, ?_⟩
  · intro p hp'
    simp only [opEff_pinc, y3, y2]
    rw [update_of_ne (by simp only [preg] at *; omega), update_of_ne (by simp only [preg] at *; omega),
      update_of_ne (by simp only [preg] at *; omega), hy1p]
    exact hp p hp'
  · intro r h1 h2; simp only [opEff_pinc, y3, y2]; rw [hy1r r h1 h2]; exact hr r h1 h2
  · simp only [opEff_pinc, y3, y2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hy1p, hI]
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hy1p, hC]; push_cast; ring
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hy1p, hA]; simp only [addr]; push_cast; ring
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hy1p, hX1]
    · (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hy1p, hX2]; simp only [addr]; push_cast; ring
    · intro i' c' hw
      rw [hy1m]
      by_cases he : i' = i ∧ c' = c
      · obtain ⟨rfl, rfl⟩ := he; rw [update_self]
      · rw [update_of_ne]
        · apply hW i' c'
          obtain ⟨h1, h2, h3⟩ := hw
          refine ⟨h1, h2, ?_⟩
          rcases h3 with h3 | ⟨rfl, h3⟩
          · exact Or.inl h3
          · exact Or.inr ⟨rfl, by omega⟩
        · intro h
          have h' := ((addr_inj (by omega) (by omega)).1 h).2
          have : i' * n + c' = i * n + c := by exact_mod_cast h'
          exact he (idx_inj hc hw.2.1 this)
    · intro a ha
      rw [hy1m]
      have hne : a ≠ addr (kC + 1) (i * n + c) := by
        rintro rfl; exact ha ⟨i, c, ⟨hi, hc, Or.inr ⟨rfl, by omega⟩⟩, rfl⟩
      rw [update_of_ne hne]
      apply hO
      rintro ⟨i', c', ⟨h1, h2, h3⟩, rfl⟩
      have h3' : i' < i ∨ (i' = i ∧ c' < c + 1) := by
        rcases h3 with h3 | ⟨rfl, h3⟩
        · exact Or.inl h3
        · exact Or.inr ⟨rfl, by omega⟩
      exact ha ⟨i', c', ⟨h1, h2, h3'⟩, rfl⟩

theorem wcolLoop_spec (env : WEnv okR okP kC kX m n Cf xf) {σ : St}
    (hN : σ.ptrs (preg pb 0 6) = n)
    (hσC : ∀ i c, i < n → c < n → σ.mem (addr kC (i * n + c)) = Cf i c)
    (hσx : ∀ v, v < 2 * n → σ.mem (addr kX v) = xf v)
    {i : ℕ} (hi : i < n) {y : St} (hK : WK okR okP pb rb kC kX n Cf xf σ i 0 y) :
    ∃ y' t, Exec (RegBound okR okP) (whilePgt (preg pb 0 6) (preg pb 1 1) (wcol pb rb)) y y' t ∧
      t ≤ n * 139 + 1 ∧ WK okR okP pb rb kC kX n Cf xf σ i n y' := by
  have hNv : ∀ c x, WK okR okP pb rb kC kX n Cf xf σ i c x → x.ptrs (preg pb 0 6) = n :=
    fun c x h => by rw [h.2.1 _ (by simp only [preg]; omega)]; exact hN
  obtain ⟨y', t, e, hK', ht⟩ := whilePgt_count (G := RegBound okR okP) (q := preg pb 0 6)
    (q' := preg pb 1 1) (body := wcol pb rb) n (8 + (64 + (64 + (1 + 0))))
    (fun c x => WK okR okP pb rb kC kX n Cf xf σ i c x)
    (by
      intro c hc x hx
      refine ⟨by rw [hNv c x hx, hx.2.2.2.2.1]; push_cast; omega, ?_⟩
      obtain ⟨y', e, hK'⟩ := wcol_spec env hσC hσx hi hc hx
      exact ⟨y', _, e, hK', le_rfl⟩)
    (fun x hx => ⟨by rw [hNv n x hx, hx.2.2.2.2.1], hx.1⟩) y hK
  exact ⟨y', t, e, by omega, hK'⟩

/-- Row-loop invariant of the edge-weight loop. -/
def WR (okR : ℝ → Prop) (okP : ℤ → Prop) (pb rb kC kX n : ℕ) (Cf : ℕ → ℕ → ℝ) (xf : ℕ → ℝ)
    (σ : St) (i : ℕ) (y : St) : Prop :=
  RegBound okR okP y ∧
  (∀ p, (p < pb + 12 ∨ pb + 24 ≤ p ∨ p = preg pb 1 5) → y.ptrs p = σ.ptrs p) ∧
  (∀ r, r ≠ rb → r ≠ rb + 1 → y.regs r = σ.regs r) ∧
  y.ptrs (preg pb 1 0) = i ∧ y.ptrs (preg pb 1 2) = addr kC (i * n) ∧
  y.ptrs (preg pb 1 3) = addr kX i ∧
  (∀ i' c', Wr n i 0 i' c' → y.mem (addr (kC + 1) (i' * n + c')) = Cf i' c' * xf i' * xf (n + c')) ∧
  (∀ a, (¬ ∃ i' c', Wr n i 0 i' c' ∧ a = addr (kC + 1) (i' * n + c')) → y.mem a = σ.mem a)

theorem wrow_spec (env : WEnv okR okP kC kX m n Cf xf) {σ : St}
    (hN : σ.ptrs (preg pb 0 6) = n) (hXB : σ.ptrs (preg pb 1 5) = addr kX n)
    (hσC : ∀ i c, i < n → c < n → σ.mem (addr kC (i * n + c)) = Cf i c)
    (hσx : ∀ v, v < 2 * n → σ.mem (addr kX v) = xf v)
    {i : ℕ} (hi : i < n) {x : St} (hR : WR okR okP pb rb kC kX n Cf xf σ i x) :
    ∃ x' t, Exec (RegBound okR okP) (wrow pb rb) x x' t ∧ t ≤ n * 139 + 68 ∧
      WR okR okP pb rb kC kX n Cf xf σ (i + 1) x' := by
  obtain ⟨hb, hp, hr, hI, hA, hX1, hW, hO⟩ := hR
  have hkX := env.hkX
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hi' : (i : ℤ) < n := by exact_mod_cast hi
  set L := [RAMInstr.pset (preg pb 1 1) 0, .pcopy (preg pb 1 4) (preg pb 1 5)]
  have hB : BOK okR okP L x := by
    simp only [L, BOK_cons, BOK_nil, isStraight_pset', isStraight_pcopy', wok_pset, wok_pcopy,
      true_and, and_true]
    exact env.okP_cnt 0 (by omega) (by omega)
  have e1 := exec_blk L hb hB
  set x1 := runB L x
  have hx1p : x1.ptrs = update (update x.ptrs (preg pb 1 1) 0) (preg pb 1 4) (x.ptrs (preg pb 1 5)) := by
    simp only [x1, L, runB_cons, runB_nil, opEff_pset, opEff_pcopy]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem])
  have hXB' : x.ptrs (preg pb 1 5) = addr kX n := by rw [hp _ (by simp)]; exact hXB
  have hK0 : WK okR okP pb rb kC kX n Cf xf σ i 0 x1 := by
    refine ⟨e1.finish, fun p hp' => ?_, fun r h1 h2 => hr r h1 h2, ?_, ?_, ?_, ?_, ?_, hW, hO⟩
    · rw [hx1p, update_of_ne (by simp only [preg] at *; omega),
        update_of_ne (by simp only [preg] at *; omega)]; exact hp p hp'
    · rw [hx1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hI
    · rw [hx1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); simp
    · rw [hx1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hA]; simp
    · rw [hx1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact hX1
    · rw [hx1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hXB']; simp
  obtain ⟨y, t2, e2, ht2, hK⟩ := wcolLoop_spec env hN hσC hσx hi hK0
  obtain ⟨hby, hpy, hry, hIy, hCy, hAy, hX1y, hX2y, hWy, hOy⟩ := hK
  have e3 := exec_pdecs (q := preg pb 1 3) (k := 64) hby (fun u hu => by
    rw [hX1y]
    exact env.okP_addr hkX _ _ (by positivity) (by nlinarith) (by positivity)
      (by exact_mod_cast hu))
  set y3 : St := ⟨y.regs, update y.ptrs (preg pb 1 3) (y.ptrs (preg pb 1 3) - (64 : ℕ)), y.mem⟩
  have e4 := exec_opw (isStraight_pinc (preg pb 1 0)) e3.finish (by
    simp only [wok_pinc, y3]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hIy]; exact env.okP_cnt _ (by omega) (by omega))
  refine ⟨_, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.skip e4.finish)))), ?_, e4.finish, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [L, List.length_cons, List.length_nil]; omega
  · intro p hp'
    simp only [opEff_pinc, y3]
    rw [update_of_ne (by simp only [preg] at *; omega), update_of_ne (by simp only [preg] at *; omega)]
    exact hpy p hp'
  · intro r h1 h2; exact hry r h1 h2
  · simp only [opEff_pinc, y3]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hIy]; push_cast; ring
  · simp only [opEff_pinc, y3]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hAy]; simp only [addr]; push_cast; ring
  · simp only [opEff_pinc, y3]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hX1y]; simp only [addr]; push_cast; ring
  · intro i' c' hw
    apply hWy
    obtain ⟨h1, h2, h3⟩ := hw
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h3 | ⟨-, h3⟩
    · by_cases h : i' < i
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h2⟩
    · omega
  · intro a ha
    apply hOy
    rintro ⟨i', c', ⟨h1, h2, h3⟩, rfl⟩
    have h3' : i' < i + 1 ∨ (i' = i + 1 ∧ c' < 0) := by
      rcases h3 with h3 | ⟨rfl, -⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    exact ha ⟨i', c', ⟨h1, h2, h3'⟩, rfl⟩

theorem wloop_spec (env : WEnv okR okP kC kX m n Cf xf) {σ : St} (hσ : RegBound okR okP σ)
    (hN : σ.ptrs (preg pb 0 6) = n)
    (hσC : ∀ i c, i < n → c < n → σ.mem (addr kC (i * n + c)) = Cf i c)
    (hσx : ∀ v, v < 2 * n → σ.mem (addr kX v) = xf v) :
    ∃ y t, Exec (RegBound okR okP) (wloop pb rb kC kX) σ y t ∧ t ≤ 140 * (n + 1) ^ 2 ∧
      RegBound okR okP y ∧
      (∀ p, (p < pb + 12 ∨ pb + 24 ≤ p) → y.ptrs p = σ.ptrs p) ∧
      (∀ r, r ≠ rb → r ≠ rb + 1 → y.regs r = σ.regs r) ∧
      (∀ i c, i < n → c < n → y.mem (addr (kC + 1) (i * n + c)) = Cf i c * xf i * xf (n + c)) ∧
      (∀ a, (¬ ∃ i c, i < n ∧ c < n ∧ a = addr (kC + 1) (i * n + c)) → y.mem a = σ.mem a) := by
  have hkC := env.hkC; have hkX := env.hkX
  have hn0 : (0 : ℤ) ≤ n := by positivity
  set L := [RAMInstr.pset (preg pb 1 0) 0, .pset (preg pb 1 2) (addr kC 0),
    .pset (preg pb 1 3) (addr kX 0), .pset (preg pb 1 5) (addr kX 0), .pset (preg pb 1 1) 0]
  have hok0 : okP 0 := env.okP_cnt 0 (by omega) (by omega)
  have hokC : okP (addr kC 0) := by
    simpa using env.okP_addr (k := kC) (by omega) 0 0 le_rfl (by positivity) le_rfl (by norm_num)
  have hokX : okP (addr kX 0) := by
    simpa using env.okP_addr (k := kX) hkX 0 0 le_rfl (by positivity) le_rfl (by norm_num)
  have hB : BOK okR okP L σ := by
    simp only [L, BOK_cons, BOK_nil, isStraight_pset', wok_pset, true_and, and_true]
    exact ⟨hok0, hokC, hokX, hokX, hok0⟩
  have e1 := exec_blk L hσ hB
  set s1 := runB L σ
  have hs1 : s1.regs = σ.regs ∧ s1.mem = σ.mem ∧ s1.ptrs = update (update (update (update (update
      σ.ptrs (preg pb 1 0) 0) (preg pb 1 2) (addr kC 0)) (preg pb 1 3) (addr kX 0))
      (preg pb 1 5) (addr kX 0)) (preg pb 1 1) 0 := by
    simp only [s1, L, runB_cons, runB_nil, opEff_pset]; exact ⟨trivial, trivial, trivial⟩
  obtain ⟨hs1r, hs1m, hs1p⟩ := hs1
  obtain ⟨σ0, t2, e2, ht2, h0r, h0m, h0p⟩ := advance_spec (okR := okR) (okP := okP)
    (qN := preg pb 0 6) (qT := preg pb 1 1) (qA := preg pb 1 5) (s := 64)
    (by simp only [preg]; omega) (by simp only [preg]; omega) (by simp only [preg]; omega)
    e1.finish n (by rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hN]; simp)
    (fun u hu => by
      rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem])
      have hu' : (u : ℤ) ≤ n * 64 := by exact_mod_cast hu
      rw [show addr kX 0 - (u : ℤ) = addr kX (u / 64) - (u % 64 : ℤ) by simp only [addr]; omega]
      apply env.okP_addr hkX
      · positivity
      · have : (u : ℤ) / 64 ≤ n := by omega
        nlinarith
      · omega
      · omega)
    (fun u hu => by rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); exact env.okP_cnt _ (by omega) (by push_cast; omega))
  have hb0 : RegBound okR okP σ0 := e2.finish
  have h0P : ∀ p, (p < pb + 12 ∨ pb + 24 ≤ p) → σ0.ptrs p = σ.ptrs p := by
    intro p hp; rw [h0p, update_of_ne (by simp only [preg]; omega),
      update_of_ne (by simp only [preg]; omega), hs1p]
    repeat rw [update_of_ne (by simp only [preg]; omega)]
  have hN0 : σ0.ptrs (preg pb 0 6) = n := by rw [h0P _ (by simp only [preg]; omega)]; exact hN
  have hXB0 : σ0.ptrs (preg pb 1 5) = addr kX n := by
    rw [h0p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); simp only [addr]; push_cast; ring
  have hσC0 : ∀ i c, i < n → c < n → σ0.mem (addr kC (i * n + c)) = Cf i c := by
    rw [h0m, hs1m]; exact hσC
  have hσx0 : ∀ v, v < 2 * n → σ0.mem (addr kX v) = xf v := by rw [h0m, hs1m]; exact hσx
  have hR0 : WR okR okP pb rb kC kX n Cf xf σ0 0 σ0 := by
    refine ⟨hb0, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · rw [h0p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); simp
    · rw [h0p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); simp
    · rw [h0p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); rw [hs1p]; (simp (disch := (simp only [DetPermanentApprox.RAM.EV.preg, DetPermanentApprox.RAM.EV.rP] at *; omega)) only [Function.update_of_ne, Function.update_self, Function.update_idem]); simp
    · rintro i' c' ⟨-, -, h | ⟨-, h⟩⟩ <;> omega
  have hNv : ∀ i x, WR okR okP pb rb kC kX n Cf xf σ0 i x → x.ptrs (preg pb 0 6) = n :=
    fun i x h => by rw [h.2.1 _ (by simp only [preg]; omega)]; exact hN0
  obtain ⟨y, t3, e3, hRy, ht3⟩ := whilePgt_count (G := RegBound okR okP) (q := preg pb 0 6)
    (q' := preg pb 1 0) (body := wrow pb rb) n (n * 139 + 68)
    (fun i x => WR okR okP pb rb kC kX n Cf xf σ0 i x)
    (by
      intro i hi x hx
      refine ⟨by rw [hNv i x hx, hx.2.2.2.1]; push_cast; omega, ?_⟩
      obtain ⟨x', t, e, ht, h⟩ := wrow_spec env hN0 hXB0 hσC0 hσx0 hi hx
      exact ⟨x', t, e, h, ht⟩)
    (fun x hx => ⟨by rw [hNv n x hx, hx.2.2.2.1], hx.1⟩) σ0 hR0
  obtain ⟨hby, hpy, hry, -, -, -, hWy, hOy⟩ := hRy
  refine ⟨y, 5 + (t2 + (t3 + 0)), .seq e1 (.seq e2 (.seq e3 (.skip e3.finish))), ?_, hby, ?_, ?_,
    ?_, ?_⟩
  · have h1 : n * (n * 139 + 68 + 2) = 139 * n ^ 2 + 70 * n := by ring
    have h2 : t2 ≤ n * 67 + 1 := by simpa using ht2
    nlinarith
  · intro p hp; rw [hpy p (by rcases hp with h | h <;> simp [h]), h0P p hp]
  · intro r h1 h2; rw [hry r h1 h2, h0r, hs1r]
  · intro i c hi hc; exact hWy i c ⟨hi, hc, Or.inl hi⟩
  · intro a ha
    rw [hOy a (by rintro ⟨i, c, ⟨h1, h2, -⟩, rfl⟩; exact ha ⟨i, c, h1, h2, rfl⟩), h0m, hs1m]

end

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_math =====
section

/-!
# RAMEVAL: the functional model `contrib` computes `enumSum` and `enumCov`
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM DetPermanentApprox.Alg DetPermanentApprox.Main
open scoped BigOperators

/-- Extension by zero of a matrix indexed by `Fin n` to `ℕ × ℕ`, cast to `ℝ`. -/
noncomputable def ext {n : ℕ} (C : Fin n → Fin n → ℚ) (i c : ℕ) : ℝ :=
  if h : i < n ∧ c < n then (C ⟨i, h.1⟩ ⟨c, h.2⟩ : ℝ) else 0

/-- Vertex number `z < 2n`: rows `0..n-1`, columns `n..2n-1`. -/
def vtx (n z : ℕ) (h : z < 2 * n) : Vertex n :=
  if hz : z < n then Sum.inl ⟨z, hz⟩ else Sum.inr ⟨z - n, by omega⟩

theorem sum_fin_eq {n : ℕ} (F : Fin n → ℝ) :
    ∑ c : Fin n, F c = ∑ k ∈ Finset.range n, (if h : k < n then F ⟨k, h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < n then F ⟨k, h⟩ else 0) n]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dif_pos c.2]

theorem sum_fin_ite_eq {n r : ℕ} (F : Fin n → ℝ) :
    ∑ i : Fin n, (if r ≤ i.val then F i else 0) =
      ∑ k ∈ Finset.Ico r n, (if h : k < n then F ⟨k, h⟩ else 0) := by
  rw [sum_fin_eq]
  rw [show Finset.Ico r n = (Finset.range n).filter (fun k => r ≤ k) by
    ext k; simp [Finset.mem_Ico]; omega]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  simp only [dif_pos this]

section
variable {n m o kM kDM : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ)

theorem leafList_succ (κ : ℕ) (ii cc : ℕ → ℤ) (i c : ℤ) :
    leafList n m o kM kDM (κ + 1) (update ii (κ + 1) i) (update cc (κ + 1) c) =
      leafList n m o kM kDM κ ii cc ++ [addr kDM (i * m + o), addr kDM ((n + c) * m + o)] := by
  have h : ∀ l ∈ List.range κ,
      (fun l => [addr kDM (update ii (κ + 1) i (l + 1) * m + o),
        addr kDM ((n + update cc (κ + 1) c (l + 1)) * m + o)]) l =
      (fun l => [addr kDM (ii (l + 1) * m + o), addr kDM ((n + cc (l + 1)) * m + o)]) l := by
    intro l hl
    have := List.mem_range.1 hl
    simp only
    rw [update_of_ne (by omega), update_of_ne (by omega)]
  simp only [leafList, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, update_self, List.cons_append]
  rw [List.flatMap_congr h]

theorem enumSum_succ_cast (d r : ℕ) (U : Finset (Fin n)) :
    (enumSum C w (d + 1) r U : ℝ) = ∑ k ∈ Finset.Ico r n, ∑ c ∈ Finset.range n,
      (if h : k < n ∧ c < n then
        (if (⟨c, h.2⟩ : Fin n) ∉ U ∧ 0 < C ⟨k, h.1⟩ ⟨c, h.2⟩ then
          (w ⟨k, h.1⟩ ⟨c, h.2⟩ : ℝ) * (enumSum C w d (k + 1) (insert ⟨c, h.2⟩ U) : ℝ) else 0)
      else 0) := by
  simp only [enumSum, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_mul, Rat.cast_zero]
  rw [sum_fin_ite_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := (Finset.mem_Ico.1 hk).2
  rw [dif_pos hkn, sum_fin_eq]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcn := Finset.mem_range.1 hc
  rw [dif_pos hcn, dif_pos ⟨hkn, hcn⟩]

theorem cast_ite_lt {a : ℚ} : (0 < a) ↔ (0 < (a : ℝ)) := by exact_mod_cast Iff.rfl

/-- Contribution at the `M` cell. -/
theorem contrib_M (hkM : kM < 64) (hkDM : kDM < 64) (hMD : kM ≠ kDM) :
    ∀ d κ (ii cc : ℕ → ℤ) (U : Finset (Fin n)), (∀ c : Fin n, Fresh κ cc c.val ↔ c ∉ U) →
      contrib n m o kM kDM (ext (fun i c => C i c)) (ext w) d κ ii cc (addr kM o) =
        ((leafList n m o kM kDM κ ii cc).count (addr kM o) : ℝ) *
          (enumSum C w d (ii κ + 1).toNat U : ℝ)
  | 0, κ, ii, cc, U, _ => by simp [contrib, enumSum]
  | d + 1, κ, ii, cc, U, hU => by
    simp only [contrib]
    rw [enumSum_succ_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin := (Finset.mem_Ico.1 hi).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcn := Finset.mem_range.1 hc
    rw [dif_pos ⟨hin, hcn⟩]
    have hCe : ext (fun i c => C i c) i c = (C ⟨i, hin⟩ ⟨c, hcn⟩ : ℝ) := by simp [ext, hin, hcn]
    have hwe : ext w i c = (w ⟨i, hin⟩ ⟨c, hcn⟩ : ℝ) := by simp [ext, hin, hcn]
    have hU' := hU ⟨c, hcn⟩
    by_cases hb : Fresh κ cc c ∧ 0 < ext C i c
    · rw [if_pos hb, if_pos ⟨hU'.1 hb.1, by rw [hCe] at hb; exact_mod_cast hb.2⟩]
      rw [contrib_M hkM hkDM hMD d (κ + 1) _ _ (insert ⟨c, hcn⟩ U) ?_]
      · rw [leafList_succ]
        simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq]
        rw [if_neg, if_neg]
        · simp only [update_self, hwe]; push_cast
          rw [show ((i : ℤ) + 1).toNat = i + 1 by omega]; ring
        · intro h; exact hMD ((addr_inj hkDM hkM).1 h).1.symm
        · intro h; exact hMD ((addr_inj hkDM hkM).1 h).1.symm
      · intro c'
        simp only [Fresh, Finset.mem_insert, not_or]
        rw [← hU c']
        constructor
        · intro h
          refine ⟨fun he => ?_, fun l h1 h2 => by
            have := h l h1 (by omega); rwa [update_of_ne (by omega)] at this⟩
          have := h (κ + 1) (by omega) le_rfl
          simp only [update_self] at this
          exact this (by rw [he])
        · rintro ⟨h1, h2⟩ l hl1 hl2
          by_cases hl : l = κ + 1
          · subst hl; simp only [update_self]
            intro he; exact h1 (Fin.ext (by exact_mod_cast he.symm))
          · rw [update_of_ne hl]; exact h2 l hl1 (by omega)
    · rw [if_neg hb, if_neg]
      · simp
      · rintro ⟨h1, h2⟩
        exact hb ⟨hU'.2 h1, by rw [hCe]; exact_mod_cast h2⟩

theorem enumCov_succ_cast (v : Vertex n) (d r : ℕ) (U : Finset (Fin n)) :
    (enumCov C w v (d + 1) r U : ℝ) = ∑ k ∈ Finset.Ico r n, ∑ c ∈ Finset.range n,
      (if h : k < n ∧ c < n then
        (if (⟨c, h.2⟩ : Fin n) ∉ U ∧ 0 < C ⟨k, h.1⟩ ⟨c, h.2⟩ then
          (w ⟨k, h.1⟩ ⟨c, h.2⟩ : ℝ) *
            ((if v = Sum.inl ⟨k, h.1⟩ ∨ v = Sum.inr ⟨c, h.2⟩ then
              (enumSum C w d (k + 1) (insert ⟨c, h.2⟩ U) : ℝ) else 0) +
              (enumCov C w v d (k + 1) (insert ⟨c, h.2⟩ U) : ℝ)) else 0)
      else 0) := by
  simp only [enumCov, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_mul, Rat.cast_zero,
    Rat.cast_add]
  rw [sum_fin_ite_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := (Finset.mem_Ico.1 hk).2
  rw [dif_pos hkn, sum_fin_eq]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcn := Finset.mem_range.1 hc
  rw [dif_pos hcn, dif_pos ⟨hkn, hcn⟩]

theorem fresh_insert {κ : ℕ} {cc : ℕ → ℤ} {U : Finset (Fin n)}
    (hU : ∀ c : Fin n, Fresh κ cc c.val ↔ c ∉ U) (c : Fin n) (c' : Fin n) :
    Fresh (κ + 1) (update cc (κ + 1) c) c'.val ↔ c' ∉ insert c U := by
  simp only [Fresh, Finset.mem_insert, not_or]
  rw [← hU c']
  constructor
  · intro h
    refine ⟨fun he => ?_, fun l h1 h2 => by
      have := h l h1 (by omega); rwa [update_of_ne (by omega)] at this⟩
    have := h (κ + 1) (by omega) le_rfl
    simp only [update_self] at this
    exact this (by rw [he])
  · rintro ⟨h1, h2⟩ l hl1 hl2
    by_cases hl : l = κ + 1
    · subst hl; simp only [update_self]
      intro he; exact h1 (Fin.ext (by exact_mod_cast he.symm))
    · rw [update_of_ne hl]; exact h2 l hl1 (by omega)

/-- Contribution at the DM cell of vertex `z`. -/
theorem contrib_DM (hkDM : kDM < 64) (ho : o < m) (z : ℕ) (hz : z < 2 * n) :
    ∀ d κ (ii cc : ℕ → ℤ) (U : Finset (Fin n)), (∀ c : Fin n, Fresh κ cc c.val ↔ c ∉ U) →
      contrib n m o kM kDM (ext (fun i c => C i c)) (ext w) d κ ii cc (addr kDM (z * m + o)) =
        ((leafList n m o kM kDM κ ii cc).count (addr kDM (z * m + o)) : ℝ) *
          (enumSum C w d (ii κ + 1).toNat U : ℝ) +
          (enumCov C w (vtx n z hz) d (ii κ + 1).toNat U : ℝ)
  | 0, κ, ii, cc, U, _ => by simp [contrib, enumSum, enumCov]
  | d + 1, κ, ii, cc, U, hU => by
    simp only [contrib]
    rw [enumSum_succ_cast, enumCov_succ_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin := (Finset.mem_Ico.1 hi).2
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcn := Finset.mem_range.1 hc
    rw [dif_pos ⟨hin, hcn⟩, dif_pos ⟨hin, hcn⟩]
    have hCe : ext (fun i c => C i c) i c = (C ⟨i, hin⟩ ⟨c, hcn⟩ : ℝ) := by simp [ext, hin, hcn]
    have hwe : ext w i c = (w ⟨i, hin⟩ ⟨c, hcn⟩ : ℝ) := by simp [ext, hin, hcn]
    have hU' := hU ⟨c, hcn⟩
    by_cases hb : Fresh κ cc c ∧ 0 < ext (fun i c => C i c) i c
    · rw [if_pos hb, if_pos ⟨hU'.1 hb.1, by rw [hCe] at hb; exact_mod_cast hb.2⟩, if_pos
        ⟨hU'.1 hb.1, by rw [hCe] at hb; exact_mod_cast hb.2⟩]
      rw [contrib_DM hkDM ho z hz d (κ + 1) _ _ (insert ⟨c, hcn⟩ U) (fresh_insert hU ⟨c, hcn⟩)]
      rw [leafList_succ]
      simp only [List.count_append, List.count_cons, List.count_nil, beq_iff_eq, update_self]
      have hm0 : 0 < m := by omega
      have e1 : (addr kDM ((i : ℤ) * m + o) = addr kDM (z * m + o)) ↔ i = z := by
        rw [addr_inj hkDM hkDM]
        constructor
        · rintro ⟨-, h⟩
          have : ((i : ℤ) - z) * m = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · omega
          · omega
        · rintro rfl; exact ⟨rfl, rfl⟩
      have e2 : (addr kDM ((n + (c : ℤ)) * m + o) = addr kDM (z * m + o)) ↔ n + c = z := by
        rw [addr_inj hkDM hkDM]
        constructor
        · rintro ⟨-, h⟩
          have : ((n : ℤ) + c - z) * m = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · omega
          · omega
        · rintro rfl; push_cast; exact ⟨rfl, rfl⟩
      have hv : (vtx n z hz = Sum.inl ⟨i, hin⟩ ∨ vtx n z hz = Sum.inr ⟨c, hcn⟩) ↔
          (i = z ∨ n + c = z) := by
        simp only [vtx]
        split_ifs with hzn
        · simp only [Sum.inl.injEq, reduceCtorEq, or_false, Fin.ext_iff]
          constructor
          · intro h; left; omega
          · rintro (h | h) <;> omega
        · simp only [reduceCtorEq, Sum.inr.injEq, false_or, Fin.ext_iff]
          constructor
          · intro h; right; omega
          · rintro (h | h) <;> omega
      rw [show ((i : ℤ) + 1).toNat = i + 1 by omega, hwe]
      by_cases h1 : i = z
      · subst h1
        have h2 : ¬ n + c = i := by omega
        rw [if_pos (e1.2 rfl), if_neg (fun h => h2 (e2.1 h)), if_pos (hv.2 (Or.inl rfl))]
        push_cast; ring
      · by_cases h2 : n + c = z
        · rw [if_neg (fun h => h1 (e1.1 h)), if_pos (e2.2 h2), if_pos (hv.2 (Or.inr h2))]
          push_cast; ring
        · rw [if_neg (fun h => h1 (e1.1 h)), if_neg (fun h => h2 (e2.1 h)),
            if_neg (fun h => (hv.1 h).elim h1 h2)]
          push_cast; ring
    · have hb' : ¬ ((⟨c, hcn⟩ : Fin n) ∉ U ∧ 0 < C ⟨i, hin⟩ ⟨c, hcn⟩) := by
        rintro ⟨h1, h2⟩
        exact hb ⟨hU'.2 h1, by rw [hCe]; exact_mod_cast h2⟩
      rw [if_neg hb, if_neg hb', if_neg hb']
      simp

end

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_len =====
section

/-!
# RAMEVAL: sizes of the values written by the evaluation program

All real values written by the program are dyadic numbers `k / 2^E` with `0 ≤ k ≤ 2^(V+E)`, where
`E = evE m e`, `V = evV n m F` (inputs `k / 2^e` with `0 ≤ k ≤ 2^F`).
-/

namespace DetPermanentApprox.RAM.EV
open DetPermanentApprox.Main (rationalLength)

/-- Dyadic exponent of the written values. -/
def evE (m e : ℕ) : ℕ := (m + 1) * (3 * e)

/-- Bound on the written values. -/
noncomputable def evVmax (n m F : ℕ) : ℝ :=
  (((n : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ F) ^ 3) ^ (m + 1) * (2 * m + 1)

/-- Binary exponent bounding `evVmax`. -/
def evV (n m F : ℕ) : ℕ := (m + 1) * (2 * n.size + 3 * F) + 2 * m + 1

/-- Input entries `k / 2^e` with `0 ≤ k ≤ 2^F`. -/
def DyEntry (e F : ℕ) (q : ℚ) : Prop := ∃ k : ℤ, q = k / 2 ^ e ∧ 0 ≤ k ∧ k ≤ 2 ^ F

theorem DyEntry.props {e F : ℕ} {q : ℚ} (h : DyEntry e F q) :
    0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 ^ F ∧ IsDy e q := by
  obtain ⟨k, rfl, h0, h1⟩ := h
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast h0
  have hk1 : (k : ℝ) ≤ 2 ^ F := by exact_mod_cast h1
  have he : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  push_cast
  refine ⟨by positivity, ?_, ⟨k, by field_simp⟩⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem evVmax_le (n m F : ℕ) : evVmax n m F ≤ 2 ^ evV n m F := by
  have hL : (n : ℝ) + 1 ≤ 2 ^ n.size := by
    have : n + 1 ≤ 2 ^ n.size := Nat.lt_size_self n
    exact_mod_cast this
  have h1 : ((n : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ F) ^ 3 ≤ 2 ^ (2 * n.size + 3 * F) := by
    have : ((n : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ n.size) ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
    calc ((n : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ F) ^ 3 ≤ ((2 : ℝ) ^ n.size) ^ 2 * ((2 : ℝ) ^ F) ^ 3 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have h2 : (((n : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ F) ^ 3) ^ (m + 1) ≤
      2 ^ ((m + 1) * (2 * n.size + 3 * F)) := by
    rw [mul_comm (m + 1), pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have h3 : (2 * (m : ℝ) + 1) ≤ 2 ^ (2 * m + 1) := by
    have : 2 * m + 1 < 2 ^ (2 * m + 1) := Nat.lt_two_pow_self
    exact_mod_cast this.le
  have e : (2 : ℝ) ^ evV n m F = 2 ^ ((m + 1) * (2 * n.size + 3 * F)) * 2 ^ (2 * m + 1) := by
    rw [← pow_add]; unfold evV; ring_nf
  rw [e]; unfold evVmax
  exact mul_le_mul h2 h3 (by positivity) (by positivity)

/-- A nonnegative dyadic value `≤ 2^V` with exponent `E` has length `≤ V + 2E + 2`. -/
theorem dy_length {E V : ℕ} {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 2 ^ V) (hd : IsDy E v) :
    ∃ k : ℤ, v = k / 2 ^ E ∧ 0 ≤ k ∧ k ≤ 2 ^ (V + E) ∧
      ∃ q : ℚ, (q : ℝ) = v ∧ rationalLength q ≤ V + 2 * E + 2 := by
  obtain ⟨k, hk⟩ := hd
  have hE : (0 : ℝ) < 2 ^ E := by positivity
  have hk0 : (0 : ℝ) ≤ k := by rw [← hk]; positivity
  have hk1 : (k : ℝ) ≤ 2 ^ (V + E) := by
    rw [← hk, pow_add]; exact mul_le_mul_of_nonneg_right h1 hE.le
  have hk0' : 0 ≤ k := by exact_mod_cast hk0
  have hk1' : k ≤ 2 ^ (V + E) := by exact_mod_cast hk1
  have hv : v = k / 2 ^ E := by rw [← hk]; field_simp
  refine ⟨k, hv, hk0', hk1', (k : ℚ) / 2 ^ E, by rw [hv]; push_cast; rfl, ?_⟩
  have hq : ((k : ℚ) / 2 ^ E) * ((2 ^ E : ℕ) : ℚ) = k := by push_cast; field_simp
  have hl := rationalLength_le_of_mul_eq _ (2 ^ E) (by positivity) k hq
  have hs1 : k.natAbs.size ≤ V + E + 1 := by
    rw [Nat.size_le]
    have hna : k.natAbs ≤ 2 ^ (V + E) := by
      have h' : (k.natAbs : ℤ) ≤ 2 ^ (V + E) := by rw [Int.natAbs_of_nonneg hk0']; exact hk1'
      exact_mod_cast h'
    exact lt_of_le_of_lt hna (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hs2 : (2 ^ E).size = E + 1 := Nat.size_pow
  rw [hs2] at hl
  have h3 : max 1 k.natAbs.size ≤ V + E + 1 := max_le (by omega) hs1
  have h4 : max 1 (E + 1) = E + 1 := max_eq_right (by omega)
  calc _ ≤ max 1 k.natAbs.size + max 1 (E + 1) := hl
    _ ≤ (V + E + 1) + (E + 1) := by rw [h4]; exact Nat.add_le_add_right h3 _
    _ = V + 2 * E + 2 := by ring

/-- Every value in the range of the evaluation program (`0 ≤ v ≤ evVmax`, dyadic with exponent
`evE`) is `k / 2^E'` with `0 ≤ k ≤ 2^F'` and has `rationalLength ≤ evV + 2·evE + 2`. -/
theorem written_length {n m e F : ℕ} {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ evVmax n m F)
    (hd : IsDy (evE m e) v) :
    ∃ k : ℤ, v = k / 2 ^ evE m e ∧ 0 ≤ k ∧ k ≤ 2 ^ (evV n m F + evE m e) ∧
      ∃ q : ℚ, (q : ℝ) = v ∧ rationalLength q ≤ evV n m F + 2 * evE m e + 2 :=
  dy_length h0 (h1.trans (evVmax_le n m F)) hd

end DetPermanentApprox.RAM.EV

end

-- ===== Sol_BGLUE_ev_eval =====
section

/-!
# RAMEVAL: the evaluation program and its specification `eval_exec`

Memory layout (array `k`, entry `i` at `addr k i = -(2+k) - 64 i`):
* `C` (`n × n`, row-major) in array `kC`; the edge weights `w` are written to array `kC + 1`;
* `x` (`2n` entries, `x(inl i)` at `i`, `x(inr j)` at `n + j`) in array `kX`;
* `M_j` (`1 ≤ j ≤ m`) at `addr kM (j-1)`;
* `DM_j(z)` for vertex number `z < 2n` at `addr kDM (z * m + (j-1))`.
In particular `W = M_1` and `DW(z) = DM_1(z)`.
`n` is the value of the pointer register `preg pb 0 6`. Pointer registers used:
`[pb, pb + 12 (m+2))`; real registers used: `[rb, rb + m + 2)`.
-/

namespace DetPermanentApprox.RAM.EV
open SmaleNinth Stmt Function DetPermanentApprox.RAM DetPermanentApprox.Alg DetPermanentApprox.Main
open scoped BigOperators

/-- The evaluation program. -/
def evalProg (pb rb kC kX kM kDM m : ℕ) : Stmt :=
  seq (wloop pb rb kC kX) (stages pb rb kC kM kDM m m)

/-- Explicit cost bound. -/
def evCost (n m : ℕ) : ℕ := 600 * (m + 1) ^ 2 * (n + 1) ^ (2 * m + 2)

/-- `x` as a function of the vertex number. -/
noncomputable def xext {n : ℕ} (x : Vertex n → ℚ) (z : ℕ) : ℝ :=
  if h : z < 2 * n then (x (vtx n z h) : ℝ) else 0

theorem vtx_inl {n i : ℕ} (hi : i < n) (h : i < 2 * n) : vtx n i h = Sum.inl ⟨i, hi⟩ := by
  simp [vtx, hi]

theorem vtx_inr {n c : ℕ} (hc : c < n) (h : n + c < 2 * n) : vtx n (n + c) h = Sum.inr ⟨c, hc⟩ := by
  simp only [vtx, show ¬ n + c < n by omega, dite_false]
  congr 2; omega

theorem ext_edgeW {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) {i c : ℕ}
    (hi : i < n) (hc : c < n) :
    ext (edgeW C x) i c = ext (fun i c => C i c) i c * xext x i * xext x (n + c) := by
  simp only [ext, xext, dif_pos (And.intro hi hc), dif_pos (by omega : i < 2 * n),
    dif_pos (by omega : n + c < 2 * n), vtx_inl hi, vtx_inr hc, edgeW]
  push_cast; ring

theorem enumSum_one {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ) :
    enumSum C w 1 0 ∅ = totalW C w := by
  simp [enumSum, totalW]

theorem enumCov_one {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → Fin n → ℚ) (z : Vertex n) :
    enumCov C w z 1 0 ∅ = degW C w z := by
  simp only [enumCov, enumSum, degW, zero_le, if_true, Finset.notMem_empty, not_false_eq_true,
    true_and, add_zero, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp_all

section
variable {okR : ℝ → Prop} {okP : ℤ → Prop}

theorem eval_exec {n m e F pb rb kC kX kM kDM : ℕ}
    (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ)
    (hokR : ∀ v : ℝ, 0 ≤ v → v ≤ evVmax n m F → IsDy (evE m e) v → okR v)
    (hokP : ∀ z : ℤ, |z| ≤ PB n m → okP z)
    (hCd : ∀ i c, DyEntry e F (C i c)) (hxd : ∀ v, DyEntry e F (x v))
    (hkC : kC + 1 < 64) (hkX : kX < 64) (hkM : kM < 64) (hkDM : kDM < 64)
    (hX1 : kX ≠ kC) (hX2 : kX ≠ kC + 1) (hM1 : kM ≠ kC) (hM2 : kM ≠ kC + 1)
    (hD1 : kDM ≠ kC) (hD2 : kDM ≠ kC + 1) (hMD : kM ≠ kDM)
    {σ : St} (hσ : RegBound okR okP σ) (hN : σ.ptrs (preg pb 0 6) = n)
    (hC : ∀ i c : Fin n, σ.mem (addr kC (i.val * n + c.val)) = C i c)
    (hx : ∀ z (hz : z < 2 * n), σ.mem (addr kX z) = x (vtx n z hz)) :
    ∃ y t, Exec (RegBound okR okP) (evalProg pb rb kC kX kM kDM m) σ y t ∧ t ≤ evCost n m ∧
      RegBound okR okP y ∧
      (∀ i c : Fin n, y.mem (addr (kC + 1) (i.val * n + c.val)) = edgeW C x i c) ∧
      (∀ o < m, y.mem (addr kM o) = enumSum C (edgeW C x) (o + 1) 0 ∅) ∧
      (∀ o < m, ∀ z (hz : z < 2 * n),
        y.mem (addr kDM (z * m + o)) = enumCov C (edgeW C x) (vtx n z hz) (o + 1) 0 ∅) ∧
      (0 < m → y.mem (addr kM 0) = totalW C (edgeW C x) ∧
        ∀ z (hz : z < 2 * n), y.mem (addr kDM (z * m)) = degW C (edgeW C x) (vtx n z hz)) ∧
      (∀ a, (¬ ∃ i c, i < n ∧ c < n ∧ a = addr (kC + 1) (i * n + c)) →
        (∀ o < m, a ∉ Rset n m o kM kDM) → y.mem a = σ.mem a) ∧
      (∀ p, (p < pb ∨ pb + 12 * (m + 2) ≤ p ∨ p = preg pb 0 6) → y.ptrs p = σ.ptrs p) ∧
      (∀ r, (r < rb ∨ rb + m + 2 ≤ r) → y.regs r = σ.regs r) := by
  -- values
  set B : ℝ := 2 ^ F
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hB0 : 0 ≤ B := by linarith
  set Vm := evVmax n m F
  have hbase : 1 ≤ ((n : ℝ) + 1) ^ 2 * B ^ 3 := by
    have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have : (1 : ℝ) ≤ B ^ 3 := one_le_pow₀ hB1
    nlinarith
  have hm1 : (1 : ℝ) ≤ 2 * m + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hB3V : B ^ 3 ≤ Vm := by
    have h1 : B ^ 3 ≤ ((n : ℝ) + 1) ^ 2 * B ^ 3 := by
      have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      nlinarith [pow_nonneg hB0 3]
    have h2 : ((n : ℝ) + 1) ^ 2 * B ^ 3 ≤ (((n : ℝ) + 1) ^ 2 * B ^ 3) ^ (m + 1) :=
      le_self_pow₀ hbase (by omega)
    have h3 : (((n : ℝ) + 1) ^ 2 * B ^ 3) ^ (m + 1) ≤ Vm := by
      simp only [Vm, evVmax]
      exact le_mul_of_one_le_right (by positivity) hm1
    linarith
  have hB2V : B ^ 2 ≤ Vm := le_trans (pow_le_pow_right₀ hB1 (by norm_num)) hB3V
  have hE3 : 3 * e ≤ evE m e := by simp only [evE]; nlinarith
  set Cf : ℕ → ℕ → ℝ := ext (fun i c => C i c)
  set xf : ℕ → ℝ := xext x
  set wf : ℕ → ℕ → ℝ := ext (edgeW C x)
  have hCv : ∀ i c, i < n → c < n → 0 ≤ Cf i c ∧ Cf i c ≤ B ∧ IsDy e (Cf i c) := by
    intro i c hi hc
    simp only [Cf, ext, dif_pos (And.intro hi hc)]
    exact (hCd _ _).props
  have hxv : ∀ z, z < 2 * n → 0 ≤ xf z ∧ xf z ≤ B ∧ IsDy e (xf z) := by
    intro z hz
    simp only [xf, xext, dif_pos hz]
    exact (hxd _).props
  have hwf : ∀ i c, i < n → c < n → wf i c = Cf i c * xf i * xf (n + c) := by
    intro i c hi hc; exact ext_edgeW C x hi hc
  have hwv : ∀ i c, i < n → c < n → 0 ≤ wf i c ∧ wf i c ≤ B ^ 3 ∧ IsDy (3 * e) (wf i c) := by
    intro i c hi hc
    rw [hwf i c hi hc]
    obtain ⟨a0, a1, a2⟩ := hCv i c hi hc
    obtain ⟨b0, b1, b2⟩ := hxv i (by omega)
    obtain ⟨c0, c1, c2⟩ := hxv (n + c) (by omega)
    refine ⟨by positivity, ?_, ?_⟩
    · have : Cf i c * xf i ≤ B * B := mul_le_mul a1 b1 b0 hB0
      calc Cf i c * xf i * xf (n + c) ≤ (B * B) * B :=
            mul_le_mul this c1 c0 (by positivity)
        _ = B ^ 3 := by ring
    · have := (a2.mul b2).mul c2
      exact this.mono (by omega)
  -- the edge-weight loop
  have wenv : WEnv okR okP kC kX m n Cf xf := by
    refine ⟨hokP, fun i c hi hc => ?_, fun i c hi hc => ?_, hkC, hkX, hX1, hX2⟩
    · obtain ⟨a0, a1, a2⟩ := hCv i c hi hc
      obtain ⟨b0, b1, b2⟩ := hxv i (by omega)
      apply hokR _ (by positivity)
      · calc Cf i c * xf i ≤ B * B := mul_le_mul a1 b1 b0 hB0
          _ = B ^ 2 := by ring
          _ ≤ Vm := hB2V
      · exact (a2.mul b2).mono (by omega)
    · rw [← hwf i c hi hc]
      obtain ⟨h0, h1, h2⟩ := hwv i c hi hc
      exact hokR _ h0 (h1.trans hB3V) (h2.mono hE3)
  have hσC : ∀ i c, i < n → c < n → σ.mem (addr kC (i * n + c)) = Cf i c := by
    intro i c hi hc
    have := hC ⟨i, hi⟩ ⟨c, hc⟩
    simp only [Cf, ext, dif_pos (And.intro hi hc)]
    exact this
  have hσx : ∀ v, v < 2 * n → σ.mem (addr kX v) = xf v := by
    intro v hv; simp only [xf, xext, dif_pos hv]; exact hx v hv
  obtain ⟨yw, tw, ew, htw, hbw, hpw, hrw, hWw, hOw⟩ :=
    wloop_spec (pb := pb) (rb := rb) wenv hσ hN hσC hσx
  -- the stages
  have henv : ∀ o < m, Env okR okP n m o kC kM kDM wf (evE m e) (3 * e) (B ^ 3) Vm := by
    intro o ho
    refine ⟨hokR, hokP, fun i c hi hc => hwv i c hi hc, one_le_pow₀ hB1, ?_, ?_, ho, hkC, hkM,
      hkDM, hM1, hM2, hD1, hD2⟩
    · calc (B ^ 3) ^ m ≤ (((n : ℝ) + 1) ^ 2 * B ^ 3) ^ m := by
            apply pow_le_pow_left₀ (by positivity)
            have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
              one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
            nlinarith [pow_nonneg hB0 3]
        _ ≤ (((n : ℝ) + 1) ^ 2 * B ^ 3) ^ (m + 1) := pow_le_pow_right₀ hbase (by omega)
        _ ≤ Vm := by simp only [Vm, evVmax]; exact le_mul_of_one_le_right (by positivity) hm1
    · simp only [evE]; nlinarith
  have hV2 : (((n : ℝ) + 1) ^ 2 * B ^ 3) ^ m * (2 * m + 1) ≤ Vm := by
    simp only [Vm, evVmax]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase (by omega)) (by positivity)
  have hnotW : ∀ k idx, k ≠ kC + 1 → k < 64 → yw.mem (addr k idx) = σ.mem (addr k idx) := by
    intro k idx hk hk64
    apply hOw
    rintro ⟨i, c, -, -, h⟩
    exact hk ((addr_inj hk64 hkC).1 h).1
  obtain ⟨y, ts, es, hts, hby, hyR, hyO, hyp, hyr⟩ := stages_spec (pb := pb) (rb := rb)
    (Cf := Cf) henv hMD hV2 hbw
    (by rw [hpw _ (Or.inl (by simp only [preg]; omega))]; exact hN)
    (fun i c hi hc => by rw [hnotW _ _ (by omega) (by omega)]; exact hσC i c hi hc)
    (fun i c hi hc => by rw [hWw i c hi hc, hwf i c hi hc]) m le_rfl
  -- values of the outputs
  have hU : ∀ c : Fin n, Fresh 0 (cc0 n) c.val ↔ c ∉ (∅ : Finset (Fin n)) := by
    intro c; simp only [Fresh, Finset.notMem_empty, not_false_eq_true, iff_true]
    intro l h1 h2; omega
  have hii : (ii0 0 + 1).toNat = 0 := by simp [ii0]
  have hMv : ∀ o < m, y.mem (addr kM o) = enumSum C (edgeW C x) (o + 1) 0 ∅ := by
    intro o ho
    rw [hyR o ho _ (Or.inl rfl)]
    have := contrib_M (m := m) (o := o) C (edgeW C x) hkM hkDM hMD (o + 1) 0 ii0 (cc0 n) ∅ hU
    rw [this, hii]
    simp [leafList]
  have hDv : ∀ o < m, ∀ z (hz : z < 2 * n),
      y.mem (addr kDM (z * m + o)) = enumCov C (edgeW C x) (vtx n z hz) (o + 1) 0 ∅ := by
    intro o ho z hz
    rw [hyR o ho _ (Or.inr ⟨z, by omega, by omega, rfl⟩)]
    have := contrib_DM (kM := kM) C (edgeW C x) hkDM ho z hz (o + 1) 0 ii0 (cc0 n) ∅ hU
    rw [this, hii]
    have hc : (leafList n m o kM kDM 0 ii0 (cc0 n)).count (addr kDM (z * m + o)) = 0 := by
      simp only [leafList, List.range_zero, List.flatMap_nil]
      rw [List.count_eq_zero]
      simp only [List.mem_singleton]
      intro h
      exact hMD ((addr_inj hkDM hkM).1 h).1.symm
    rw [hc]; simp
  refine ⟨y, tw + ts, .seq ew es, ?_, hby, ?_, hMv, hDv, ?_, ?_, ?_, ?_⟩
  · have h1 := sum_costS_le n m
    have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h4 : 140 * (n + 1) ^ 2 ≤ 150 * (m + 1) ^ 2 * (n + 1) ^ (2 * m + 2) := by
      have : 140 * (n + 1) ^ 2 ≤ 150 * (n + 1) ^ (2 * m + 2) := by omega
      calc 140 * (n + 1) ^ 2 ≤ 150 * (n + 1) ^ (2 * m + 2) := this
        _ ≤ 150 * (m + 1) ^ 2 * (n + 1) ^ (2 * m + 2) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    have h5 : 450 * m * (m + 1) * (n + 1) ^ (2 * m + 2) ≤
        450 * (m + 1) ^ 2 * (n + 1) ^ (2 * m + 2) := by
      apply Nat.mul_le_mul_right; rw [sq, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have e : evCost n m = 150 * (m + 1) ^ 2 * (n + 1) ^ (2 * m + 2) +
      450 * (m + 1) ^ 2 * (n + 1) ^ (2 * m + 2) := by simp only [evCost]; ring
    rw [e]; omega
  · intro i c
    rw [hyO _ (fun o ho => not_mem_Rset_of hkM hkDM (Ne.symm hM2) (Ne.symm hD2) hkC _),
      hWw i c i.2 c.2, ← hwf i c i.2 c.2]
    simp only [wf, ext, dif_pos (And.intro i.2 c.2)]
  · intro hm
    refine ⟨?_, fun z hz => ?_⟩
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hMv 0 hm, enumSum_one]
    · have := hDv 0 hm z hz
      rw [show (z : ℤ) * m + ((0 : ℕ) : ℤ) = z * m by push_cast; ring] at this
      rw [this, enumCov_one]
  · intro a ha1 ha2
    rw [hyO a ha2, hOw a ha1]
  · intro p hp
    rw [hyp p (by rcases hp with h | h | h <;> [left; (right; left); (right; right)] <;> omega),
      hpw p (by rcases hp with h | h | h <;> simp only [preg] at * <;> omega)]
  · intro r hr
    rw [hyr r hr, hrw r (by omega) (by omega)]

end

end DetPermanentApprox.RAM.EV

end


