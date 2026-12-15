-- Prove2me | solution 2 for CatalyticNC2.uniform_nc2_in_almost_catalytic_logspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T21:18:47.193569+00:00
-- url     : https://prove2.me/submissions/365fd114-4533-4aee-a3cb-c0473be839a9

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Theorems.hex_18.hex_93.Thm_CatalyticNC2_l1_uniform_program
import Theorems.hex_fd.hex_f7.Thm_CatalyticNC2_wide_compile
import Definitions.hex_5d.hex_80.Def_CatalyticLib_Macros
import Theorems.hex_5b.hex_c6.Thm_CatalyticLib_logProg_spec
import Theorems.hex_3d.hex_2e.Thm_CatalyticLib_mulProg_spec
import Theorems.hex_66.hex_70.Thm_CatalyticLib_logBudget_facts

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl CatalyticLib

namespace UniformAlmost

theorem lin_le (N c : ℕ) (hN : 2 ≤ N) (hc : c ≤ 32) : c * N ≤ N ^ 6 := by
  have h5 : 2 ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hN 5
  calc c * N ≤ N ^ 5 * N := Nat.mul_le_mul_right _ (by omega)
    _ = N ^ 6 := by ring

theorem sum_le (N X t tw : ℕ) (hN : 2 ≤ N) (hX : 1 ≤ X) (ht : t ≤ X) (htw : tw ≤ N ^ 6) :
    t + tw + N ≤ X * N ^ 8 := by
  have hY : 1 ≤ N ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hNY : N ≤ N ^ 6 := Nat.le_self_pow (by norm_num) N
  have a1 : X ≤ X * N ^ 6 := Nat.le_mul_of_pos_right _ hY
  have a2 : N ^ 6 ≤ X * N ^ 6 := Nat.le_mul_of_pos_left _ hX
  have h4 : 2 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  have a3 : 3 * (X * N ^ 6) ≤ X * N ^ 8 := by
    calc 3 * (X * N ^ 6) ≤ N ^ 2 * (X * N ^ 6) := Nat.mul_le_mul_right _ (by omega)
      _ = X * N ^ 8 := by ring
  omega

theorem tape_le (N lb a L : ℕ) (hN : 2 ≤ N) (hlb : lb ≤ N) (hL : L ≤ a * lb + 1) :
    L + 1 ≤ N ^ (a + 1) := by
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ^ a ≤ N ^ a := Nat.pow_le_pow_left hN a
  have h3 : a * lb ≤ a * N := Nat.mul_le_mul_left _ hlb
  have h4 : (a + 1) * N = a * N + N := by ring
  calc L + 1 ≤ (a + 1) * N := by omega
    _ ≤ N ^ a * N := Nat.mul_le_mul_right _ (by omega)
    _ = N ^ (a + 1) := (pow_succ _ _).symm

theorem depth_bound (a lb l lam D : ℕ) (hlb : 1 ≤ lb) (hl1 : 1 ≤ l) (hlam : lam ≤ l + 1)
    (hD : D ≤ a * lb ^ 2) :
    (D + (lb - 1)) / lb * lam ≤ (2 * a + 2) * (lb * l) ∧
      (D + (lb - 1)) / lb ≤ a * lb + 1 := by
  have hL : (D + (lb - 1)) / lb ≤ a * lb + 1 := by
    have h : (D + (lb - 1)) / lb < a * lb + 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have e : (a * lb + 2) * lb = a * lb ^ 2 + 2 * lb := by ring
      omega
    omega
  refine ⟨?_, hL⟩
  have h1 := Nat.mul_le_mul hL hlam
  have e1 : (a * lb + 1) * (l + 1) = a * lb * l + a * lb + l + 1 := by ring
  have e2 : (2 * a + 2) * (lb * l) = 2 * (a * lb * l) + 2 * (lb * l) := by ring
  have h2 : a * lb ≤ a * lb * l := Nat.le_mul_of_pos_right _ hl1
  have h3 : l ≤ lb * l := Nat.le_mul_of_pos_left _ hlb
  have h4 : 0 < lb * l := Nat.mul_pos hlb hl1
  omega

theorem time_le (N lb l A q K X t tw t' : ℕ) (hN : 2 ≤ N) (h2 : 2 ^ lb ≤ 2 * N)
    (hlbN : lb ≤ N) (hl1 : 1 ≤ l) (hl : l ≤ lb)
    (hX : X ≤ K * (lb * l)) (ht : t ≤ N ^ q * 2 ^ (q * X)) (htw : tw ≤ N ^ 6)
    (ht' : t' ≤ A * (lb * l + 1) ^ 2 * (t + tw + N)) :
    t' ≤ N ^ ((A + q + 2 * q * K + 14) * l) := by
  have hA : A ≤ N ^ A := by
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ A ≤ N ^ A := Nat.pow_le_pow_left hN A
    omega
  have h2N : 2 * N ≤ N ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hN
  have hpow : 2 ^ (q * X) ≤ N ^ (2 * q * K * l) := by
    calc 2 ^ (q * X) ≤ 2 ^ (q * (K * (lb * l))) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hX)
      _ = (2 ^ lb) ^ (q * K * l) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (N ^ 2) ^ (q * K * l) := Nat.pow_le_pow_left (h2.trans h2N) _
      _ = N ^ (2 * q * K * l) := by rw [← pow_mul]; congr 1; ring
  have ht2 : t ≤ N ^ (q + 2 * q * K * l) := by
    rw [pow_add]; exact ht.trans (Nat.mul_le_mul_left _ hpow)
  have hρ : lb * l + 1 ≤ N ^ 3 := by
    have h1 : lb * l ≤ N * N := Nat.mul_le_mul hlbN (hl.trans hlbN)
    have h2 : 2 * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right _ hN
    have h3 : N ^ 3 = N * (N * N) := by ring
    have h4 : 2 * 2 ≤ N * N := Nat.mul_le_mul hN hN
    omega
  have hsum : t + tw + N ≤ N ^ (q + 2 * q * K * l) * N ^ 8 :=
    sum_le N _ t tw hN (Nat.pow_pos (by omega)) ht2 htw
  have hexp : A + q + 2 * q * K * l + 14 ≤ (A + q + 2 * q * K + 14) * l := by
    have h4 : A + q + 14 ≤ (A + q + 14) * l := Nat.le_mul_of_pos_right _ hl1
    have h5 : (A + q + 2 * q * K + 14) * l = (A + q + 14) * l + 2 * q * K * l := by ring
    omega
  calc t' ≤ A * (lb * l + 1) ^ 2 * (t + tw + N) := ht'
    _ ≤ N ^ A * (N ^ 3) ^ 2 * (N ^ (q + 2 * q * K * l) * N ^ 8) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hρ 2)) hsum
    _ = N ^ (A + q + 2 * q * K * l + 14) := by ring
    _ ≤ N ^ ((A + q + 2 * q * K + 14) * l) := Nat.pow_le_pow_right (by omega) hexp

def progW : Prog 8 :=
  .seq (logProg 0 1 6) (.seq (.op (.inc 1)) (.seq (logProg 1 2 6) (mulProg 1 2 3 7)))

theorem widthSpec (x τ : List Bool) :
    ∃ (sw : St 8) (tw : ℕ), Exec x (2 * logBudget x.length) progW (initSt x τ) sw tw ∧
      sw.cat = τ ∧ sw.out = [] ∧
      sw.reg 3 = logBudget x.length * Nat.log 2 (logBudget x.length) ∧
      tw ≤ (x.length + 2) ^ 6 := by
  obtain ⟨hp1, -, hp3, hp4, -, hp6, -⟩ := logBudget_facts x.length
  generalize hnd : x.length = n at hp1 hp3 hp4 hp6 ⊢
  have hp2 : (n + 2) * (n + 2) < 2 ^ (2 * logBudget n) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' hp1 hp1
  generalize hwd : 2 * logBudget n = w at hp2 ⊢
  have hN2 : n + 2 < 2 ^ w := lt_of_le_of_lt (Nat.le_mul_self _) hp2
  have hlbw : logBudget n < 2 ^ w := lt_of_le_of_lt hp3 hN2
  have hmulw : logBudget n * Nat.log 2 (logBudget n) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul hp3 (hp6.trans hp3)) hp2
  have a0 : (initSt x τ : St 8).reg 0 = n + 2 := by simp [initSt, hnd]
  obtain ⟨s2, t2, he2, b2, f2, -, c2, o2, ht2⟩ :=
    logProg_spec (R := 8) (x := x) (w := w) 0 1 6 (by decide) (initSt x τ) (by rw [a0]; exact hN2)
  rw [a0] at b2 ht2
  generalize hs3 : Op.sem x w (.inc 1) s2 = s3
  have hlb : (Nat.log 2 (n + 2) + 1) % 2 ^ w = logBudget n := Nat.mod_eq_of_lt hlbw
  have d1 : s3.reg 1 = logBudget n := by
    rw [← hs3]; simp [Op.sem, setReg, b2, hlb]
  have dc : s3.cat = τ := by
    rw [← hs3]; simp [Op.sem, setReg, c2, initSt]
  have dout : s3.out = [] := by
    rw [← hs3]; simp [Op.sem, setReg, o2, initSt]
  obtain ⟨s4, t4, he4, b4, f4, -, c4, o4, ht4⟩ :=
    logProg_spec (R := 8) (x := x) (w := w) 1 2 6 (by decide) s3 (by rw [d1]; exact hlbw)
  rw [d1] at b4 ht4
  have e1 : s4.reg 1 = logBudget n := by
    rw [f4 1 (by decide) (by decide), d1]
  obtain ⟨s5, t5, he5, b5, -, -, c5, o5, ht5⟩ :=
    mulProg_spec (R := 8) (x := x) (w := w) 1 2 3 7 (by decide) (by decide) (by decide) s4
      (by rw [e1, b4]; exact hmulw)
  rw [e1, b4] at b5
  rw [e1] at ht5
  subst hs3
  refine ⟨s5, _, .seq he2 (.seq (.op _ _) (.seq he4 he5)), by rw [c5, c4, dc],
    by rw [o5, o4, dout], b5, ?_⟩
  have hl3 : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 _
  have h32 := lin_le (n + 2) 32 (by omega) le_rfl
  omega

end UniformAlmost

open UniformAlmost in
theorem solution (A : List Bool → Prop) (a : ℕ)
    (hA : UniformDepth A fun n => a * (CatalyticMatching.General.logBudget n) ^ 2) :
    ∃ (M : CatalyticMatching.General.Machine) (c : ℕ),
      ∀ (w τ : List Bool), τ.length = (w.length + 2) ^ c →
        ∃ v : Bool, (v = true ↔ A w) ∧
          Evaluates M w τ [v]
            (c * CatalyticMatching.General.logBudget w.length *
              Nat.log 2 (CatalyticMatching.General.logBudget w.length))
            ((w.length + 2) ^
              (c * Nat.log 2 (CatalyticMatching.General.logBudget w.length))) := by
  obtain ⟨U, k, inst, hU, hinst⟩ := hA
  obtain ⟨R, c, e, q, P, hR, hc, hP⟩ := l1_uniform_program U k
  obtain ⟨M, A', B, hM⟩ := wide_compile 8 2 R (c * (1 + (2 * a + 2))) (by norm_num)
    (by norm_num) hR (Nat.mul_pos hc (by omega)) progW 3 P
  refine ⟨M, e + a + 1 + A' + q + 2 * q * (2 * a + 2) + 14 + B, ?_⟩
  intro w τ hτ
  obtain ⟨hval, hdep, hiff⟩ := hinst w
  have hdep' : (inst w).depthBound ≤ a * logBudget w.length ^ 2 := hdep
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := logBudget_facts w.length
  obtain ⟨hLX, hL⟩ := depth_bound a _ _ _ _ (by omega) h5 h7 hdep'
  obtain ⟨sw, tw, hEw, hcatw, houtw, hω, htw⟩ := widthSpec w τ
  have hN : 2 ≤ w.length + 2 := by omega
  have hW : c * (logBudget w.length +
      ((inst w).depthBound + (logBudget w.length - 1)) / logBudget w.length *
        Nat.log 2 (logBudget w.length + 2)) ≤ c * (1 + (2 * a + 2)) * sw.reg 3 := by
    rw [hω]
    calc c * (logBudget w.length +
          ((inst w).depthBound + (logBudget w.length - 1)) / logBudget w.length *
            Nat.log 2 (logBudget w.length + 2))
        ≤ c * (logBudget w.length * Nat.log 2 (logBudget w.length) +
            (2 * a + 2) * (logBudget w.length * Nat.log 2 (logBudget w.length))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_right _ h5) hLX)
      _ = c * (1 + (2 * a + 2)) *
            (logBudget w.length * Nat.log 2 (logBudget w.length)) := by ring
  have hτ' : (((inst w).depthBound + (logBudget w.length - 1)) / logBudget w.length + 1) *
      (w.length + 2) ^ e ≤ τ.length := by
    rw [hτ]
    calc (((inst w).depthBound + (logBudget w.length - 1)) / logBudget w.length + 1) *
          (w.length + 2) ^ e
        ≤ (w.length + 2) ^ (a + 1) * (w.length + 2) ^ e :=
          Nat.mul_le_mul_right _ (tape_le _ _ a _ hN h3 hL)
      _ = (w.length + 2) ^ (a + 1 + e) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨s', t, hE, hcat, hout, ht⟩ := hP w (inst w) (hU w) hval _ hW τ hτ'
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ :=
    hM w τ sw tw s' t hEw hcatw houtw
      (by rw [hω]; exact Nat.le_mul_of_pos_right _ h5) hE
  rw [hω] at ht' hwb
  refine ⟨(inst w).value, hiff, ?_⟩
  refine ⟨t', ?_, cfg, hrun, hst, by rw [hcc, hcat], by rw [hco, hout], ?_⟩
  · have h := time_le (w.length + 2) (logBudget w.length) (Nat.log 2 (logBudget w.length))
      A' q (2 * a + 2) _ t tw t' hN h2 h3 h5 h6 hLX ht htw (ht'.trans (le_of_eq (by ring)))
    exact h.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
  · intro s hs cf hcf
    refine lt_of_lt_of_le (hwb s hs cf hcf) ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
