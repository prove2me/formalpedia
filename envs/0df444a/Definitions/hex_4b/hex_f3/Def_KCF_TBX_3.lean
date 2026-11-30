-- Prove2me | Definitions.hex_4b.hex_f3.Def_KCF_TBX_3
-- name    : KCF_TBX_3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:13:39.079245+00:00
-- url     : https://prove2.me/theorems/4bf3bb86-4223-4043-a645-9eb584192a2f
-- title:
--   Two-block coloring III: one side and the mask enumeration
-- statement:
--   The complete per-side routine: for a side $\mathrm{fl}\in\{Q,R\}$ it lays out its tables in fresh memory and fills a table $GT$ with $GT[Y]=c(Y)$ for every mask $Y<2^{|D_{\mathrm{fl}}|}$ of the local instance, using $O^*(2^{|D_{\mathrm{fl}}|})$ steps. Then the enumeration over all masks $x<2^{|D_Q|}$: for each $x$ it computes, vertex by vertex, whether every vertex outside $D_R$ is selected by $x$ and the complementary mask $y$ of $D_R\setminus X$, and accepts iff $GT_Q[x]\ge1$ and $GT_R[y]\ge1$; the final answer register equals $1$ iff the instance is a yes-instance.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2 that implements the algorithm of Theorem 3.7; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.3, Theorem 3.7 (Two-block restricted coloring), p. 11

import Mathlib
import Definitions.hex_86.hex_42.Def_KCF_TBX_2

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE CongruencyTU KColoringFaster.RAM

variable (I : TwoBlockInstance)

def SSET : St := St.seqs [.asg 25 (.v 23), .asg 26 (.add (.v 23) (.v 20)), .asg 27 (.add (.v 26) (.v 20)),
  .asg 41 (.add (.v 27) (.v 20)), .asg 43 (.add (.v 41) (.v 20)), .asg 44 (.add (.v 43) (.v 21)), .asg 42 (.v 21)]

def SIDE : St := .seq SSET (.seq MARK (.seq SCAN (.seq (.asg 45 (.add (.v 44) (.v 34)))
  (.seq NBP (.seq DMP (.seq IECORE (.asg 23 (.add (.v 45) (.v 34)))))))))

noncomputable def sideE (fl F : ℕ) : IED where
  d := (SD I fl).card
  m := np I
  A := locA I fl
  D := locD I fl
  NB := F + 3 * I.n
  DM := F + 4 * I.n
  IT := F + 4 * I.n + np I
  GT := F + 4 * I.n + np I + 2 ^ (SD I fl).card
  TOP := F + 4 * I.n + np I + 2 * 2 ^ (SD I fl).card

theorem sideE_nb (fl F u : ℕ) : (sideE I fl F).nbM u = nbRow I (SD I fl) u (SD I fl).card := rfl

theorem sideE_dm (fl F k : ℕ) : (sideE I fl F).dmM k = dmRow I fl k := by
  unfold IED.dmM dmRow sideE
  apply mkb_congr; intro i hi
  simp only [locD, mem_filter, mem_range]
  simp [hi]

def roomS (n m F : ℕ) : ℕ := F + 5 * n + m + 4 * 2 ^ n + (2 ^ n) ^ (m + 1) + 16

def SideX (F Fn : ℕ) (a : ℕ) : Prop := (22 ≤ a ∧ a ≤ 70) ∨ (F ≤ a ∧ a < Fn)

structure SPre (W : ℕ) (σ0 : ℕ → ℤ) (fl F : ℕ) : Prop where
  hE : Env I σ0
  h23 : σ0 23 = F
  h24 : σ0 24 = fl
  hF : iB I + xL I + 200 ≤ F
  hz : ∀ a, F ≤ a → σ0 a = 0
  hR : 4 * roomS I.n (np I) F < 2 ^ W

noncomputable def SIDEc (n m d : ℕ) : ℕ := SSET.cost + (MARKc n m + (SCANc n + ((Ex.add (.v 44) (.v 34)).size + 1 +
  (NBPc n + (DMPc n m + (COREc d m + ((Ex.add (.v 45) (.v 34)).size + 1)))))))

theorem side_ok {W : ℕ} {σ0 : ℕ → ℤ} {fl F : ℕ} (h : SPre I W σ0 fl F) : IEOk W (sideE I fl F) := by
  have hR := h.hR; have hF := h.hF
  have hc := card_le_n I (SD_sub I fl)
  have hpd : 2 ^ (SD I fl).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) hc
  have hpm : (2 ^ (SD I fl).card) ^ (np I + 1) ≤ (2 ^ I.n) ^ (np I + 1) := Nat.pow_le_pow_left hpd _
  unfold roomS at hR
  refine ⟨locA_symm I fl, locA_irrefl I fl, fun j => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [sideE, locD, mem_filter] at hx; exact hx.1
  all_goals simp only [sideE]
  all_goals generalize 2 ^ (SD I fl).card = P at *
  all_goals generalize (P) ^ (np I + 1) = Q at *
  all_goals omega

set_option maxHeartbeats 1600000 in
theorem side_ht {W : ℕ} (σ0 : ℕ → ℤ) (fl F : ℕ) (h : SPre I W σ0 fl F) :
    SHT W SIDE (· = σ0)
      (fun σ => (∀ a, ¬ SideX F ((sideE I fl F).GT + 2 ^ (SD I fl).card) a → σ a = σ0 a) ∧
        σ 23 = (((sideE I fl F).GT + 2 ^ (SD I fl).card : ℕ) : ℤ) ∧ σ 45 = (sideE I fl F).GT ∧
        σ 26 = F + I.n ∧ σ 34 = ((2 ^ (SD I fl).card : ℕ) : ℤ) ∧
        (∀ u < I.n, σ (F + I.n + u) = if u ∈ SD I fl then ((2 ^ posIn (SD I fl) u : ℕ) : ℤ) else 0) ∧
        ∀ Y < 2 ^ (SD I fl).card,
          σ ((sideE I fl F).GT + Y) = cnt (locA I fl) (locD I fl) (np I) (SD I fl).card (bits Y))
      (SIDEc I.n (np I) (SD I fl).card) := by
  have hE := h.hE
  have hiB := iB_ge I; have hxl := xL_ge I; have hnp := np_le I
  have hF := h.hF; have hR := h.hR
  have hc := card_le_n I (SD_sub I fl)
  have hpd : 2 ^ (SD I fl).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) hc
  have hpm : (2 ^ (SD I fl).card) ^ (np I + 1) ≤ (2 ^ I.n) ^ (np I + 1) := Nat.pow_le_pow_left hpd _
  have h2n : 2 ^ (I.n + 1) = 2 * 2 ^ I.n := by ring
  have hok := side_ok I h
  have hP0 : 1 ≤ 2 ^ (SD I fl).card := Nat.one_le_two_pow
  have hQ0 : 1 ≤ 2 ^ I.n := Nat.one_le_two_pow
  unfold roomS at hR
  have hRW : F + 5 * I.n + np I + 4 * 2 ^ I.n + 16 < 2 ^ W := by
    generalize (2 ^ I.n) ^ (np I + 1) = Q at hR; omega

  let R1 : (ℕ → ℤ) → Prop := fun σ =>
    (∀ a, ¬ (25 ≤ a ∧ a ≤ 27 ∨ 41 ≤ a ∧ a ≤ 44) → σ a = σ0 a) ∧ σ 25 = F ∧ σ 26 = F + I.n ∧
      σ 27 = F + 2 * I.n ∧ σ 41 = F + 3 * I.n ∧ σ 42 = np I ∧ σ 43 = F + 4 * I.n ∧
      σ 44 = F + 4 * I.n + np I
  have s1 : SHT W SSET (· = σ0) R1 SSET.cost := by
    apply SHT.of_wp (by simp [SSET, St.seqs, St.dok, Ex.depth]) _ le_rfl
    rintro σ rfl
    have h23 := h.h23; have h20 := hE.h20; have h21 := hE.h21
    simp only [SSET, St.seqs, wp, Ex.ok, Ex.eval, Function.update_apply]
    simp only [R1]
    norm_num [h23, h20, h21]
    generalize 2 ^ W = WW at hRW ⊢
    repeat' apply And.intro
    all_goals try omega
    all_goals try ring
    all_goals intro a h1 h2
    all_goals simp only [Function.update_apply]
    all_goals split_ifs
    all_goals first | rfl | omega
  unfold SIDE
  refine SHT.seq s1 ?_

  apply SHT_of_forall
  rintro σ1 ⟨hf1, r25, r26, r27, r41, r42, r43, r44⟩
  have hE1 : Env I σ1 := Env.transfer I hE (fun a ha => hf1 a (by unfold EnvC at ha; omega))
  refine SHT.seq (mark_ht I σ1 hE1 fl F (by rw [hf1 24 (by omega)]; exact h.h24) (by exact_mod_cast r25)
    (by omega) (by omega) (fun v hv => by rw [hf1 _ (by omega)]; exact h.hz _ (by omega))) ?_

  apply SHT_of_forall
  rintro σ2 ⟨hf2, hmk⟩
  have b2 : ∀ a, ¬ MKX I F a → ¬ (25 ≤ a ∧ a ≤ 27 ∨ 41 ≤ a ∧ a ≤ 44) → σ2 a = σ0 a :=
    fun a h1 h2 => by rw [hf2 a h1, hf1 a h2]
  have hE2 : Env I σ2 := Env.transfer I hE (fun a ha => b2 a (by unfold MKX; unfold EnvC at ha; omega)
    (by unfold EnvC at ha; omega))
  refine SHT.seq (scan_ht I σ2 hE2 (SD I fl) (SD_sub I fl) F (F + I.n) (F + 2 * I.n)
    (by rw [hf2 25 (by unfold MKX; omega)]; exact_mod_cast r25)
    (by rw [hf2 26 (by unfold MKX; omega), r26]; push_cast; ring)
    (by rw [hf2 27 (by unfold MKX; omega), r27]; push_cast; ring)
    hmk
    (fun u hu => by rw [b2 _ (by unfold MKX; omega) (by omega)]; exact h.hz _ (by omega))
    (fun u hu => by rw [b2 _ (by unfold MKX; omega) (by omega)]; exact h.hz _ (by omega))
    (by omega) (by omega) (by omega) (by rw [h2n]; omega)) ?_

  apply SHT_of_forall
  rintro σ3 ⟨hf3, h40, h34, hpw, hlb⟩
  have b3 : ∀ a, ¬ SX I (F + I.n) (F + 2 * I.n) a → ¬ MKX I F a →
      ¬ (25 ≤ a ∧ a ≤ 27 ∨ 41 ≤ a ∧ a ≤ 44) → σ3 a = σ0 a :=
    fun a h1 h2 h3 => by rw [hf3 a h1, b2 a h2 h3]
  have v44 : σ3 44 = ((F + 4 * I.n + np I : ℕ) : ℤ) := by
    rw [hf3 44 (by unfold SX; omega), hf2 44 (by unfold MKX; omega), r44]; push_cast; ring
  refine SHT.seq (SHT.asg (i := 45) (e := .add (.v 44) (.v 34))
    (Q := fun σ => (∀ a, a ≠ 45 → σ a = σ3 a) ∧ σ 45 = ((F + 4 * I.n + np I + 2 ^ (SD I fl).card : ℕ) : ℤ))
    (by simp [Ex.depth]) (fun σ hσ => ?_)) ?_
  · subst hσ
    refine ⟨by norm_num, ?_, fun a ha => Function.update_of_ne ha _ _, ?_⟩
    · simp only [Ex.ok, Ex.eval, v44, h34]
      refine ⟨by norm_num, by norm_num, ?_⟩
      generalize 2 ^ (SD I fl).card = P at *
      generalize 2 ^ I.n = Q at *
      generalize 2 ^ W = WW at *
      omega
    · rw [Function.update_self]; simp only [Ex.eval, v44, h34]; push_cast; ring

  apply SHT_of_forall
  rintro σ4 ⟨hf4, h45⟩
  have b4 : ∀ a, a ≠ 45 → ¬ SX I (F + I.n) (F + 2 * I.n) a → ¬ MKX I F a →
      ¬ (25 ≤ a ∧ a ≤ 27 ∨ 41 ≤ a ∧ a ≤ 44) → σ4 a = σ0 a :=
    fun a h0 h1 h2 h3 => by rw [hf4 a h0, b3 a h1 h2 h3]
  have hE4 : Env I σ4 := Env.transfer I hE (fun a ha => by
    unfold EnvC at ha; exact b4 a (by omega) (by unfold SX; omega) (by unfold MKX; omega) (by omega))
  have hNP : NPre I W σ4 (SD I fl) (F + 2 * I.n) (F + 3 * I.n) :=
    ⟨hE4, by rw [hf4 27 (by norm_num), hf3 27 (by unfold SX; omega), hf2 27 (by unfold MKX; omega), r27]; push_cast; ring,
     by rw [hf4 40 (by norm_num), h40],
     by rw [hf4 41 (by norm_num), hf3 41 (by unfold SX; omega), hf2 41 (by unfold MKX; omega), r41]; push_cast; ring,
     fun i hi => by rw [hf4 _ (by omega), hlb i (by omega), if_pos hi],
     SD_sub I fl, by omega, by omega, by rw [h2n]; omega⟩
  refine SHT.seq (nbp_ht I σ4 (SD I fl) _ _ hNP) ?_

  apply SHT_of_forall
  rintro σ5 ⟨hf5, hnb⟩
  have b5 : ∀ a, ¬ NX I (F + 3 * I.n) a → a ≠ 45 → ¬ SX I (F + I.n) (F + 2 * I.n) a → ¬ MKX I F a →
      ¬ (25 ≤ a ∧ a ≤ 27 ∨ 41 ≤ a ∧ a ≤ 44) → σ5 a = σ0 a :=
    fun a h5 h0 h1 h2 h3 => by rw [hf5 a h5, b4 a h0 h1 h2 h3]
  have hE5 : Env I σ5 := Env.transfer I hE (fun a ha => by
    unfold EnvC at ha
    exact b5 a (by unfold NX; omega) (by omega) (by unfold SX; omega) (by unfold MKX; omega) (by omega))
  have hDP : DPre I W σ5 fl (F + I.n) (F + 4 * I.n) :=
    ⟨hE5, by rw [b5 24 (by unfold NX; omega) (by norm_num) (by unfold SX; omega) (by unfold MKX; omega) (by omega)]; exact h.h24,
     by rw [hf5 26 (by unfold NX; omega), hf4 26 (by norm_num), hf3 26 (by unfold SX; omega),
       hf2 26 (by unfold MKX; omega), r26]; push_cast; ring,
     by rw [hf5 43 (by unfold NX; omega), hf4 43 (by norm_num), hf3 43 (by unfold SX; omega),
       hf2 43 (by unfold MKX; omega), r43]; push_cast; ring,
     fun u hu => by rw [hf5 _ (by unfold NX; omega), hf4 _ (by omega), hpw u hu],
     by omega, by omega, by rw [h2n]; omega⟩
  refine SHT.seq (dmp_ht I σ5 fl _ _ hDP) ?_

  apply SHT_of_forall
  rintro σ6 ⟨hf6, hdm⟩
  have hM : IEM (sideE I fl F) σ6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show σ6 40 = ((SD I fl).card : ℤ)
      rw [hf6 40 (by unfold DX; omega), hf5 40 (by unfold NX; omega), hf4 40 (by norm_num), h40]
    · show σ6 41 = ((F + 3 * I.n : ℕ) : ℤ)
      rw [hf6 41 (by unfold DX; omega), hf5 41 (by unfold NX; omega), hf4 41 (by norm_num),
        hf3 41 (by unfold SX; omega), hf2 41 (by unfold MKX; omega), r41]; push_cast; ring
    · show σ6 42 = ((np I : ℕ) : ℤ)
      rw [hf6 42 (by unfold DX; omega), hf5 42 (by unfold NX; omega), hf4 42 (by norm_num),
        hf3 42 (by unfold SX; omega), hf2 42 (by unfold MKX; omega), r42]
    · show σ6 43 = ((F + 4 * I.n : ℕ) : ℤ)
      rw [hf6 43 (by unfold DX; omega), hf5 43 (by unfold NX; omega), hf4 43 (by norm_num),
        hf3 43 (by unfold SX; omega), hf2 43 (by unfold MKX; omega), r43]; push_cast; ring
    · show σ6 44 = ((F + 4 * I.n + np I : ℕ) : ℤ)
      rw [hf6 44 (by unfold DX; omega), hf5 44 (by unfold NX; omega), hf4 44 (by norm_num), v44]
    · show σ6 45 = ((F + 4 * I.n + np I + 2 ^ (SD I fl).card : ℕ) : ℤ)
      rw [hf6 45 (by unfold DX; omega), hf5 45 (by unfold NX; omega), h45]
    · intro u hu
      change u < (SD I fl).card at hu
      rw [sideE_nb]
      show σ6 (F + 3 * I.n + u) = _
      rw [hf6 _ (by unfold DX; omega), hnb u hu]
    · intro j hj
      change j < np I at hj
      rw [sideE_dm]
      exact hdm j hj
  refine SHT.seq (core_ht (sideE I fl F) hok σ6 hM) ?_

  apply SHT_of_forall
  rintro σ7 ⟨hf7, hgt⟩
  have v45 : σ7 45 = ((F + 4 * I.n + np I + 2 ^ (SD I fl).card : ℕ) : ℤ) := by
    rw [hf7 45 (by unfold CX; simp only [sideE]; omega), hf6 45 (by unfold DX; omega), hf5 45 (by unfold NX; omega), h45]
  have v34 : σ7 34 = ((2 ^ (SD I fl).card : ℕ) : ℤ) := by
    rw [hf7 34 (by unfold CX; simp only [sideE]; omega), hf6 34 (by unfold DX; omega), hf5 34 (by unfold NX; omega),
      hf4 34 (by norm_num), h34]
  apply SHT.asg (by simp [Ex.depth])
  intro σ hσ
  rw [hσ]
  have hval : Ex.eval σ7 (.add (.v 45) (.v 34)) = (((sideE I fl F).GT + 2 ^ (SD I fl).card : ℕ) : ℤ) := by
    simp only [Ex.eval, v45, v34, sideE]; push_cast; ring
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [Ex.ok, Ex.eval, v45, v34]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hb : F + 4 * I.n + np I + 2 ^ (SD I fl).card + 2 ^ (SD I fl).card < 2 ^ W := by
      generalize 2 ^ (SD I fl).card = P at hpd ⊢
      generalize 2 ^ I.n = Q at hpd hRW
      omega
    generalize 2 ^ (SD I fl).card = P at hb ⊢
    generalize 2 ^ W = WW at hb ⊢
    omega
  rw [hval]
  refine ⟨fun a ha => ?_, by rw [Function.update_self], ?_, ?_, ?_, fun u hu => ?_, fun Y hY => ?_⟩
  · change ¬((22 ≤ a ∧ a ≤ 70) ∨ (F ≤ a ∧ a < F + 4 * I.n + np I + 2 ^ (SD I fl).card + 2 ^ (SD I fl).card)) at ha
    rw [Function.update_of_ne (by omega), hf7 a (by unfold CX; simp only [sideE]; omega),
      hf6 a (by unfold DX; omega), hf5 a (by unfold NX; omega), hf4 a (by omega), hf3 a (by unfold SX; omega),
      hf2 a (by unfold MKX; omega), hf1 a (by omega)]
  · rw [Function.update_of_ne (by norm_num), v45]; rfl
  · rw [Function.update_of_ne (by norm_num), hf7 26 (by unfold CX; simp only [sideE]; omega),
      hf6 26 (by unfold DX; omega), hf5 26 (by unfold NX; omega), hf4 26 (by norm_num),
      hf3 26 (by unfold SX; omega), hf2 26 (by unfold MKX; omega), r26]
  · rw [Function.update_of_ne (by norm_num), v34]
  · rw [Function.update_of_ne (by omega), hf7 _ (by unfold CX; simp only [sideE]; omega),
      hf6 _ (by unfold DX; omega), hf5 _ (by unfold NX; omega), hf4 _ (by omega), hpw u hu]
  · have hY' : (sideE I fl F).GT + Y ≠ 23 := by simp only [sideE]; omega
    rw [Function.update_of_ne hY', hgt Y hY]; rfl

end KColoringFaster.TB
end

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE CongruencyTU KColoringFaster.RAM

variable (I : TwoBlockInstance)

def INB : St := .seq (.asg 81 (.mod (.div (.v 77) (.rd (.add (.v 72) (.v 80)))) (.c 2)))
  (.ite (.c 1) (.rd (.add (.v 75) (.v 80)))
    (.ite (.v 81) (.c 0) (.asg 79 (.add (.v 79) (.rd (.add (.v 75) (.v 80))))) .skip)
    (.ite (.v 81) (.c 0) (.asg 78 (.c 1)) .skip))

def OTAIL : St := .ite (.v 78) (.c 0)
  (.ite (.c 1) (.rd (.add (.v 71) (.v 77))) (.ite (.c 1) (.rd (.add (.v 74) (.v 79))) (.asg 76 (.c 1)) .skip) .skip)
  .skip

def OB : St := .seq (.seq (.asg 78 (.c 0)) (.asg 79 (.c 0))) (.seq (St.forL 80 (.v 20) INB) OTAIL)

def ENUM : St := .seq (.asg 76 (.c 0)) (St.forL 77 (.v 73) OB)

theorem bit_eval (x v : ℕ) :
    (x : ℤ) / (if v ∈ SD I 1 then ((2 ^ posIn (SD I 1) v : ℕ) : ℤ) else 0) % 2 = if bX I x v then 1 else 0 := by
  unfold bX
  by_cases hv : v ∈ SD I 1
  · simp only [hv, if_true, decide_true, Bool.true_and]
    have key : (((x / 2 ^ posIn (SD I 1) v % 2 : ℕ)) : ℤ) = (x : ℤ) / ((2 ^ posIn (SD I 1) v : ℕ) : ℤ) % 2 := by
      push_cast; rfl
    rw [← key, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ posIn (SD I 1) v) with h | h <;> simp [h]
  · simp [hv]

noncomputable def yPart (x v : ℕ) : ℕ :=
  mkb (fun i => decide (atIn (SD I 0) i < v) && !bX I x (atIn (SD I 0) i)) (SD I 0).card

theorem yPart_zero (x : ℕ) : yPart I x 0 = 0 := by
  unfold yPart; rw [mkb_congr _ (fun _ => false) _ (fun i _ => by simp)]; exact mkb_false _

theorem yPart_n (x : ℕ) : yPart I x I.n = yOf I x := by
  unfold yPart yOf; apply mkb_congr; intro i hi
  simp [atIn_lt I (SD_sub I 0) hi]

theorem yPart_succ (x v : ℕ) : yPart I x (v + 1) = yPart I x v +
    (if v ∈ SD I 0 ∧ bX I x v = false then 2 ^ posIn (SD I 0) v else 0) := by
  split_ifs with h
  · obtain ⟨hv, hb⟩ := h
    unfold yPart
    apply mkb_insert _ _ (posIn (SD I 0) v)
    · simp [atIn_posIn hv]
    · intro i hi
      obtain ⟨hm, hp⟩ := atIn_spec hi
      by_cases he : i = posIn (SD I 0) v
      · subst he; simp [atIn_posIn hv, hb]
      · have hne : atIn (SD I 0) i ≠ v := fun h' => he (by rw [← hp, h'])
        have : atIn (SD I 0) i < v + 1 ↔ atIn (SD I 0) i < v := by omega
        simp [this, he]
    · exact posIn_lt hv
  · rw [Nat.add_zero]
    unfold yPart; apply mkb_congr; intro i hi
    obtain ⟨hm, hp⟩ := atIn_spec hi
    by_cases he : atIn (SD I 0) i = v
    · rw [he] at hm ⊢
      have : bX I x v = true := by
        by_contra hc; exact h ⟨hm, by simpa using hc⟩
      simp [this]
    · have : atIn (SD I 0) i < v + 1 ↔ atIn (SD I 0) i < v := by omega
      simp [this]

theorem badP_succ (x v : ℕ) : (∃ v' < v + 1, v' ∉ SD I 0 ∧ bX I x v' = false) ↔
    (∃ v' < v, v' ∉ SD I 0 ∧ bX I x v' = false) ∨ (v ∉ SD I 0 ∧ bX I x v = false) := by
  constructor
  · rintro ⟨v', hv', h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with h1 | h1
    · exact Or.inl ⟨v', h1, h⟩
    · subst h1; exact Or.inr h
  · rintro (⟨v', hv', h⟩ | h)
    · exact ⟨v', by omega, h⟩
    · exact ⟨v, by omega, h⟩

structure EB (W : ℕ) (σ : ℕ → ℤ) (GQ PQ GR PR : ℕ) : Prop where
  h20 : σ 20 = I.n
  h71 : σ 71 = GQ
  h72 : σ 72 = PQ
  h73 : σ 73 = ((2 ^ (SD I 1).card : ℕ) : ℤ)
  h74 : σ 74 = GR
  h75 : σ 75 = PR
  hpq : ∀ u < I.n, σ (PQ + u) = if u ∈ SD I 1 then ((2 ^ posIn (SD I 1) u : ℕ) : ℤ) else 0
  hpr : ∀ u < I.n, σ (PR + u) = if u ∈ SD I 0 then ((2 ^ posIn (SD I 0) u : ℕ) : ℤ) else 0
  hgq : ∀ Y < 2 ^ (SD I 1).card, σ (GQ + Y) = cnt (locA I 1) (locD I 1) (np I) (SD I 1).card (bits Y)
  hgr : ∀ Y < 2 ^ (SD I 0).card, σ (GR + Y) = cnt (locA I 0) (locD I 0) (np I) (SD I 0).card (bits Y)
  hlo : 100 ≤ PQ ∧ 100 ≤ PR ∧ 100 ≤ GQ ∧ 100 ≤ GR
  hR : GQ + GR + PQ + PR + I.n + 4 * 2 ^ I.n + 16 < 2 ^ W

theorem EB.transfer {W : ℕ} {σ σ' : ℕ → ℤ} {GQ PQ GR PR : ℕ} (h : EB I W σ GQ PQ GR PR)
    (hf : ∀ a, (a < 76 ∨ 81 < a) → σ' a = σ a) : EB I W σ' GQ PQ GR PR := by
  have hlo := h.hlo
  exact ⟨by rw [hf 20 (by omega)]; exact h.h20, by rw [hf 71 (by omega)]; exact h.h71,
    by rw [hf 72 (by omega)]; exact h.h72, by rw [hf 73 (by omega)]; exact h.h73,
    by rw [hf 74 (by omega)]; exact h.h74, by rw [hf 75 (by omega)]; exact h.h75,
    fun u hu => by rw [hf _ (by omega)]; exact h.hpq u hu,
    fun u hu => by rw [hf _ (by omega)]; exact h.hpr u hu,
    fun Y hY => by rw [hf _ (by omega)]; exact h.hgq Y hY,
    fun Y hY => by rw [hf _ (by omega)]; exact h.hgr Y hY, h.hlo, h.hR⟩

def JI (σ0 : ℕ → ℤ) (x v : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, (a < 78 ∨ 81 < a) → σ a = σ0 a) ∧
    σ 78 = (if ∃ v' < v, v' ∉ SD I 0 ∧ bX I x v' = false then 1 else 0) ∧ σ 79 = yPart I x v

theorem inb_ht {W : ℕ} (σ0 : ℕ → ℤ) {GQ PQ GR PR : ℕ} (hE0 : EB I W σ0 GQ PQ GR PR) (x : ℕ)
    (hx : x < 2 ^ (SD I 1).card) (h77 : σ0 77 = x) (v : ℕ) (hv : v < I.n) :
    SHT W INB (fun σ => JI I σ0 x v σ ∧ σ 80 = v) (fun σ => JI I σ0 x (v + 1) σ ∧ σ 80 = v) INB.cost := by
  apply SHT.of_wp (by simp [INB, St.dok, Ex.depth]) _ le_rfl
  rintro σ ⟨⟨hfr, h78, h79⟩, h80⟩
  have hE := hE0.transfer I (fun a ha => hfr a (by omega))
  have hx77 : σ 77 = x := by rw [hfr 77 (by omega)]; exact h77
  have hR := hE.hR; have hlo := hE.hlo
  have hdq : 2 ^ (SD I 1).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) (card_le_n I (SD_sub I 1))
  have ea : ((PQ : ℤ) + (v : ℤ)).toNat = PQ + v := by omega
  have eb : ((PR : ℤ) + (v : ℤ)).toNat = PR + v := by omega
  have n1 : PR + v ≠ 81 := by omega
  have hq := hE.hpq v hv
  have hr := hE.hpr v hv
  have hbit := bit_eval I x v
  have hxq : ((x : ℤ) / (if v ∈ SD I 1 then ((2 ^ posIn (SD I 1) v : ℕ) : ℤ) else 0)).natAbs < 2 ^ W := by
    have h1 := Int.ediv_nonneg (a := (x : ℤ)) (b := (if v ∈ SD I 1 then ((2 ^ posIn (SD I 1) v : ℕ) : ℤ) else 0))
      (by omega) (by split_ifs <;> positivity)
    have h2 := Int.ediv_le_self (if v ∈ SD I 1 then ((2 ^ posIn (SD I 1) v : ℕ) : ℤ) else 0) (Int.natCast_nonneg x)
    generalize (x : ℤ) / (if v ∈ SD I 1 then ((2 ^ posIn (SD I 1) v : ℕ) : ℤ) else 0) = z at h1 h2 ⊢
    generalize 2 ^ (SD I 1).card = P at hx hdq
    generalize 2 ^ I.n = Q at hdq hR
    omega
  have hyl := mkb_lt (fun i => decide (atIn (SD I 0) i < v + 1) && !bX I x (atIn (SD I 0) i)) (SD I 0).card
  have hd0 : 2 ^ (SD I 0).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) (card_le_n I (SD_sub I 0))
  have hys := yPart_succ I x v
  have hyl' : yPart I x (v + 1) < 2 ^ (SD I 0).card := hyl
  simp only [INB, wp, Ex.ok, Ex.eval, hE.h72, h80, ea, hq, hx77, hbit, hxq]
  have hb1 : ((if bX I x v = true then (1:ℤ) else 0)).natAbs < 2 ^ W := by
    have : 1 < 2 ^ W := lt_of_le_of_lt (by omega) hR
    split_ifs <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega
  generalize hB : (if bX I x v = true then (1:ℤ) else 0) = B at hb1 ⊢
  simp only [Function.update_of_ne (show (75:ℕ) ≠ 81 by norm_num), Function.update_of_ne (show (80:ℕ) ≠ 81 by norm_num),
    Function.update_of_ne (show (79:ℕ) ≠ 81 by norm_num), Function.update_self, hE.h75, h80, eb, Function.update_of_ne n1,
    hr, h79, hb1]
  unfold JI
  by_cases hv0 : v ∈ SD I 0 <;> cases hb : bX I x v <;> simp only [hb, hv0, if_true, if_false] at hB hr hys ⊢ <;> subst hB
  all_goals refine ⟨by norm_num, ⟨⟨by norm_num, ⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, trivial⟩,
    by omega, trivial⟩, by omega,
    ⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, fun hc => ?_, fun hc => ?_⟩
  all_goals first
    | (exfalso; have : (1 : ℤ) ≤ ((2 ^ posIn (SD I 0) v : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
       exact hc this)
    | (exfalso; norm_num at hc; done)
    | skip
  all_goals refine ⟨by norm_num, by omega, fun hc2 => ?_, fun hc2 => ?_⟩
  all_goals first
    | (exfalso; simp at hc2; done)
    | skip
  all_goals simp only [Bool.false_eq_true, if_false, if_true, and_true]
  all_goals (repeat' apply And.intro)
  all_goals first
    | omega
    | (intro a ha; simp only [Function.update_apply]; split_ifs <;> first | omega | exact hfr a ha)
    | (have hs := hys; simp only [hv0, hb, and_true, if_true] at hs; omega)
    | (simp only [Function.update_apply, badP_succ]; norm_num [h78, h79, h80, hys, hv0, hb])

def good (x : ℕ) : Prop := (∀ v < I.n, v ∉ SD I 0 → bX I x v = true) ∧
  Colorable (locA I 1) (locD I 1) (np I) (bits x) ∧ Colorable (locA I 0) (locD I 0) (np I) (bits (yOf I x))

theorem good_succ (k : ℕ) : (∃ x < k + 1, good I x) ↔ (∃ x < k, good I x) ∨ good I k := by
  constructor
  · rintro ⟨x, hx, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h1 | h1
    · exact Or.inl ⟨x, h1, h⟩
    · subst h1; exact Or.inr h
  · rintro (⟨x, hx, h⟩ | h)
    · exact ⟨x, by omega, h⟩
    · exact ⟨k, by omega, h⟩

theorem col_iff (fl Y : ℕ) (hY : Y < 2 ^ (SD I fl).card) :
    Colorable (locA I fl) (locD I fl) (np I) (bits Y) ↔
      0 < cnt (locA I fl) (locD I fl) (np I) (SD I fl).card (bits Y) :=
  colorable_iff_core (sideE I fl 0) Y hY

def OI (σ0 : ℕ → ℤ) (k : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, (a < 76 ∨ 81 < a) → σ a = σ0 a) ∧ σ 76 = (if ∃ x < k, good I x then 1 else 0)

def OBc (n : ℕ) : ℕ := St.cost (.seq (.asg 78 (.c 0)) (.asg 79 (.c 0))) + (forCost n 1 INB.cost + OTAIL.cost)

theorem otail_ht {W : ℕ} (σs : ℕ → ℤ) {GQ PQ GR PR : ℕ} (hEs : EB I W σs GQ PQ GR PR) (σ0 : ℕ → ℤ) (k : ℕ)
    (hk : k < 2 ^ (SD I 1).card) (hfs : ∀ a, (a < 76 ∨ 81 < a) → σs a = σ0 a)
    (h76 : σs 76 = (if ∃ x < k, good I x then 1 else 0)) (h77 : σs 77 = k) :
    SHT W OTAIL (fun σ => JI I σs k I.n σ ∧ σ 80 = I.n) (fun σ => OI I σ0 (k + 1) σ ∧ σ 77 = k) OTAIL.cost := by
  apply SHT.of_wp (by simp [OTAIL, St.dok, Ex.depth]) _ le_rfl
  rintro σ ⟨⟨hfr, h78, h79⟩, h80⟩
  have hE := hEs.transfer I (fun a ha => hfr a (by omega))
  have h77' : σ 77 = k := by rw [hfr 77 (by omega)]; exact h77
  have h76' : σ 76 = (if ∃ x < k, good I x then 1 else 0) := by rw [hfr 76 (by omega)]; exact h76
  have hR := hE.hR; have hlo := hE.hlo
  have hdq : 2 ^ (SD I 1).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) (card_le_n I (SD_sub I 1))
  have hd0 : 2 ^ (SD I 0).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) (card_le_n I (SD_sub I 0))
  have hyl := yOf_lt I k
  have ea : ((GQ : ℤ) + (k : ℤ)).toNat = GQ + k := by omega
  have eb : ((GR : ℤ) + ((yOf I k : ℕ) : ℤ)).toNat = GR + yOf I k := by omega
  rw [yPart_n] at h79
  have hq := hE.hgq k hk
  have hr := hE.hgr (yOf I k) hyl
  have c1 := col_iff I 1 k hk
  have c0 := col_iff I 0 (yOf I k) hyl
  have hb : (∃ v' < I.n, v' ∉ SD I 0 ∧ bX I k v' = false) ↔ ¬ ∀ v < I.n, v ∉ SD I 0 → bX I k v = true := by
    constructor
    · rintro ⟨v, hv, h1, h2⟩ h; rw [h v hv h1] at h2; exact absurd h2 (by simp)
    · intro h; push_neg at h; obtain ⟨v, hv, h1, h2⟩ := h; exact ⟨v, hv, h1, by simpa using h2⟩
  have hframe : ∀ a, (a < 76 ∨ 81 < a) → σ a = σ0 a := fun a ha => by rw [hfr a (by omega), hfs a ha]
  have hWW : 1 < 2 ^ W := lt_of_le_of_lt (by omega) hR
  simp only [OTAIL, wp, Ex.ok, Ex.eval, h78, hE.h71, h77', ea, hq, hE.h74, h79, eb, hr]
  unfold OI
  simp only [good_succ]
  refine ⟨by norm_num, by omega, fun hc => ?_, fun hc => ?_⟩
  · have hg1 : ∀ v < I.n, v ∉ SD I 0 → bX I k v = true := by
      by_contra hcon; rw [if_pos (hb.mpr hcon)] at hc; norm_num at hc
    refine ⟨by omega, ⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, fun hc1 => ?_, fun hc1 => ?_⟩
    · have hC1 : Colorable (locA I 1) (locD I 1) (np I) (bits k) := c1.mpr (by exact_mod_cast hc1)
      refine ⟨by omega, ⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, fun hc2 => ?_, fun hc2 => ?_⟩
      · have hC0 : Colorable (locA I 0) (locD I 0) (np I) (bits (yOf I k)) := c0.mpr (by exact_mod_cast hc2)
        refine ⟨by norm_num, by omega, ⟨fun a ha => ?_, ?_⟩, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact hframe a ha
        · rw [Function.update_self, if_pos (Or.inr ⟨hg1, hC1, hC0⟩)]
        · rw [Function.update_of_ne (by norm_num)]; exact h77'
      · have hn : ¬ good I k := fun ⟨_, _, h3⟩ => hc2 (by exact_mod_cast c0.mp h3)
        refine ⟨⟨hframe, ?_⟩, trivial⟩
        rw [h76']; simp [hn]
    · have hn : ¬ good I k := fun ⟨_, h2, _⟩ => hc1 (by exact_mod_cast c1.mp h2)
      refine ⟨⟨hframe, ?_⟩, trivial⟩
      rw [h76']; simp [hn]
  · have hn : ¬ good I k := by
      rintro ⟨h1, _, _⟩; rw [if_neg (fun h => hb.mp h h1)] at hc; exact hc le_rfl
    refine ⟨⟨hframe, ?_⟩, trivial⟩
    rw [h76']; simp [hn]

theorem ob_ht {W : ℕ} (σ0 : ℕ → ℤ) {GQ PQ GR PR : ℕ} (hE0 : EB I W σ0 GQ PQ GR PR) (k : ℕ)
    (hk : k < 2 ^ (SD I 1).card) :
    SHT W OB (fun σ => OI I σ0 k σ ∧ σ 77 = k) (fun σ => OI I σ0 (k + 1) σ ∧ σ 77 = k) (OBc I.n) := by
  apply SHT_of_forall
  rintro σs ⟨⟨hfs, h76⟩, h77⟩
  have hEs := hE0.transfer I (fun a ha => hfs a ha)
  have hR := hEs.hR
  have hn2 : I.n + 2 < 2 ^ W := lt_of_le_of_lt (by omega) hR
  unfold OB OBc
  refine SHT.seq (SHT.of_wp (Q := JI I σs k 0) (by simp [St.dok, Ex.depth]) ?_ le_rfl) ?_
  · rintro σ rfl
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by norm_num, by norm_num <;> omega, by norm_num, by norm_num <;> omega, fun a ha => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by norm_num), Function.update_self]; simp
    · rw [Function.update_self, yPart_zero]; rfl
  refine SHT.seq (SHT.forL I.n (JI I σs k) (by norm_num) (by simp [Ex.depth]) hn2 ?_ ?_ ?_ ?_) ?_
  · intro σ ⟨hf, h78, h79⟩
    exact ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hf a ha,
      by rw [Function.update_of_ne (by norm_num)]; exact h78, by rw [Function.update_of_ne (by norm_num)]; exact h79⟩
  · intro j σ _ ⟨hf, _, _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hf 20 (by omega)]; exact hEs.h20
  · intro j σ z ⟨hf, h78, h79⟩
    exact ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hf a ha,
      by rw [Function.update_of_ne (by norm_num)]; exact h78, by rw [Function.update_of_ne (by norm_num)]; exact h79⟩
  · intro j hj
    exact inb_ht I σs hEs k hk h77 j hj
  · exact otail_ht I σs hEs σ0 k hk hfs h76 h77

noncomputable def ENUMc (n d : ℕ) : ℕ := 2 + forCost (2 ^ d) 1 (OBc n)

theorem enum_ht {W : ℕ} (σ0 : ℕ → ℤ) {GQ PQ GR PR : ℕ} (hE0 : EB I W σ0 GQ PQ GR PR) :
    SHT W ENUM (· = σ0)
      (fun σ => (∀ a, (a < 76 ∨ 81 < a) → σ a = σ0 a) ∧ σ 76 = if I.Yes then 1 else 0)
      (ENUMc I.n (SD I 1).card) := by
  have hR := hE0.hR
  have hdq : 2 ^ (SD I 1).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) (card_le_n I (SD_sub I 1))
  have hn2 : 2 ^ (SD I 1).card + 2 < 2 ^ W := lt_of_le_of_lt (by omega) hR
  unfold ENUM ENUMc
  refine SHT.seq (SHT.asg (Q := OI I σ0 0) (by simp [Ex.depth]) ?_) ?_
  · rintro σ rfl
    refine ⟨by norm_num, by simp [Ex.ok] <;> omega, fun a ha => ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]
    · rw [Function.update_self]; simp [Ex.eval]
  refine (SHT.forL (2 ^ (SD I 1).card) (OI I σ0) (by norm_num) (by simp [Ex.depth]) hn2 ?_ ?_ ?_ ?_).mono
    (fun _ h => h) ?_ le_rfl
  · intro σ ⟨hf, h76⟩
    exact ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hf a ha,
      by rw [Function.update_of_ne (by norm_num)]; exact h76⟩
  · intro j σ _ ⟨hf, _⟩
    refine ⟨by simp [Ex.ok], ?_⟩
    simp only [Ex.eval]; rw [hf 73 (by omega)]; exact hE0.h73
  · intro j σ z ⟨hf, h76⟩
    exact ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hf a ha,
      by rw [Function.update_of_ne (by norm_num)]; exact h76⟩
  · intro j hj
    exact ob_ht I σ0 hE0 j hj
  · rintro σ ⟨⟨hf, h76⟩, _⟩
    refine ⟨hf, ?_⟩
    rw [h76]
    have : (∃ x < 2 ^ (SD I 1).card, good I x) ↔ I.Yes := (yes_iff_mask I).symm
    simp only [this]

end KColoringFaster.TB
end


