-- Prove2me | Definitions.hex_86.hex_42.Def_KCF_TBX_2
-- name    : KCF_TBX_2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:58:47.395974+00:00
-- url     : https://prove2.me/theorems/864250d6-c676-568e-ac87-6f7720150503
-- title:
--   Two-block coloring II: Möbius transform and per-side preprocessing
-- statement:
--   The in-place Möbius (subset-sum) transform that turns the product table into the counts $c(Y)=\sum_{Z\subseteq Y}(-1)^{|Y\setminus Z|}\prod_j \mathrm{ind}(Z\cap D_j)$, whose positivity characterizes colorability of $G[Y]$ with the color domains $D_j$ (inclusion–exclusion), packaged as one RAM routine; and the per-side preprocessing routines: marking the vertices of one side, scanning them into local positions with powers $2^{\mathrm{pos}(v)}$, building the local neighbourhood masks and the local domain masks of the colors of that side.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2 that implements the algorithm of Theorem 3.7; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.3, Theorem 3.7 (Two-block restricted coloring), p. 11

import Mathlib
import Definitions.hex_ad.hex_c8.Def_KCF_RAM_Top
import Definitions.hex_73.hex_c3.Def_KCF_TBX_1

section
open Classical Finset

namespace KColoringFaster.IE
open CongruencyTU KColoringFaster.RAM

theorem cnt_le_zero (A : ℕ → ℕ → Prop) (D : ℕ → Finset ℕ) (m i : ℕ) (Y : Finset ℕ) :
    cnt A D m i Y ≤ cnt A D m 0 Y := by
  unfold cnt
  exact card_le_card (fun F hF => mem_filter.mpr ⟨(mem_filter.mp hF).1,
    fun u _ hu => absurd hu (Nat.not_lt_zero _)⟩)

theorem cnt_zero_gpr (e : IED) (Y : ℕ) : cnt e.A e.D e.m 0 (bits Y) = gpr e Y e.m := by
  rw [cnt_zero]; rfl

theorem cnt_le_pow (e : IED) (hD : ∀ j, e.D j ⊆ range e.d) (i Y : ℕ) :
    cnt e.A e.D e.m i (bits Y) ≤ (2 ^ e.d) ^ e.m :=
  (cnt_le_zero _ _ _ _ _).trans ((cnt_zero_gpr e Y).le.trans (gpr_le e hD Y e.m))

def MWR : St := .wr (.add (.v 45) (.v 68))
  (.sub (.rd (.add (.v 45) (.v 68))) (.rd (.sub (.add (.v 45) (.v 68)) (.v 69))))
def MBODY : St := .seq (.asg 70 (.mod (.div (.v 68) (.v 69)) (.c 2))) (.ite (.c 1) (.v 70) MWR .skip)
def MOUT : St := .seq (St.forL 68 (.v 61) MBODY) (.asg 69 (.mul (.c 2) (.v 69)))
def MOB : St := .seq (.asg 69 (.c 1)) (St.forL 67 (.v 40) MOUT)

def MX (e : IED) (a : ℕ) : Prop := (67 ≤ a ∧ a ≤ 70) ∨ (e.GT ≤ a ∧ a < e.GT + 2 ^ e.d)

noncomputable def MBc : ℕ := 6 + (1 + 1 + (MWR.cost + 0 + 2))
noncomputable def MOBc (d : ℕ) : ℕ := 2 + forCost d 1 (forCost (2 ^ d) 1 MBc + 4)

structure MPre (e : IED) (σ : ℕ → ℤ) : Prop where
  hM : IEM e σ
  h61 : σ 61 = ((2 ^ e.d : ℕ) : ℤ)
  hg : ∀ Y < 2 ^ e.d, σ (e.GT + Y) = gpr e Y e.m

theorem MPre.regs {W : ℕ} {e : IED} (hok : IEOk W e) {σ σ' : ℕ → ℤ} (h : MPre e σ)
    (hf : ∀ a, ¬ MX e a → σ' a = σ a) : IEM e σ' ∧ σ' 61 = ((2 ^ e.d : ℕ) : ℤ) := by
  have := hok.h1; have := hok.h2; have := hok.h3; have := hok.h4
  refine ⟨h.hM.transfer (fun a ha => hf a (by unfold MX; omega)) hok, ?_⟩
  rw [hf 61 (by unfold MX; omega)]; exact h.h61

set_option maxHeartbeats 2000000 in
theorem mbody_ht {W : ℕ} (e : IED) (hok : IEOk W e) (σ1 : ℕ → ℤ) (hP : MPre e σ1) (i y : ℕ)
    (hi : i < e.d) (hy : y < 2 ^ e.d) :
    SHT W MBODY
      (fun σ => ((∀ a, ¬ MX e a → σ a = σ1 a) ∧ σ 67 = i ∧ σ 69 = ((2 ^ i : ℕ) : ℤ) ∧
        ∀ Y < 2 ^ e.d, σ (e.GT + Y) = if Y < y then cnt e.A e.D e.m (i + 1) (bits Y)
          else cnt e.A e.D e.m i (bits Y)) ∧ σ 68 = y)
      (fun σ => ((∀ a, ¬ MX e a → σ a = σ1 a) ∧ σ 67 = i ∧ σ 69 = ((2 ^ i : ℕ) : ℤ) ∧
        ∀ Y < 2 ^ e.d, σ (e.GT + Y) = if Y < y + 1 then cnt e.A e.D e.m (i + 1) (bits Y)
          else cnt e.A e.D e.m i (bits Y)) ∧ σ 68 = y)
      MBc := by
  have h1 := hok.h1; have h2 := hok.h2; have h3 := hok.h3; have h4 := hok.h4; have h5 := hok.h5
  have hW := hok.hW
  have hd1 := Nat.one_le_two_pow (n := e.d)
  have hdW : (2 ^ e.d) ^ e.m ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.pow_le_pow_right hd1 (by omega)
  have hdd : 2 ^ e.d ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.le_self_pow (by omega) _
  have hi2 : 2 ^ i < 2 ^ e.d := Nat.pow_lt_pow_right (by norm_num) hi
  have hcl := cnt_le_pow e hok.hD
  let Pre : (ℕ → ℤ) → Prop := fun σ => ((∀ a, ¬ MX e a → σ a = σ1 a) ∧ σ 67 = i ∧
    σ 69 = ((2 ^ i : ℕ) : ℤ) ∧ ∀ Y < 2 ^ e.d, σ (e.GT + Y) = if Y < y then cnt e.A e.D e.m (i + 1) (bits Y)
      else cnt e.A e.D e.m i (bits Y)) ∧ σ 68 = y
  let Post : (ℕ → ℤ) → Prop := fun σ => ((∀ a, ¬ MX e a → σ a = σ1 a) ∧ σ 67 = i ∧
    σ 69 = ((2 ^ i : ℕ) : ℤ) ∧ ∀ Y < 2 ^ e.d, σ (e.GT + Y) = if Y < y + 1 then cnt e.A e.D e.m (i + 1) (bits Y)
      else cnt e.A e.D e.m i (bits Y)) ∧ σ 68 = y
  have s1 : SHT W (.asg 70 (.mod (.div (.v 68) (.v 69)) (.c 2))) Pre
      (fun σ => Pre σ ∧ σ 70 = ((if y.testBit i then 1 else 0 : ℕ) : ℤ)) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hfr, h67, h69, htab⟩, h68⟩
    have ev : Ex.eval σ (.mod (.div (.v 68) (.v 69)) (.c 2)) = ((if y.testBit i then 1 else 0 : ℕ) : ℤ) := by
      simp only [Ex.eval, h68, h69]; exact bit_eval y i
    refine ⟨by norm_num, ?_, ?_⟩
    · simp only [Ex.ok]
      refine ⟨⟨by norm_num, by norm_num, ?_⟩, by simp; omega, ?_⟩
      · simp only [Ex.eval, h68, h69]; rw [← Int.natCast_div, Int.natAbs_natCast]
        have := Nat.div_le_self y (2 ^ i); omega
      · show (Ex.eval σ (.mod (.div (.v 68) (.v 69)) (.c 2))).natAbs < _
        rw [ev, Int.natAbs_natCast]; split_ifs <;> omega
    · rw [ev]
      refine ⟨⟨⟨fun a ha => ?_, ?_, ?_, fun Y hY => ?_⟩, ?_⟩, Function.update_self ..⟩
      · rw [Function.update_of_ne (by unfold MX at ha; omega)]; exact hfr a ha
      · rw [Function.update_of_ne (by norm_num)]; exact h67
      · rw [Function.update_of_ne (by norm_num)]; exact h69
      · rw [Function.update_of_ne (by omega)]; exact htab Y hY
      · rw [Function.update_of_ne (by norm_num)]; exact h68
  have s2 : SHT W (.ite (.c 1) (.v 70) MWR .skip)
      (fun σ => Pre σ ∧ σ 70 = ((if y.testBit i then 1 else 0 : ℕ) : ℤ)) Post (1 + 1 + (MWR.cost + 0 + 2)) := by
    apply SHT.ite (T1 := MWR.cost) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ _ => ⟨by simp only [Ex.ok, Int.natAbs_one]; omega, by simp [Ex.ok]⟩)
    · apply SHT.of_wp (by simp [MWR, St.dok, Ex.depth]) _ le_rfl
      rintro σ ⟨⟨⟨⟨hfr, h67, h69, htab⟩, h68⟩, h70⟩, hle⟩
      have hb : y.testBit i = true := by
        simp only [Ex.eval, h70] at hle
        by_contra hc; simp [hc] at hle
      have hyi := Nat.ge_two_pow_of_testBit hb
      have hP' := hP.regs hok hfr
      have hmem : i ∈ bits y := mem_bits.mpr hb
      have hsub := bits_sub_two_pow hb
      have hnm : i ∉ bits (y - 2 ^ i) := by rw [hsub]; simp
      have k1 := cnt_succ_of_mem e.A e.D e.m i (bits y) hmem
      have k2 := cnt_succ_of_not_mem e.A e.D e.m i (bits (y - 2 ^ i)) hnm
      have t1 := htab y hy
      have hp0 := Nat.two_pow_pos i
      have t2 := htab (y - 2 ^ i) (lt_of_le_of_lt (Nat.sub_le _ _) hy)
      rw [if_neg (lt_irrefl _)] at t1
      rw [if_pos (Nat.sub_lt (by omega) hp0), k2, hsub] at t2
      have a1 : ((e.GT : ℤ) + (y : ℤ)).toNat = e.GT + y := by omega
      have a2 : ((e.GT : ℤ) + (y : ℤ) - ((2 ^ i : ℕ) : ℤ)).toNat = e.GT + (y - 2 ^ i) := by omega
      have c1 := hcl i y
      have c2 := hcl i (y - 2 ^ i)
      have c3 := hcl (i + 1) y
      rw [hsub] at c2
      have ev : (cnt e.A e.D e.m i (bits y) : ℤ) - (cnt e.A e.D e.m i ((bits y).erase i) : ℤ) =
          (cnt e.A e.D e.m (i + 1) (bits y) : ℤ) := by rw [← k1]; push_cast; ring
      simp only [MWR, wp, Ex.ok, Ex.eval, hP'.1.r45, h68, h69, a1, a2, t1, t2, ev]
      have hb2 : ((e.GT : ℤ) + (y : ℤ) - ((2 ^ i : ℕ) : ℤ)).natAbs = e.GT + (y - 2 ^ i) := by
        rw [show (e.GT : ℤ) + (y : ℤ) - ((2 ^ i : ℕ) : ℤ) = ((e.GT + (y - 2 ^ i) : ℕ) : ℤ) by
          push_cast [Nat.cast_sub hyi]; ring, Int.natAbs_natCast]
      have hb1 : ((e.GT : ℤ) + (y : ℤ)).natAbs = e.GT + y := by
        rw [← Nat.cast_add, Int.natAbs_natCast]
      refine ⟨⟨by norm_num, by norm_num, by rw [hb1]; omega⟩, ⟨⟨⟨by norm_num, by norm_num, by rw [hb1]; omega⟩, by omega⟩,
        ⟨⟨⟨by norm_num, by norm_num, by rw [hb1]; omega⟩, by norm_num, by rw [hb2]; omega⟩, by omega⟩,
        by rw [Int.natAbs_natCast]; omega⟩, by omega, ?_⟩
      · refine ⟨⟨fun a ha => ?_, ?_, ?_, fun Y hY => ?_⟩, ?_⟩
        · rw [Function.update_of_ne (by unfold MX at ha; omega)]; exact hfr a ha
        · rw [Function.update_of_ne (by omega)]; exact h67
        · rw [Function.update_of_ne (by omega)]; exact h69
        · by_cases hYe : Y = y
          · subst hYe; rw [Function.update_self, if_pos (by omega)]
          · rw [Function.update_of_ne (by omega), htab Y hY]
            by_cases hYy : Y < y
            · rw [if_pos hYy, if_pos (by omega)]
            · rw [if_neg hYy, if_neg (by omega)]
        · rw [Function.update_of_ne (by omega)]; exact h68
    · refine (SHT.skip _).mono (fun _ h => h) ?_ le_rfl
      rintro σ ⟨⟨⟨⟨hfr, h67, h69, htab⟩, h68⟩, h70⟩, hle⟩
      have hb : y.testBit i = false := by
        simp only [Ex.eval, h70] at hle
        by_contra hc; rw [Bool.not_eq_false] at hc; simp [hc] at hle
      have hnm : i ∉ bits y := fun h => by rw [mem_bits] at h; rw [h] at hb; exact absurd hb (by simp)
      have k := cnt_succ_of_not_mem e.A e.D e.m i (bits y) hnm
      refine ⟨⟨hfr, h67, h69, fun Y hY => ?_⟩, h68⟩
      rw [htab Y hY]
      by_cases hYe : Y = y
      · subst hYe; rw [if_neg (lt_irrefl _), if_pos (by omega), k]
      · by_cases hYy : Y < y
        · rw [if_pos hYy, if_pos (by omega)]
        · rw [if_neg hYy, if_neg (by omega)]
  exact (SHT.seq s1 s2).mono (fun _ h => h) (fun _ h => h) (by unfold MBc; omega)

set_option maxHeartbeats 1000000 in

theorem mob_ht {W : ℕ} (e : IED) (hok : IEOk W e) (σ1 : ℕ → ℤ) (hP : MPre e σ1) :
    SHT W MOB (· = σ1)
      (fun σ => (∀ a, ¬ MX e a → σ a = σ1 a) ∧
        ∀ Y < 2 ^ e.d, σ (e.GT + Y) = cnt e.A e.D e.m e.d (bits Y))
      (MOBc e.d) := by
  have h1 := hok.h1; have h2 := hok.h2; have h3 := hok.h3; have h4 := hok.h4; have h5 := hok.h5
  have hW := hok.hW
  have hdd : 2 ^ e.d ≤ (2 ^ e.d) ^ (e.m + 1) := Nat.le_self_pow (by omega) _
  have hdlt := Nat.lt_two_pow_self (n := e.d)
  let InvO : ℕ → (ℕ → ℤ) → Prop := fun i σ => (∀ a, ¬ MX e a → σ a = σ1 a) ∧
    σ 69 = ((2 ^ i : ℕ) : ℤ) ∧ ∀ Y < 2 ^ e.d, σ (e.GT + Y) = cnt e.A e.D e.m i (bits Y)
  have hloop : SHT W (St.forL 67 (.v 40) MOUT) (InvO 0) (fun σ => InvO e.d σ ∧ σ 67 = e.d)
      (forCost e.d 1 (forCost (2 ^ e.d) 1 MBc + 4)) := by
    apply SHT.forL e.d InvO (by norm_num) (by simp [Ex.depth]) (by omega)
      (fun σ hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold MX at ha; omega)]; exact hσ.1 a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        fun X hX => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2 X hX⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact (hP.regs hok hσ.1).1.r40⟩)
      (fun j σ z hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold MX at ha; omega)]; exact hσ.1 a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        fun X hX => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2 X hX⟩)
    intro i hi
    have hv1 : 2 ^ (i + 1) ≤ 2 ^ e.d := Nat.pow_le_pow_right (by norm_num) (by omega)
    let InvI : ℕ → (ℕ → ℤ) → Prop := fun y σ => (∀ a, ¬ MX e a → σ a = σ1 a) ∧ σ 67 = i ∧
      σ 69 = ((2 ^ i : ℕ) : ℤ) ∧ ∀ Y < 2 ^ e.d, σ (e.GT + Y) = if Y < y then cnt e.A e.D e.m (i + 1) (bits Y)
        else cnt e.A e.D e.m i (bits Y)
    have hin : SHT W (St.forL 68 (.v 61) MBODY) (fun σ => InvO i σ ∧ σ 67 = i)
        (fun σ => InvI (2 ^ e.d) σ ∧ σ 68 = 2 ^ e.d) (forCost (2 ^ e.d) 1 MBc) := by
      apply SHT.forL (2 ^ e.d) InvI (by norm_num) (by simp [Ex.depth]) (by omega)
        (fun σ hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold MX at ha; omega)]; exact hσ.1.1 a ha,
          by rw [Function.update_of_ne (by norm_num)]; exact hσ.2,
          by rw [Function.update_of_ne (by norm_num)]; exact hσ.1.2.1,
          fun X hX => by
            rw [Function.update_of_ne (by omega), if_neg (Nat.not_lt_zero _)]
            exact hσ.1.2.2 X hX⟩)
        (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact (hP.regs hok hσ.1).2⟩)
        (fun j σ z hσ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold MX at ha; omega)]; exact hσ.1 a ha,
          by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
          by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2.1,
          fun X hX => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2.2 X hX⟩)
      intro y hy
      exact mbody_ht e hok σ1 hP i y hi hy
    refine ((hin.seq (SHT.asg (i := 69) (e := .mul (.c 2) (.v 69))
      (Q := fun σ => InvO (i + 1) σ ∧ σ 67 = i) (by simp [Ex.depth]) ?_)).mono
      (fun σ h => h) (fun σ h => h) (by simp only [Ex.size]; omega))
    rintro σ ⟨⟨hfr, h67, h69, htab⟩, h68⟩
    have hv2 : (2 : ℤ) * ((2 ^ i : ℕ) : ℤ) = ((2 ^ (i + 1) : ℕ) : ℤ) := by push_cast; ring
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · simp only [Ex.ok, Ex.eval, h69, hv2]
      refine ⟨?_, by norm_num, ?_⟩
      · show (2:ℤ).natAbs < 2 ^ W; simp; omega
      · rw [Int.natAbs_natCast]; omega
    · refine ⟨fun a ha => by rw [Function.update_of_ne (by unfold MX at ha; omega)]; exact hfr a ha,
        by simp only [Ex.eval, h69, hv2, Function.update_self], fun X hX => ?_⟩
      rw [Function.update_of_ne (by omega), htab X hX, if_pos hX]
    · rw [Function.update_of_ne (by norm_num)]; exact h67
  refine ((SHT.asg (i := 69) (e := .c 1) (Q := InvO 0) (by simp [Ex.depth]) ?_).seq hloop).mono
    (fun σ h => h) (fun σ h => ⟨h.1.1, h.1.2.2⟩) (by unfold MOBc; simp only [Ex.size]; omega)
  rintro σ rfl
  refine ⟨by norm_num, by simp only [Ex.ok, Int.natAbs_one]; omega, fun a ha => ?_, by simp [Ex.eval], fun Y hY => ?_⟩
  · rw [Function.update_of_ne (by unfold MX at ha; omega)]
  · rw [Function.update_of_ne (by omega), hP.hg Y hY, cnt_zero_gpr]

def IECORE : St := .seq INDP (.seq GTAB MOB)

def CX (e : IED) (a : ℕ) : Prop := (50 ≤ a ∧ a ≤ 70) ∨ (e.IT ≤ a ∧ a < e.GT + 2 ^ e.d)

noncomputable def COREc (d m : ℕ) : ℕ := INDc d + (GTc d m + MOBc d)

theorem core_ht {W : ℕ} (e : IED) (hok : IEOk W e) (σ0 : ℕ → ℤ) (hM : IEM e σ0) :
    SHT W IECORE (· = σ0)
      (fun σ => (∀ a, ¬ CX e a → σ a = σ0 a) ∧
        ∀ Y < 2 ^ e.d, σ (e.GT + Y) = cnt e.A e.D e.m e.d (bits Y))
      (COREc e.d e.m) := by
  have h1 := hok.h1; have h2 := hok.h2; have h3 := hok.h3; have h4 := hok.h4
  apply SHT.seq (ind_ht e hok σ0 hM)
  apply SHT_of_forall
  rintro σ1 ⟨hf1, h61, hit⟩
  have hM1 := hM.transfer (fun a ha => hf1 a (by unfold IX; omega)) hok
  apply SHT.seq (gtab_ht e hok σ1 ⟨hM1, h61, hit⟩)
  apply SHT_of_forall
  rintro σ2 ⟨hf2, hg⟩
  have hP2 := (GPre.transfer hok ⟨hM1, h61, hit⟩ hf2)
  refine (mob_ht e hok σ2 ⟨hP2.hM, hP2.h61, hg⟩).mono (fun _ h => h) ?_ le_rfl
  rintro σ ⟨hf3, hc⟩
  refine ⟨fun a ha => ?_, hc⟩
  unfold CX at ha
  rw [hf3 a (by unfold MX; omega), hf2 a (by unfold GX; omega), hf1 a (by unfold IX; omega)]

theorem colorable_iff_core (e : IED) (Y : ℕ) (hY : Y < 2 ^ e.d) :
    Colorable e.A e.D e.m (bits Y) ↔ 0 < cnt e.A e.D e.m e.d (bits Y) :=
  colorable_iff_cnt _ _ _ _ _ (fun u hu => mem_range.mp (bits_subset_range hY hu))

end KColoringFaster.IE
end

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE CongruencyTU KColoringFaster.RAM

variable (I : TwoBlockInstance)

noncomputable def xL : ℕ := (encTwoBlock I).length
noncomputable def iB : ℕ := inBase (xL I)

structure Env (σ : ℕ → ℤ) : Prop where
  h17 : σ 17 = iB I
  hin : ∀ j < xL I, σ (iB I + j) = (encTwoBlock I).getD j 0
  h20 : σ 20 = I.n
  h21 : σ 21 = np I

def EnvC (a : ℕ) : Prop := a = 17 ∨ a = 20 ∨ a = 21 ∨ (iB I ≤ a ∧ a < iB I + xL I)

theorem Env.transfer {σ σ' : ℕ → ℤ} (h : Env I σ) (hf : ∀ a, EnvC I a → σ' a = σ a) : Env I σ' :=
  ⟨by rw [hf 17 (Or.inl rfl)]; exact h.h17,
   fun j hj => by rw [hf _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))]; exact h.hin j hj,
   by rw [hf 20 (Or.inr (Or.inl rfl))]; exact h.h20,
   by rw [hf 21 (Or.inr (Or.inr (Or.inl rfl)))]; exact h.h21⟩

theorem offK_mono {k k' : ℕ} (h : k ≤ k') : offK I k ≤ offK I k' := by
  unfold offK
  have := Finset.sum_le_sum_of_subset (f := fun k => 3 + szK I k) (range_subset_range.mpr h)
  omega

theorem xL_eq : xL I = offK I (np I) := encTwoBlock_length I

theorem xL_ge : 2 + I.n * I.n ≤ xL I := by
  rw [xL_eq]; have := offK_mono I (Nat.zero_le (np I)); simp [offK] at this ⊢; try omega

theorem blk_lt {k : ℕ} (hk : k < np I) : offK I k + 3 + szK I k ≤ xL I := by
  rw [xL_eq, ← offK_succ]; exact offK_mono I hk

theorem iB_ge : 96 ≤ iB I := by
  have := xL_ge I; unfold iB inBase; omega

theorem elK_mem {k t : ℕ} (ht : t < szK I k) : elK I k t ∈ VK I k := by
  have ht' : t < ((VK I k).sort (· ≤ ·)).length := by simpa [szK] using ht
  unfold elK; rw [List.getD_eq_getElem _ _ ht']
  exact (Finset.mem_sort _).mp (List.getElem_mem ht')

theorem VK_image (k : ℕ) : VK I k = (range (szK I k)).image (elK I k) := by
  ext v
  constructor
  · intro hv
    have : v ∈ (VK I k).sort (· ≤ ·) := (Finset.mem_sort _).mpr hv
    obtain ⟨t, ht, e⟩ := List.mem_iff_getElem.mp this
    refine mem_image.mpr ⟨t, mem_range.mpr (by simpa [szK] using ht), ?_⟩
    unfold elK; rw [List.getD_eq_getElem _ _ ht, e]
  · intro hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    exact elK_mem I (mem_range.mp ht)

theorem elK_lt {k t : ℕ} (ht : t < szK I k) : elK I k t < I.n :=
  mem_range.mp (VK_sub I k (elK_mem I ht))

theorem szK_le (k : ℕ) : szK I k ≤ I.n := by
  have := card_le_card (VK_sub I k); simpa [szK] using this

def markSet (fl k : ℕ) : Finset ℕ := ((range k).filter fun k' => flK I k' = fl).biUnion (VK I)

theorem markSet_succ (fl k : ℕ) :
    markSet I fl (k + 1) = if flK I k = fl then markSet I fl k ∪ VK I k else markSet I fl k := by
  unfold markSet
  rw [range_add_one, filter_insert]
  split_ifs <;> simp [biUnion_insert, union_comm]

theorem markSet_np (fl : ℕ) : markSet I fl (np I) = SD I fl := rfl

def MEL : St := .wr (.add (.v 25) (.rd (.add (.add (.add (.v 17) (.v 28)) (.c 3)) (.v 32)))) (.c 1)
def MBLK : St := .seq (.seq (.asg 30 (.rd (.add (.add (.v 17) (.v 28)) (.c 1))))
  (.asg 31 (.rd (.add (.add (.v 17) (.v 28)) (.c 2)))))
    (.seq (St.ifEq (.v 30) (.v 24) (St.forL 32 (.v 31) MEL) .skip)
      (.asg 28 (.add (.add (.v 28) (.c 3)) (.v 31))))
def MARK : St := .seq (.asg 28 (.add (.c 2) (.mul (.v 20) (.v 20)))) (St.forL 29 (.v 21) MBLK)

def MKX (IN : ℕ) (a : ℕ) : Prop := (28 ≤ a ∧ a ≤ 32) ∨ (IN ≤ a ∧ a < IN + I.n)

theorem nab {z : ℤ} {N : ℕ} (h0 : 0 ≤ z) (h : z < (N : ℤ)) : z.natAbs < N := by
  have := Int.natAbs_of_nonneg h0; omega

theorem MKX_env {IN : ℕ} (hIN : iB I + xL I ≤ IN) {a : ℕ} (h : EnvC I a) : ¬ MKX I IN a := by
  have := iB_ge I
  unfold EnvC at h; unfold MKX; omega

def MI (σ0 : ℕ → ℤ) (fl IN k t : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, ¬ MKX I IN a → σ a = σ0 a) ∧ σ 28 = offK I k ∧ σ 29 = k ∧ σ 30 = flK I k ∧ σ 31 = szK I k ∧
    ∀ v < I.n, σ (IN + v) = if v ∈ markSet I fl k ∨ ∃ t' < t, elK I k t' = v then 1 else 0

set_option maxHeartbeats 1000000 in
theorem mel_ht {W : ℕ} (σ0 : ℕ → ℤ) (hE : Env I σ0) (fl IN : ℕ) (h25 : σ0 25 = IN)
    (hIN : iB I + xL I ≤ IN) (hR : IN + I.n + 8 < 2 ^ W) (k t : ℕ) (hk : k < np I) (ht : t < szK I k) :
    SHT W MEL (fun σ => MI I σ0 fl IN k t σ ∧ σ 32 = t) (fun σ => MI I σ0 fl IN k (t + 1) σ ∧ σ 32 = t)
      MEL.cost := by
  apply SHT.of_wp (by simp [MEL, St.dok, Ex.depth]) _ le_rfl
  rintro σ ⟨⟨hfr, h28, h29, h30, h31, hm⟩, h32⟩
  have hE' := hE.transfer I (fun a ha => hfr a (MKX_env I hIN ha))
  have hb := blk_lt I hk
  have hel := elK_lt I ht
  have h25' : σ 25 = IN := by rw [hfr 25 (by unfold MKX; have := iB_ge I; omega)]; exact h25
  have ea : ((iB I : ℤ) + (offK I k : ℤ) + 3 + (t : ℤ)).toNat = iB I + (offK I k + 3 + t) := by omega
  have hv : σ (iB I + (offK I k + 3 + t)) = elK I k t := by
    rw [hE'.hin _ (by omega), tb_el I k t hk ht]
  have eb : ((IN : ℤ) + (elK I k t : ℤ)).toNat = IN + elK I k t := by omega
  have hiB := iB_ge I
  have hRz : ((IN + I.n + 8 : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast hR
  push_cast at hRz
  simp only [MEL, wp, Ex.ok, Ex.eval, hE'.h17, h28, h32, h25', ea, hv, eb]
  refine ⟨⟨by norm_num, ⟨⟨⟨⟨by norm_num, by norm_num, nab (by omega) (by push_cast; omega)⟩, by norm_num <;> omega,
    nab (by omega) (by push_cast; omega)⟩, by norm_num, nab (by omega) (by push_cast; omega)⟩, by omega⟩,
    nab (by omega) (by push_cast; omega)⟩, by simp only [Int.natAbs_one]; omega, by omega, ?_⟩
  · refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_, ?_, fun v hv' => ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by unfold MKX at ha; omega)]; exact hfr a ha
    · rw [Function.update_of_ne (by omega)]; exact h28
    · rw [Function.update_of_ne (by omega)]; exact h29
    · rw [Function.update_of_ne (by omega)]; exact h30
    · rw [Function.update_of_ne (by omega)]; exact h31
    · by_cases hve : v = elK I k t
      · subst hve; rw [Function.update_self, if_pos (Or.inr ⟨t, by omega, rfl⟩)]
      · rw [Function.update_of_ne (by omega), hm v hv']
        congr 1
        apply propext
        constructor
        · rintro (h | ⟨t', ht', e⟩)
          · exact Or.inl h
          · exact Or.inr ⟨t', by omega, e⟩
        · rintro (h | ⟨t', ht', e⟩)
          · exact Or.inl h
          · refine Or.inr ⟨t', ?_, e⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h' | h'
            · exact h'
            · subst h'; exact absurd e.symm hve
    · rw [Function.update_of_ne (by omega)]; exact h32

def MK (σ0 : ℕ → ℤ) (fl IN k : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, ¬ MKX I IN a → σ a = σ0 a) ∧ σ 28 = offK I k ∧
    ∀ v < I.n, σ (IN + v) = if v ∈ markSet I fl k then 1 else 0

noncomputable def MBLKc (n : ℕ) : ℕ := 14 + ((1 + 1 + ((1 + 1 + (forCost n 1 MEL.cost + 0 + 2)) + 0 + 2)) + 6)

set_option maxHeartbeats 1000000 in
theorem mblk_ht {W : ℕ} (σ0 : ℕ → ℤ) (hE : Env I σ0) (fl IN : ℕ) (h24 : σ0 24 = fl) (h25 : σ0 25 = IN)
    (hIN : iB I + xL I ≤ IN) (hR : IN + I.n + 8 < 2 ^ W) (k : ℕ) (hk : k < np I) :
    SHT W MBLK (fun σ => MK I σ0 fl IN k σ ∧ σ 29 = k) (fun σ => MK I σ0 fl IN (k + 1) σ ∧ σ 29 = k)
      (MBLKc I.n) := by
  have hb := blk_lt I hk
  have hiB := iB_ge I
  have hRz : ((IN + I.n + 8 : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast hR
  push_cast at hRz
  have hsz := szK_le I k

  have s12 : SHT W (.seq (.asg 30 (.rd (.add (.add (.v 17) (.v 28)) (.c 1))))
      (.asg 31 (.rd (.add (.add (.v 17) (.v 28)) (.c 2)))))
      (fun σ => MK I σ0 fl IN k σ ∧ σ 29 = k) (fun σ => MI I σ0 fl IN k 0 σ) 14 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hfr, h28, hm⟩, h29⟩
    have hE' := hE.transfer I (fun a ha => hfr a (MKX_env I hIN ha))
    have e1 : ((iB I : ℤ) + (offK I k : ℤ) + 1).toNat = iB I + (offK I k + 1) := by omega
    have e2 : ((iB I : ℤ) + (offK I k : ℤ) + 2).toNat = iB I + (offK I k + 2) := by omega
    have v1 : σ (iB I + (offK I k + 1)) = flK I k := by rw [hE'.hin _ (by omega), tb_fl I k hk]
    have v2 : Function.update σ 30 (flK I k : ℤ) (iB I + (offK I k + 2)) = szK I k := by
      rw [Function.update_of_ne (by omega), hE'.hin _ (by omega), tb_sz I k hk]
    simp only [wp, Ex.ok, Ex.eval, hE'.h17, h28, e1, v1, Function.update_of_ne (show (17 : ℕ) ≠ 30 by norm_num),
      Function.update_of_ne (show (28 : ℕ) ≠ 30 by norm_num), e2, v2]
    refine ⟨by norm_num, ⟨⟨⟨by norm_num, by norm_num, nab (by omega) (by push_cast; omega)⟩, nab (by norm_num) (by push_cast; omega),
      nab (by omega) (by push_cast; omega)⟩, by omega⟩, by norm_num,
      ⟨⟨⟨by norm_num, by norm_num, nab (by omega) (by push_cast; omega)⟩, nab (by norm_num) (by push_cast; omega),
      nab (by omega) (by push_cast; omega)⟩, by omega⟩, fun a ha => ?_, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
    · rw [Function.update_of_ne (by unfold MKX at ha; omega), Function.update_of_ne (by unfold MKX at ha; omega)]
      exact hfr a ha
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h28
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h29
    · rw [Function.update_of_ne (by norm_num), Function.update_self]
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm v hv]
      congr 1; apply propext; constructor
      · exact fun h => Or.inl h
      · rintro (h | ⟨t', ht', _⟩)
        · exact h
        · omega

  have s3 : SHT W (St.ifEq (.v 30) (.v 24) (St.forL 32 (.v 31) MEL) .skip)
      (fun σ => MI I σ0 fl IN k 0 σ)
      (fun σ => (∀ a, ¬ MKX I IN a → σ a = σ0 a) ∧ σ 28 = offK I k ∧ σ 29 = k ∧ σ 31 = szK I k ∧
        ∀ v < I.n, σ (IN + v) = if v ∈ markSet I fl (k + 1) then 1 else 0)
      (1 + 1 + ((1 + 1 + (forCost I.n 1 MEL.cost + 0 + 2)) + 0 + 2)) := by
    apply SHT.ifEq (T1 := forCost I.n 1 MEL.cost) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
    · have hl := SHT.forL (W := W) (i := 32) (hi := .v 31) (body := MEL)
        (P := fun σ => MI I σ0 fl IN k 0 σ ∧ Ex.eval σ (.v 30) = Ex.eval σ (.v 24))
        (szK I k) (fun t σ => MI I σ0 fl IN k t σ) (by norm_num) (by simp [Ex.depth]) (by omega)
        (fun σ ⟨⟨hfr, h28, h29, h30, h31, hm⟩, _⟩ => ⟨fun a ha => by
            rw [Function.update_of_ne (by unfold MKX at ha; omega)]; exact hfr a ha,
          by rw [Function.update_of_ne (by norm_num)]; exact h28,
          by rw [Function.update_of_ne (by norm_num)]; exact h29,
          by rw [Function.update_of_ne (by norm_num)]; exact h30,
          by rw [Function.update_of_ne (by norm_num)]; exact h31,
          fun v hv => by rw [Function.update_of_ne (by omega)]; exact hm v hv⟩)
        (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact hσ.2.2.2.2.1⟩)
        (fun j σ z ⟨hfr, h28, h29, h30, h31, hm⟩ => ⟨fun a ha => by
            rw [Function.update_of_ne (by unfold MKX at ha; omega)]; exact hfr a ha,
          by rw [Function.update_of_ne (by norm_num)]; exact h28,
          by rw [Function.update_of_ne (by norm_num)]; exact h29,
          by rw [Function.update_of_ne (by norm_num)]; exact h30,
          by rw [Function.update_of_ne (by norm_num)]; exact h31,
          fun v hv => by rw [Function.update_of_ne (by omega)]; exact hm v hv⟩)
        (fun t ht => mel_ht I σ0 hE fl IN h25 hIN hR k t hk ht)
      intro σ1 hσ1
      have hfl : flK I k = fl := by
        obtain ⟨⟨hfr, -, -, h30, -, -⟩, he⟩ := hσ1
        simp only [Ex.eval, h30, hfr 24 (by unfold MKX; have := iB_ge I; omega), h24] at he
        exact_mod_cast he
      refine (hl.mono (fun σ h => h) ?_ (forCost_monoN hsz)) σ1 hσ1
      rintro σ ⟨⟨hfr, h28, h29, h30, h31, hm⟩, -⟩
      refine ⟨hfr, h28, h29, h31, fun v hv => ?_⟩
      rw [hm v hv, markSet_succ, if_pos hfl]
      congr 1; apply propext
      rw [mem_union, VK_image I k, mem_image]
      simp only [mem_range]
    · intro σ1 hσ1
      have hfl : flK I k ≠ fl := by
        obtain ⟨⟨hfr, -, -, h30, -, -⟩, he⟩ := hσ1
        simp only [Ex.eval, h30, hfr 24 (by unfold MKX; have := iB_ge I; omega), h24] at he
        exact_mod_cast he
      refine ((SHT.skip (W := W) (fun σ => MI I σ0 fl IN k 0 σ ∧ Ex.eval σ (.v 30) ≠ Ex.eval σ (.v 24))).mono
        (fun σ h => h) ?_ le_rfl) σ1 hσ1
      rintro σ ⟨⟨hfr, h28, h29, h30, h31, hm⟩, -⟩
      refine ⟨hfr, h28, h29, h31, fun v hv => ?_⟩
      rw [hm v hv, markSet_succ, if_neg hfl]
      congr 1; apply propext
      constructor
      · rintro (h | ⟨t', ht', _⟩)
        · exact h
        · omega
      · exact fun h => Or.inl h

  have s4 : SHT W (.asg 28 (.add (.add (.v 28) (.c 3)) (.v 31)))
      (fun σ => (∀ a, ¬ MKX I IN a → σ a = σ0 a) ∧ σ 28 = offK I k ∧ σ 29 = k ∧ σ 31 = szK I k ∧
        ∀ v < I.n, σ (IN + v) = if v ∈ markSet I fl (k + 1) then 1 else 0)
      (fun σ => MK I σ0 fl IN (k + 1) σ ∧ σ 29 = k) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hfr, h28, h29, h31, hm⟩
    have hsucc := offK_succ I k
    have hl1 : offK I (k + 1) ≤ xL I := by rw [xL_eq]; exact offK_mono I hk
    refine ⟨by norm_num, ?_, ?_⟩
    · simp only [Ex.ok, Ex.eval, h28, h31]
      refine ⟨⟨by norm_num, nab (by norm_num) (by push_cast; omega), nab (by omega) (by push_cast; omega)⟩,
        by norm_num, nab (by omega) (by push_cast; omega)⟩
    · simp only [Ex.eval, h28, h31]
      refine ⟨⟨fun a ha => ?_, ?_, fun v hv => ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by unfold MKX at ha; omega)]; exact hfr a ha
      · rw [Function.update_self, hsucc]; push_cast; ring
      · rw [Function.update_of_ne (by omega)]; exact hm v hv
      · rw [Function.update_of_ne (by norm_num)]; exact h29
  have := SHT.seq s12 (SHT.seq s3 s4)
  refine this.mono (fun σ h => ?_) (fun σ h => h) (by unfold MBLKc; omega)
  exact h

theorem np_le : np I ≤ xL I := by
  rw [xL_eq]; unfold offK
  have : ∑ k' ∈ range (np I), (3 + szK I k') ≥ ∑ _k' ∈ range (np I), 1 :=
    Finset.sum_le_sum (fun _ _ => by omega)
  simp at this; omega

noncomputable def MARKc (n m : ℕ) : ℕ := 6 + forCost m 1 (MBLKc n)

set_option maxHeartbeats 1000000 in

theorem mark_ht {W : ℕ} (σ0 : ℕ → ℤ) (hE : Env I σ0) (fl IN : ℕ) (h24 : σ0 24 = fl) (h25 : σ0 25 = IN)
    (hIN : iB I + xL I ≤ IN) (hR : IN + I.n + 8 < 2 ^ W) (hz : ∀ v < I.n, σ0 (IN + v) = 0) :
    SHT W MARK (· = σ0)
      (fun σ => (∀ a, ¬ MKX I IN a → σ a = σ0 a) ∧ ∀ v < I.n, σ (IN + v) = if v ∈ SD I fl then 1 else 0)
      (MARKc I.n (np I)) := by
  have hiB := iB_ge I
  have hxl := xL_ge I
  have hnp := np_le I
  have hRz : ((IN + I.n + 8 : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast hR
  push_cast at hRz
  refine (SHT.seq (SHT.asg (i := 28) (e := .add (.c 2) (.mul (.v 20) (.v 20))) (Q := MK I σ0 fl IN 0)
    (by simp [Ex.depth]) ?_) (SHT.forL (np I) (MK I σ0 fl IN) (by norm_num) (by simp [Ex.depth]) (by omega)
      (fun σ ⟨hfr, h28, hm⟩ => ⟨fun a ha => by
          rw [Function.update_of_ne (by unfold MKX at ha; omega)]; exact hfr a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact h28,
        fun v hv => by rw [Function.update_of_ne (by omega)]; exact hm v hv⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by
        simp only [Ex.eval]; exact (hE.transfer I (fun a ha => hσ.1 a (MKX_env I hIN ha))).h21⟩)
      (fun j σ z ⟨hfr, h28, hm⟩ => ⟨fun a ha => by
          rw [Function.update_of_ne (by unfold MKX at ha; omega)]; exact hfr a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact h28,
        fun v hv => by rw [Function.update_of_ne (by omega)]; exact hm v hv⟩)
      (fun k hk => mblk_ht I σ0 hE fl IN h24 h25 hIN hR k hk))).mono (fun σ h => h)
    (fun σ h => ⟨h.1.1, fun v hv => by rw [h.1.2.2 v hv, markSet_np]⟩) (by unfold MARKc; simp only [Ex.size]; omega)
  rintro σ rfl
  have hnn : I.n * I.n < 2 ^ W := by omega
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [Ex.ok, Ex.eval, hE.h20]
    refine ⟨nab (by norm_num) (by push_cast; omega), ⟨by norm_num, by norm_num, ?_⟩, ?_⟩
    · rw [← Nat.cast_mul, Int.natAbs_natCast]; exact hnn
    · rw [← Nat.cast_mul]; exact nab (by positivity) (by push_cast; omega)
  · refine ⟨fun a ha => by rw [Function.update_of_ne (by unfold MKX at ha; omega)], ?_, fun v hv => ?_⟩
    · simp only [Function.update_self, Ex.eval, hE.h20, offK]; simp
    · rw [Function.update_of_ne (by omega), hz v hv]; simp [markSet]

end KColoringFaster.TB
end

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE CongruencyTU KColoringFaster.RAM

variable (I : TwoBlockInstance)

def SADD : St := .seq (.wr (.add (.v 27) (.v 40)) (.v 33)) (.seq (.wr (.add (.v 26) (.v 33)) (.v 34))
  (.seq (.asg 40 (.add (.v 40) (.c 1))) (.asg 34 (.mul (.c 2) (.v 34)))))
def SBODY : St := St.ifLe (.c 1) (.rd (.add (.v 25) (.v 33))) SADD
def SCAN : St := .seq (.seq (.asg 40 (.c 0)) (.asg 34 (.c 1))) (St.forL 33 (.v 20) SBODY)

def SX (PW LB : ℕ) (a : ℕ) : Prop :=
  a = 33 ∨ a = 34 ∨ a = 40 ∨ (PW ≤ a ∧ a < PW + I.n) ∨ (LB ≤ a ∧ a < LB + I.n)

def SI (σ0 : ℕ → ℤ) (S : Finset ℕ) (PW LB v : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, ¬ SX I PW LB a → σ a = σ0 a) ∧ σ 40 = posIn S v ∧ σ 34 = ((2 ^ posIn S v : ℕ) : ℤ) ∧
    (∀ u < I.n, σ (PW + u) = if u ∈ S ∧ u < v then ((2 ^ posIn S u : ℕ) : ℤ) else 0) ∧
    ∀ i < I.n, σ (LB + i) = if i < posIn S v then (atIn S i : ℤ) else 0

theorem posIn_le (S : Finset ℕ) (v : ℕ) (hS : S ⊆ range I.n) : posIn S v ≤ I.n := by
  unfold posIn
  calc (S.filter (· < v)).card ≤ S.card := card_filter_le _ _
    _ ≤ (range I.n).card := card_le_card hS
    _ = I.n := card_range _

noncomputable def SBc : ℕ := 1 + 4 + (SADD.cost + 0 + 2)

set_option maxHeartbeats 2000000 in
theorem sbody_ht {W : ℕ} (σ0 : ℕ → ℤ) (S : Finset ℕ) (hS : S ⊆ range I.n) (IN PW LB : ℕ)
    (h25 : σ0 25 = IN) (h26 : σ0 26 = PW) (h27 : σ0 27 = LB) (hin : ∀ u < I.n, σ0 (IN + u) = if u ∈ S then 1 else 0)
    (hd : IN + I.n ≤ PW) (hd2 : PW + I.n ≤ LB) (hlow : 100 ≤ IN)
    (hR : LB + I.n + 2 ^ (I.n + 1) + 8 < 2 ^ W) (v : ℕ) (hv : v < I.n) :
    SHT W SBODY (fun σ => SI I σ0 S PW LB v σ ∧ σ 33 = v) (fun σ => SI I σ0 S PW LB (v + 1) σ ∧ σ 33 = v) SBc := by
  have hps := posIn_succ S v
  have hpl := posIn_le I S v hS
  have hpw : 2 ^ posIn S v ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) hpl
  have hpn : 2 ^ (I.n + 1) = 2 * 2 ^ I.n := by ring
  apply SHT.ifLe (T := SADD.cost) (by simp [Ex.depth]) (by simp [Ex.depth])
  · rintro σ ⟨⟨hfr, -, -, -, -⟩, h33⟩
    have h25' : σ 25 = IN := by rw [hfr 25 (by unfold SX; omega), h25]
    refine ⟨show Int.natAbs 1 < 2 ^ W by rw [Int.natAbs_one]; omega, ⟨(by norm_num : 16 ≤ 25), (by norm_num : 16 ≤ 33), ?_⟩, ?_⟩
    · show (σ 25 + σ 33).natAbs < 2 ^ W
      rw [h25', h33]; omega
    · show 16 ≤ σ 25 + σ 33
      rw [h25', h33]; omega
  · apply SHT.of_wp (by simp [SADD, St.dok, Ex.depth]) _ le_rfl
    rintro σ ⟨⟨⟨hfr, h40, h34, hpwa, hlb⟩, h33⟩, hle⟩
    have h25' : σ 25 = IN := by rw [hfr 25 (by unfold SX; omega), h25]
    have hvS : v ∈ S := by
      simp only [Ex.eval, h25', h33] at hle
      rw [show ((IN : ℤ) + (v : ℤ)).toNat = IN + v by omega, hfr _ (by unfold SX; omega), hin v hv] at hle
      by_contra hc; rw [if_neg hc] at hle; norm_num at hle
    rw [if_pos hvS] at hps
    have hpv : posIn S v < I.n := by have := posIn_lt hvS; have := card_le_card hS; simp at this; omega
    have h26' : σ 26 = PW := by rw [hfr 26 (by unfold SX; omega), h26]
    have h27' : σ 27 = LB := by rw [hfr 27 (by unfold SX; omega), h27]
    have hpv1 : 2 ^ posIn S v < 2 ^ I.n := Nat.pow_lt_pow_right (by norm_num) hpv
    have e1 : ((LB : ℤ) + (posIn S v : ℤ)).toNat = LB + posIn S v := by omega
    have e2 : ((PW : ℤ) + (v : ℤ)).toNat = PW + v := by omega
    simp only [SADD, wp, Ex.ok, Ex.eval, h40, h33, h27', e1, Function.update_of_ne (show (26 : ℕ) ≠ LB + posIn S v by omega),
      Function.update_of_ne (show (33 : ℕ) ≠ LB + posIn S v by omega), Function.update_of_ne (show (34 : ℕ) ≠ LB + posIn S v by omega),
      Function.update_of_ne (show (40 : ℕ) ≠ LB + posIn S v by omega), h26', e2,
      Function.update_of_ne (show (34 : ℕ) ≠ PW + v by omega), Function.update_of_ne (show (40 : ℕ) ≠ PW + v by omega),
      Function.update_self, Function.update_of_ne (show (34 : ℕ) ≠ 40 by omega), Function.update_of_ne (show (40 : ℕ) ≠ 34 by omega), h34]
    generalize hP : 2 ^ posIn S v = P at hpv1 ⊢
    generalize hQ : 2 ^ I.n = Q at hpv1 hpn
    generalize hWW : 2 ^ W = WW at hR ⊢
    repeat' apply And.intro
    all_goals (try (first | omega | (norm_num; done) | (norm_num; omega)))
    all_goals first
      | (intro a ha
         rw [Function.update_of_ne (by unfold SX at ha; omega), Function.update_of_ne (by unfold SX at ha; omega),
           Function.update_of_ne (by unfold SX at ha; omega), Function.update_of_ne (by unfold SX at ha; omega)]
         exact hfr a ha)
      | (rw [Function.update_of_ne (by norm_num), Function.update_self, hps]; push_cast; ring)
      | (rw [Function.update_self, hps, pow_succ, hP]; push_cast; ring)
      | (rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h33)
      | (intro u hu
         by_cases huv : u = v
         · subst huv
           rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self,
             if_pos ⟨hvS, by omega⟩, hP]
         · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), hpwa u hu]
           congr 1; apply propext; constructor
           · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
           · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
      | (intro i hi
         by_cases hip : i = posIn S v
         · subst hip
           rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_self, if_pos (by omega), atIn_posIn hvS]
         · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
             Function.update_of_ne (by omega), hlb i hi]
           congr 1; apply propext; constructor <;> intro h <;> omega)
  · rintro σ ⟨⟨hfr, h40, h34, hpwa, hlb⟩, h33⟩ hle
    have h25' : σ 25 = IN := by rw [hfr 25 (by unfold SX; omega), h25]
    have hvS : v ∉ S := by
      simp only [Ex.eval, h25', h33] at hle
      rw [show ((IN : ℤ) + (v : ℤ)).toNat = IN + v by omega, hfr _ (by unfold SX; omega), hin v hv] at hle
      intro hc; rw [if_pos hc] at hle; norm_num at hle
    simp only [if_neg hvS, Nat.add_zero] at hps
    refine ⟨⟨hfr, by rw [h40, hps], by rw [h34, hps], fun u hu => ?_, fun i hi => by rw [hlb i hi, hps]⟩, h33⟩
    rw [hpwa u hu]
    by_cases hu' : u = v
    · subst hu'; simp [hvS]
    · congr 1; apply propext; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

noncomputable def SCANc (n : ℕ) : ℕ := 4 + forCost n 1 SBc

set_option maxHeartbeats 1000000 in

theorem scan_ht {W : ℕ} (σ0 : ℕ → ℤ) (hE : Env I σ0) (S : Finset ℕ) (hS : S ⊆ range I.n) (IN PW LB : ℕ)
    (h25 : σ0 25 = IN) (h26 : σ0 26 = PW) (h27 : σ0 27 = LB)
    (hin : ∀ u < I.n, σ0 (IN + u) = if u ∈ S then 1 else 0)
    (hpw0 : ∀ u < I.n, σ0 (PW + u) = 0) (hlb0 : ∀ u < I.n, σ0 (LB + u) = 0)
    (hd : IN + I.n ≤ PW) (hd2 : PW + I.n ≤ LB) (hlow : 100 ≤ IN)
    (hR : LB + I.n + 2 ^ (I.n + 1) + 8 < 2 ^ W) :
    SHT W SCAN (· = σ0)
      (fun σ => (∀ a, ¬ SX I PW LB a → σ a = σ0 a) ∧ σ 40 = S.card ∧ σ 34 = ((2 ^ S.card : ℕ) : ℤ) ∧
        (∀ u < I.n, σ (PW + u) = if u ∈ S then ((2 ^ posIn S u : ℕ) : ℤ) else 0) ∧
        ∀ i < I.n, σ (LB + i) = if i < S.card then (atIn S i : ℤ) else 0)
      (SCANc I.n) := by
  have hpn := posIn_of_subset hS
  have hp0 : posIn S 0 = 0 := by simp [posIn]
  have hnW : I.n + 2 < 2 ^ W := lt_of_le_of_lt (by generalize 2 ^ (I.n + 1) = t; omega : I.n + 2 ≤ LB + I.n + 2 ^ (I.n + 1) + 8) hR
  refine (SHT.seq (Q := fun σ => SI I σ0 S PW LB I.n σ ∧ σ 33 = I.n)
    (SHT.of_wp (s := .seq (.asg 40 (.c 0)) (.asg 34 (.c 1))) (Q := SI I σ0 S PW LB 0) (by simp [St.dok, Ex.depth]) ?_ le_rfl)
    (SHT.forL I.n (SI I σ0 S PW LB) (by norm_num) (by simp [Ex.depth]) hnW
      (fun σ ⟨hfr, h40, h34, hpw, hlb⟩ => ⟨fun a ha => by
          rw [Function.update_of_ne (by unfold SX at ha; omega)]; exact hfr a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact h40,
        by rw [Function.update_of_ne (by norm_num)]; exact h34,
        fun u hu => by rw [Function.update_of_ne (by omega)]; exact hpw u hu,
        fun i hi => by rw [Function.update_of_ne (by omega)]; exact hlb i hi⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by
        simp only [Ex.eval]; rw [hσ.1 20 (by unfold SX; omega)]; exact hE.h20⟩)
      (fun j σ z ⟨hfr, h40, h34, hpw, hlb⟩ => ⟨fun a ha => by
          rw [Function.update_of_ne (by unfold SX at ha; omega)]; exact hfr a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact h40,
        by rw [Function.update_of_ne (by norm_num)]; exact h34,
        fun u hu => by rw [Function.update_of_ne (by omega)]; exact hpw u hu,
        fun i hi => by rw [Function.update_of_ne (by omega)]; exact hlb i hi⟩)
      (fun v hv => sbody_ht I σ0 S hS IN PW LB h25 h26 h27 hin hd hd2 hlow hR v hv))).mono (fun σ h => h)
    ?_ (by unfold SCANc; simp [St.cost, Ex.size])
  · rintro σ rfl
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by norm_num, show Int.natAbs 0 < 2 ^ W by simp only [Int.natAbs_zero]; omega, by norm_num,
      show Int.natAbs 1 < 2 ^ W by simp only [Int.natAbs_one]; omega, fun a ha => ?_, ?_, ?_, fun u hu => ?_, fun i hi => ?_⟩
    · rw [Function.update_of_ne (by unfold SX at ha; omega), Function.update_of_ne (by unfold SX at ha; omega)]
    · rw [Function.update_of_ne (by norm_num), Function.update_self, hp0]; rfl
    · rw [Function.update_self, hp0]; rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hpw0 u hu]; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hlb0 i hi, hp0]; simp
  · rintro σ ⟨⟨hfr, h40, h34, hpw, hlb⟩, -⟩
    refine ⟨hfr, by rw [h40, hpn], by rw [h34, hpn], fun u hu => by rw [hpw u hu]; simp [hu], fun i hi => by rw [hlb i hi, hpn]⟩

end KColoringFaster.TB
end

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE CongruencyTU KColoringFaster.RAM

variable (I : TwoBlockInstance)

def ADJ : Ex := .rd (.add (.add (.add (.v 17) (.c 1)) (.mul (.rd (.add (.v 27) (.v 33))) (.v 20)))
  (.rd (.add (.v 27) (.v 35))))
def NBI : St := .seq (St.ifLe (.c 1) ADJ (.asg 36 (.add (.v 36) (.v 37)))) (.asg 37 (.mul (.c 2) (.v 37)))
def NBO : St := .seq (.seq (.asg 36 (.c 0)) (.asg 37 (.c 1)))
  (.seq (St.forL 35 (.v 40) NBI) (.wr (.add (.v 41) (.v 33)) (.v 36)))
def NBP : St := St.forL 33 (.v 40) NBO

def NX (NB : ℕ) (a : ℕ) : Prop := a = 33 ∨ (35 ≤ a ∧ a ≤ 37) ∨ (NB ≤ a ∧ a < NB + I.n)

noncomputable def nbRow (S : Finset ℕ) (i j : ℕ) : ℕ := mkb (fun j' => decide (adjT I (atIn S i) (atIn S j'))) j

theorem tb_adjT (a b : ℕ) (ha : a < I.n) (hb : b < I.n) :
    (encTwoBlock I).getD (1 + a * I.n + b) 0 = if adjT I a b then 1 else 0 := by
  rw [tb_adj I a b ha hb]
  by_cases h : I.G.Adj ⟨a, ha⟩ ⟨b, hb⟩
  · rw [if_pos h, if_pos ⟨ha, hb, h⟩]
  · rw [if_neg h, if_neg]; rintro ⟨_, _, h'⟩; exact h h'

theorem atIn_lt {S : Finset ℕ} (hS : S ⊆ range I.n) {i : ℕ} (hi : i < S.card) : atIn S i < I.n :=
  mem_range.mp (hS (atIn_spec hi).1)

theorem card_le_n {S : Finset ℕ} (hS : S ⊆ range I.n) : S.card ≤ I.n := by
  have := card_le_card hS; simpa using this

structure NPre (W : ℕ) (σ0 : ℕ → ℤ) (S : Finset ℕ) (LB NB : ℕ) : Prop where
  hE : Env I σ0
  h27 : σ0 27 = LB
  h40 : σ0 40 = S.card
  h41 : σ0 41 = NB
  hlb : ∀ i < S.card, σ0 (LB + i) = atIn S i
  hS : S ⊆ range I.n
  hL : iB I + xL I ≤ LB
  hLN : LB + I.n ≤ NB
  hR : NB + I.n + 2 ^ (I.n + 1) + 8 < 2 ^ W

theorem NPre.regs {W : ℕ} {σ0 σ : ℕ → ℤ} {S : Finset ℕ} {LB NB : ℕ} (h : NPre I W σ0 S LB NB)
    (hfr : ∀ a, ¬ NX I NB a → σ a = σ0 a) :
    Env I σ ∧ σ 27 = LB ∧ σ 40 = S.card ∧ σ 41 = NB ∧ ∀ i < S.card, σ (LB + i) = atIn S i := by
  have hiB := iB_ge I
  have hc := card_le_n I h.hS
  have hL := h.hL; have hLN := h.hLN
  refine ⟨h.hE.transfer I (fun a ha => hfr a (by unfold EnvC at ha; unfold NX; omega)),
    by rw [hfr 27 (by unfold NX; omega)]; exact h.h27, by rw [hfr 40 (by unfold NX; omega)]; exact h.h40,
    by rw [hfr 41 (by unfold NX; omega)]; exact h.h41, fun i hi => by
      rw [hfr _ (by unfold NX; omega)]; exact h.hlb i hi⟩

def NI (σ0 : ℕ → ℤ) (S : Finset ℕ) (NB i j : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, ¬ NX I NB a → σ a = σ0 a) ∧ σ 33 = i ∧ σ 36 = nbRow I S i j ∧ σ 37 = ((2 ^ j : ℕ) : ℤ) ∧
    ∀ u < i, σ (NB + u) = nbRow I S u S.card

noncomputable def NBIc : ℕ := 1 + ADJ.size + (4 + 0 + 2) + 4

theorem nbRow_lt (S : Finset ℕ) (i j : ℕ) : nbRow I S i j < 2 ^ j := mkb_lt _ _

set_option maxHeartbeats 2000000 in
theorem nbi_ht {W : ℕ} (σ0 : ℕ → ℤ) (S : Finset ℕ) (LB NB : ℕ) (h : NPre I W σ0 S LB NB) (i j : ℕ)
    (hi : i < S.card) (hj : j < S.card) :
    SHT W NBI (fun σ => NI I σ0 S NB i j σ ∧ σ 35 = j) (fun σ => NI I σ0 S NB i (j + 1) σ ∧ σ 35 = j) NBIc := by
  have hiB := iB_ge I
  have hc := card_le_n I h.hS
  have hL := h.hL; have hLN := h.hLN; have hR := h.hR
  have hxl := xL_ge I
  have ha := atIn_lt I h.hS hi
  have hb := atIn_lt I h.hS hj
  have hab : atIn S i * I.n + atIn S j < I.n * I.n := by
    have := Nat.mul_le_mul_right I.n (show atIn S i + 1 ≤ I.n by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hjn : 2 ^ (j + 1) ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrow := nbRow_lt I S i j
  have hrow1 := nbRow_lt I S i (j + 1)
  have hpn : 2 ^ (I.n + 1) = 2 * 2 ^ I.n := by ring
  have hj2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hrs : nbRow I S i (j + 1) = nbRow I S i j + if adjT I (atIn S i) (atIn S j) then 2 ^ j else 0 := by
    simp [nbRow, mkb]
  generalize hP : 2 ^ j = P at hrow hj2 hrs
  generalize hP1 : 2 ^ (j + 1) = P1 at hjn hrow1 hj2
  generalize hQ : 2 ^ I.n = Q at hjn hpn
  generalize hQ1 : 2 ^ (I.n + 1) = Q1 at hpn hR
  generalize hWW : 2 ^ W = WW at hR

  have hadj : ∀ σ, NI I σ0 S NB i j σ → σ 35 = j →
      ADJ.ok W σ ∧ ADJ.eval σ = if adjT I (atIn S i) (atIn S j) then 1 else 0 := by
    intro σ ⟨hfr, h33, _, _, _⟩ h35
    obtain ⟨hE, h27, -, -, hlb⟩ := h.regs I hfr
    have e1 : ((LB : ℤ) + (i : ℤ)).toNat = LB + i := by omega
    have e2 : ((LB : ℤ) + (j : ℤ)).toNat = LB + j := by omega
    have hv : σ (iB I + (1 + atIn S i * I.n + atIn S j)) = if adjT I (atIn S i) (atIn S j) then 1 else 0 := by
      rw [hE.hin _ (by omega), tb_adjT I _ _ ha hb]
    simp only [ADJ, Ex.ok, Ex.eval, hE.h17, hE.h20, h27, h33, h35, e1, e2, hlb i hi, hlb j hj]
    rw [show (atIn S i : ℤ) * (I.n : ℤ) = ((atIn S i * I.n : ℕ) : ℤ) by push_cast; ring]
    generalize hM : atIn S i * I.n = M at hab
    have e3 : ((iB I : ℤ) + 1 + (M : ℤ) + (atIn S j : ℤ)).toNat = iB I + (1 + M + atIn S j) := by omega
    rw [e3, ← hM, hv, hWW]
    refine ⟨?_, rfl⟩
    repeat' apply And.intro
    all_goals omega
  let R : (ℕ → ℤ) → Prop := fun σ => ((∀ a, ¬ NX I NB a → σ a = σ0 a) ∧ σ 33 = i ∧ σ 36 = nbRow I S i (j + 1) ∧
    σ 37 = (P : ℤ) ∧ ∀ u < i, σ (NB + u) = nbRow I S u S.card) ∧ σ 35 = j
  have s1 : SHT W (St.ifLe (.c 1) ADJ (.asg 36 (.add (.v 36) (.v 37))))
      (fun σ => NI I σ0 S NB i j σ ∧ σ 35 = j) R (1 + ADJ.size + (4 + 0 + 2)) := by
    apply SHT.ifLe (by simp [Ex.depth]) (by simp [ADJ, Ex.depth])
      (fun σ ⟨hn, h35⟩ => ⟨show Int.natAbs 1 < 2 ^ W by rw [Int.natAbs_one, hWW]; omega, (hadj σ hn h35).1⟩)
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨hfr, h33, h36, h37, htab⟩, h35⟩, hle⟩
      have hA : adjT I (atIn S i) (atIn S j) := by
        rw [(hadj σ ⟨hfr, h33, h36, h37, htab⟩ h35).2] at hle
        by_contra hc; rw [if_neg hc] at hle; simp [Ex.eval] at hle
      rw [if_pos hA] at hrs
      rw [hP] at h37
      refine ⟨by norm_num, ⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩
      · simp only [Ex.eval, h36, h37]; rw [hWW]; omega
      · simp only [Ex.eval, h36, h37]
        refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_, fun u hu => ?_⟩, ?_⟩
        · rw [Function.update_of_ne (by unfold NX at ha; omega)]; exact hfr a ha
        · rw [Function.update_of_ne (by norm_num)]; exact h33
        · rw [Function.update_self, hrs]; push_cast; ring
        · rw [Function.update_of_ne (by norm_num)]; exact h37
        · rw [Function.update_of_ne (by omega)]; exact htab u hu
        · rw [Function.update_of_ne (by norm_num)]; exact h35
    · rintro σ ⟨⟨hfr, h33, h36, h37, htab⟩, h35⟩ hle
      have hA : ¬ adjT I (atIn S i) (atIn S j) := by
        rw [(hadj σ ⟨hfr, h33, h36, h37, htab⟩ h35).2] at hle
        intro hc; rw [if_pos hc] at hle; simp [Ex.eval] at hle
      simp only [if_neg hA, Nat.add_zero] at hrs
      rw [hP] at h37
      exact ⟨⟨hfr, h33, by rw [h36, hrs], h37, htab⟩, h35⟩
  have s2 : SHT W (.asg 37 (.mul (.c 2) (.v 37))) R (fun σ => NI I σ0 S NB i (j + 1) σ ∧ σ 35 = j) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hfr, h33, h36, h37, htab⟩, h35⟩
    refine ⟨by norm_num, ⟨show Int.natAbs 2 < 2 ^ W by rw [hWW]; norm_num; omega, by simp [Ex.ok], ?_⟩, ?_⟩
    · simp only [Ex.eval, h37]; rw [hWW]; omega
    · simp only [Ex.eval, h37]
      refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_, fun u hu => ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by unfold NX at ha; omega)]; exact hfr a ha
      · rw [Function.update_of_ne (by norm_num)]; exact h33
      · rw [Function.update_of_ne (by norm_num)]; exact h36
      · rw [Function.update_self, pow_succ, hP]; push_cast; ring
      · rw [Function.update_of_ne (by omega)]; exact htab u hu
      · rw [Function.update_of_ne (by norm_num)]; exact h35
  exact (SHT.seq s1 s2).mono (fun _ h => h) (fun _ h => h) (by unfold NBIc; omega)

noncomputable def NBOc (n : ℕ) : ℕ := 4 + (forCost n 1 NBIc + 5)
noncomputable def NBPc (n : ℕ) : ℕ := forCost n 1 (NBOc n)

set_option maxHeartbeats 1000000 in

theorem nbp_ht {W : ℕ} (σ0 : ℕ → ℤ) (S : Finset ℕ) (LB NB : ℕ) (h : NPre I W σ0 S LB NB) :
    SHT W NBP (· = σ0)
      (fun σ => (∀ a, ¬ NX I NB a → σ a = σ0 a) ∧ ∀ u < S.card, σ (NB + u) = nbRow I S u S.card)
      (NBPc I.n) := by
  have hc := card_le_n I h.hS
  have hR := h.hR
  have hLN := h.hLN; have hL := h.hL
  have hiB := iB_ge I
  have hpn : 2 ^ (I.n + 1) = 2 * 2 ^ I.n := by ring
  have hcn : 2 ^ S.card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) hc
  have hnn : I.n < 2 ^ I.n := Nat.lt_two_pow_self
  have hrl' := fun i => nbRow_lt I S i S.card
  generalize hC : 2 ^ S.card = C at hcn hrl'
  generalize hQ : 2 ^ I.n = Q at hpn hcn hnn
  generalize hQ1 : 2 ^ (I.n + 1) = Q1 at hpn hR
  generalize hWW : 2 ^ W = WW at hR
  let NO : ℕ → (ℕ → ℤ) → Prop := fun i σ => (∀ a, ¬ NX I NB a → σ a = σ0 a) ∧
    ∀ u < i, σ (NB + u) = nbRow I S u S.card
  have hcW : S.card + 2 < 2 ^ W := by rw [hWW]; omega
  refine (SHT.forL S.card NO (by norm_num) (by simp [Ex.depth]) hcW
    (fun σ hσ => by subst hσ; exact ⟨fun a ha => by rw [Function.update_of_ne (by unfold NX at ha; omega)],
      fun u hu => absurd hu (Nat.not_lt_zero _)⟩)
    (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact (h.regs I hσ.1).2.2.1⟩)
    (fun j σ z ⟨hfr, htab⟩ => ⟨fun a ha => by rw [Function.update_of_ne (by unfold NX at ha; omega)]; exact hfr a ha,
      fun u hu => by rw [Function.update_of_ne (by omega)]; exact htab u hu⟩) ?_).mono
    (fun _ h => h) (fun _ h => h.1) (by unfold NBPc; exact forCost_monoN hc)
  intro i hi
  have hl := SHT.forL (W := W) (i := 35) (hi := .v 40) (body := NBI)
    (P := NI I σ0 S NB i 0) S.card (NI I σ0 S NB i) (by norm_num) (by simp [Ex.depth]) hcW
    (fun σ ⟨hfr, h33, h36, h37, htab⟩ => ⟨fun a ha => by
        rw [Function.update_of_ne (by unfold NX at ha; omega)]; exact hfr a ha,
      by rw [Function.update_of_ne (by norm_num)]; exact h33,
      by rw [Function.update_of_ne (by norm_num)]; exact h36,
      by rw [Function.update_of_ne (by norm_num)]; exact h37,
      fun u hu => by rw [Function.update_of_ne (by omega)]; exact htab u hu⟩)
    (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact (h.regs I hσ.1).2.2.1⟩)
    (fun j σ z ⟨hfr, h33, h36, h37, htab⟩ => ⟨fun a ha => by
        rw [Function.update_of_ne (by unfold NX at ha; omega)]; exact hfr a ha,
      by rw [Function.update_of_ne (by norm_num)]; exact h33,
      by rw [Function.update_of_ne (by norm_num)]; exact h36,
      by rw [Function.update_of_ne (by norm_num)]; exact h37,
      fun u hu => by rw [Function.update_of_ne (by omega)]; exact htab u hu⟩)
    (fun j hj => nbi_ht I σ0 S LB NB h i j hi hj)
  have p1 : SHT W (.seq (.asg 36 (.c 0)) (.asg 37 (.c 1))) (fun σ => NO i σ ∧ σ 33 = i) (NI I σ0 S NB i 0) 4 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hfr, htab⟩, h33⟩
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by norm_num, show Int.natAbs 0 < 2 ^ W by rw [hWW]; simp; omega, by norm_num,
      show Int.natAbs 1 < 2 ^ W by rw [hWW]; simp; omega, fun a ha => ?_, ?_, ?_, ?_, fun u hu => ?_⟩
    · rw [Function.update_of_ne (by unfold NX at ha; omega), Function.update_of_ne (by unfold NX at ha; omega)]
      exact hfr a ha
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h33
    · rw [Function.update_of_ne (by norm_num), Function.update_self]; simp [nbRow, mkb]
    · rw [Function.update_self]; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact htab u hu
  have p3 : SHT W (.wr (.add (.v 41) (.v 33)) (.v 36)) (fun σ => NI I σ0 S NB i S.card σ ∧ σ 35 = S.card)
      (fun σ => NO (i + 1) σ ∧ σ 33 = i) 5 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hfr, h33, h36, h37, htab⟩, h35⟩
    obtain ⟨-, -, -, h41, -⟩ := h.regs I hfr
    have hrl := hrl' i
    have e1 : ((NB : ℤ) + (i : ℤ)).toNat = NB + i := by omega
    simp only [wp, Ex.ok, Ex.eval, h41, h33, h36, e1]
    rw [hWW]
    refine ⟨⟨by norm_num, by norm_num, by omega⟩, by norm_num, by omega, ⟨fun a ha => ?_, fun u hu => ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by unfold NX at ha; omega)]; exact hfr a ha
    · by_cases hui : u = i
      · subst hui; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact htab u (by omega)
    · rw [Function.update_of_ne (by omega)]; exact h33
  exact (SHT.seq p1 (SHT.seq hl p3)).mono (fun _ h => h) (fun _ h => h)
    (by unfold NBOc; have := forCost_monoN (S := 1) (T := NBIc) hc; simp only [Ex.size]; omega)

end KColoringFaster.TB
end

section
open Classical Finset

namespace KColoringFaster.TB
open KColoringFaster.ListBootstrap KColoringFaster.IE CongruencyTU KColoringFaster.RAM

variable (I : TwoBlockInstance)

theorem mkb_insert (b b' : ℕ → Bool) (i0 : ℕ) (hb : b i0 = false)
    (d : ℕ) (h : ∀ i < d, b' i = (b i || decide (i = i0))) (h0 : i0 < d) : mkb b' d = mkb b d + 2 ^ i0 := by
  induction d with
  | zero => exact absurd h0 (Nat.not_lt_zero _)
  | succ e ih =>
    simp only [mkb]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h0 with h1 | h1
    · rw [ih (fun i hi => h i (by omega)) h1, h e (by omega)]
      have : decide (e = i0) = false := by simp; omega
      rw [this, Bool.or_false]; ring
    · subst h1
      rw [mkb_congr b' b i0 (fun i hi => by rw [h i (by omega)]; simp; omega), h i0 (by omega), hb]; simp

theorem mkb_false (d : ℕ) : mkb (fun _ => false) d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [mkb, ih]

theorem elK_inj {k t t' : ℕ} (ht : t < szK I k) (ht' : t' < szK I k) (h : elK I k t = elK I k t') : t = t' := by
  have h1 : t < ((VK I k).sort (· ≤ ·)).length := by simpa [szK] using ht
  have h2 : t' < ((VK I k).sort (· ≤ ·)).length := by simpa [szK] using ht'
  unfold elK at h; rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h

def DME : St := .asg 36 (.add (.v 36) (.rd (.add (.v 26) (.rd (.add (.add (.add (.v 17) (.v 28)) (.c 3)) (.v 32))))))
def DMB : St := .seq (.seq (.seq (.asg 30 (.rd (.add (.add (.v 17) (.v 28)) (.c 1))))
  (.asg 31 (.rd (.add (.add (.v 17) (.v 28)) (.c 2))))) (.asg 36 (.c 0)))
  (.seq (St.ifEq (.v 30) (.v 24) (St.forL 32 (.v 31) DME) .skip)
    (.seq (.wr (.add (.v 43) (.v 29)) (.v 36)) (.asg 28 (.add (.add (.v 28) (.c 3)) (.v 31)))))
def DMP : St := .seq (.asg 28 (.add (.c 2) (.mul (.v 20) (.v 20)))) (St.forL 29 (.v 21) DMB)

def DX (DMb : ℕ) (a : ℕ) : Prop := (28 ≤ a ∧ a ≤ 32) ∨ a = 36 ∨ (DMb ≤ a ∧ a < DMb + np I)

noncomputable def dmRow (fl k : ℕ) : ℕ :=
  mkb (fun i => decide (flK I k = fl ∧ atIn (SD I fl) i ∈ VK I k)) (SD I fl).card

noncomputable def dmPart (fl k t : ℕ) : ℕ :=
  mkb (fun i => decide (atIn (SD I fl) i ∈ (range t).image (elK I k))) (SD I fl).card

structure DPre (W : ℕ) (σ0 : ℕ → ℤ) (fl PW DMb : ℕ) : Prop where
  hE : Env I σ0
  h24 : σ0 24 = fl
  h26 : σ0 26 = PW
  h43 : σ0 43 = DMb
  hpw : ∀ u < I.n, σ0 (PW + u) = if u ∈ SD I fl then ((2 ^ posIn (SD I fl) u : ℕ) : ℤ) else 0
  hL : iB I + xL I ≤ PW
  hLD : PW + I.n ≤ DMb
  hR : DMb + np I + 2 ^ (I.n + 1) + 8 < 2 ^ W

theorem DPre.regs {W : ℕ} {σ0 σ : ℕ → ℤ} {fl PW DMb : ℕ} (h : DPre I W σ0 fl PW DMb)
    (hfr : ∀ a, ¬ DX I DMb a → σ a = σ0 a) :
    Env I σ ∧ σ 24 = fl ∧ σ 26 = PW ∧ σ 43 = DMb ∧
      ∀ u < I.n, σ (PW + u) = if u ∈ SD I fl then ((2 ^ posIn (SD I fl) u : ℕ) : ℤ) else 0 := by
  have hiB := iB_ge I
  have hL := h.hL; have hLD := h.hLD
  refine ⟨h.hE.transfer I (fun a ha => hfr a (by unfold EnvC at ha; unfold DX; omega)),
    by rw [hfr 24 (by unfold DX; omega)]; exact h.h24, by rw [hfr 26 (by unfold DX; omega)]; exact h.h26,
    by rw [hfr 43 (by unfold DX; omega)]; exact h.h43, fun u hu => by
      rw [hfr _ (by unfold DX; omega)]; exact h.hpw u hu⟩

def DI (σ0 : ℕ → ℤ) (fl DMb k t : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, ¬ DX I DMb a → σ a = σ0 a) ∧ σ 28 = offK I k ∧ σ 29 = k ∧ σ 30 = flK I k ∧ σ 31 = szK I k ∧
    σ 36 = dmPart I fl k t ∧ ∀ k' < k, σ (DMb + k') = dmRow I fl k'

theorem dmPart_succ (fl k t : ℕ) (hknp : k < np I) (hk : flK I k = fl) (ht : t < szK I k) :
    dmPart I fl k (t + 1) = dmPart I fl k t + 2 ^ posIn (SD I fl) (elK I k t) := by
  have hel : elK I k t ∈ SD I fl := by
    rw [mem_SD]; exact ⟨k, hknp, hk, elK_mem I ht⟩
  have hpos := posIn_lt hel
  unfold dmPart
  apply mkb_insert _ _ _ _ _ _ hpos
  · simp only [decide_eq_false_iff_not, mem_image, mem_range, not_exists, not_and]
    intro t' ht' e
    rw [atIn_posIn hel] at e
    have := elK_inj I (by omega) ht e; omega
  · intro i hi
    have hs := atIn_spec hi
    simp only [mem_image, mem_range]
    by_cases hie : i = posIn (SD I fl) (elK I k t)
    · subst hie
      rw [atIn_posIn hel]; simp; exact ⟨t, le_rfl, rfl⟩
    · have hne : atIn (SD I fl) i ≠ elK I k t := by
        intro e; apply hie; rw [← e, hs.2]
      simp only [hie, decide_false, Bool.or_false]
      congr 1; apply propext; constructor
      · rintro ⟨t', ht', e⟩
        refine ⟨t', ?_, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h' | h'
        · exact h'
        · subst h'; exact absurd e.symm hne
      · rintro ⟨t', ht', e⟩; exact ⟨t', by omega, e⟩

theorem dmPart_lt (fl k t : ℕ) : dmPart I fl k t < 2 ^ (SD I fl).card := mkb_lt _ _

set_option maxHeartbeats 2000000 in
theorem dme_ht {W : ℕ} (σ0 : ℕ → ℤ) (fl PW DMb : ℕ) (h : DPre I W σ0 fl PW DMb) (k t : ℕ) (hk : k < np I)
    (hfl : flK I k = fl) (ht : t < szK I k) :
    SHT W DME (fun σ => DI I σ0 fl DMb k t σ ∧ σ 32 = t) (fun σ => DI I σ0 fl DMb k (t + 1) σ ∧ σ 32 = t)
      DME.cost := by
  have hiB := iB_ge I
  have hL := h.hL; have hLD := h.hLD; have hR := h.hR
  have hb := blk_lt I hk
  have hel := elK_lt I ht
  have helS : elK I k t ∈ SD I fl := by rw [mem_SD]; exact ⟨k, hk, hfl, elK_mem I ht⟩
  have hc := card_le_n I (SD_sub I fl)
  have hpos := posIn_lt helS
  have hsucc := dmPart_succ I fl k t hk hfl ht
  have hlt := dmPart_lt I fl k (t + 1)
  have hpp : 2 ^ posIn (SD I fl) (elK I k t) < 2 ^ (SD I fl).card := Nat.pow_lt_pow_right (by norm_num) hpos
  have hcn : 2 ^ (SD I fl).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) hc
  have hpn : 2 ^ (I.n + 1) = 2 * 2 ^ I.n := by ring
  apply SHT.of_wp (by simp [DME, St.dok, Ex.depth]) _ le_rfl
  rintro σ ⟨⟨hfr, h28, h29, h30, h31, h36, htab⟩, h32⟩
  obtain ⟨hE, h24, h26, h43, hpw⟩ := h.regs I hfr
  have ea : ((iB I : ℤ) + (offK I k : ℤ) + 3 + (t : ℤ)).toNat = iB I + (offK I k + 3 + t) := by omega
  have hv : σ (iB I + (offK I k + 3 + t)) = elK I k t := by rw [hE.hin _ (by omega), tb_el I k t hk ht]
  have eb : ((PW : ℤ) + (elK I k t : ℤ)).toNat = PW + elK I k t := by omega
  have hv2 : σ (PW + elK I k t) = ((2 ^ posIn (SD I fl) (elK I k t) : ℕ) : ℤ) := by rw [hpw _ hel, if_pos helS]
  simp only [DME, wp, Ex.ok, Ex.eval, hE.h17, h28, h32, h26, h36, ea, hv, eb, hv2]
  generalize hX : dmPart I fl k t = X at hsucc
  generalize hY : dmPart I fl k (t + 1) = Y at hsucc hlt
  generalize hP : 2 ^ posIn (SD I fl) (elK I k t) = P at hsucc hpp
  generalize hC : 2 ^ (SD I fl).card = C at hpp hlt hcn
  generalize hQ : 2 ^ I.n = Q at hcn hpn
  generalize hQ1 : 2 ^ (I.n + 1) = Q1 at hpn hR
  generalize hWW : 2 ^ W = WW at hR ⊢
  refine ⟨by norm_num, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals omega
  · refine ⟨⟨fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, fun k' hk' => ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by unfold DX at ha; omega)]; exact hfr a ha
    · rw [Function.update_of_ne (by norm_num)]; exact h28
    · rw [Function.update_of_ne (by norm_num)]; exact h29
    · rw [Function.update_of_ne (by norm_num)]; exact h30
    · rw [Function.update_of_ne (by norm_num)]; exact h31
    · rw [Function.update_self, hY, hsucc]; push_cast; ring
    · rw [Function.update_of_ne (by omega)]; exact htab k' hk'
    · rw [Function.update_of_ne (by norm_num)]; exact h32

theorem dmPart_full (fl k : ℕ) (hk : flK I k = fl) : dmPart I fl k (szK I k) = dmRow I fl k := by
  unfold dmPart dmRow
  apply mkb_congr; intro i _
  rw [← VK_image]; simp [hk]

theorem dmRow_ne (fl k : ℕ) (hk : flK I k ≠ fl) : dmRow I fl k = 0 := by
  unfold dmRow; simp only [hk, false_and, decide_false]; exact mkb_false _

theorem dmPart_zero (fl k : ℕ) : dmPart I fl k 0 = 0 := by
  unfold dmPart; simp only [range_zero, image_empty, Finset.notMem_empty, decide_false]; exact mkb_false _

def DK (σ0 : ℕ → ℤ) (fl DMb k : ℕ) (σ : ℕ → ℤ) : Prop :=
  (∀ a, ¬ DX I DMb a → σ a = σ0 a) ∧ σ 28 = offK I k ∧ ∀ k' < k, σ (DMb + k') = dmRow I fl k'

noncomputable def DMBc (n : ℕ) : ℕ := 16 + ((1 + 1 + ((1 + 1 + (forCost n 1 DME.cost + 0 + 2)) + 0 + 2)) + (5 + 6))

theorem dmRow_lt (fl k : ℕ) : dmRow I fl k < 2 ^ (SD I fl).card := mkb_lt _ _

set_option maxHeartbeats 2000000 in
theorem dmb_ht {W : ℕ} (σ0 : ℕ → ℤ) (fl PW DMb : ℕ) (h : DPre I W σ0 fl PW DMb) (k : ℕ) (hk : k < np I) :
    SHT W DMB (fun σ => DK I σ0 fl DMb k σ ∧ σ 29 = k) (fun σ => DK I σ0 fl DMb (k + 1) σ ∧ σ 29 = k)
      (DMBc I.n) := by
  have hiB := iB_ge I
  have hL := h.hL; have hLD := h.hLD; have hR := h.hR
  have hb := blk_lt I hk
  have hsz := szK_le I k
  have hc := card_le_n I (SD_sub I fl)
  have hnp := np_le I
  have hrow := dmRow_lt I fl k
  have hcn : 2 ^ (SD I fl).card ≤ 2 ^ I.n := Nat.pow_le_pow_right (by norm_num) hc
  have hpn : 2 ^ (I.n + 1) = 2 * 2 ^ I.n := by ring
  generalize hC : 2 ^ (SD I fl).card = C at hcn hrow
  generalize hQ : 2 ^ I.n = Q at hcn hpn
  generalize hQ1 : 2 ^ (I.n + 1) = Q1 at hpn hR
  generalize hWW : 2 ^ W = WW at hR

  have s12 : SHT W (.seq (.seq (.asg 30 (.rd (.add (.add (.v 17) (.v 28)) (.c 1))))
      (.asg 31 (.rd (.add (.add (.v 17) (.v 28)) (.c 2))))) (.asg 36 (.c 0)))
      (fun σ => DK I σ0 fl DMb k σ ∧ σ 29 = k) (fun σ => DI I σ0 fl DMb k 0 σ) 16 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hfr, h28, htab⟩, h29⟩
    obtain ⟨hE, -, -, -, -⟩ := h.regs I hfr
    have e1 : ((iB I : ℤ) + (offK I k : ℤ) + 1).toNat = iB I + (offK I k + 1) := by omega
    have e2 : ((iB I : ℤ) + (offK I k : ℤ) + 2).toNat = iB I + (offK I k + 2) := by omega
    have v1 : σ (iB I + (offK I k + 1)) = flK I k := by rw [hE.hin _ (by omega), tb_fl I k hk]
    have v2 : Function.update σ 30 (flK I k : ℤ) (iB I + (offK I k + 2)) = szK I k := by
      rw [Function.update_of_ne (by omega), hE.hin _ (by omega), tb_sz I k hk]
    simp only [wp, Ex.ok, Ex.eval, hE.h17, h28, e1, v1, Function.update_of_ne (show (17 : ℕ) ≠ 30 by norm_num),
      Function.update_of_ne (show (28 : ℕ) ≠ 30 by norm_num), e2, v2]
    rw [hWW]
    repeat' apply And.intro
    all_goals try (first | omega | (simp; done))
    all_goals first
      | (intro a ha; rw [Function.update_of_ne (by unfold DX at ha; omega), Function.update_of_ne (by unfold DX at ha; omega),
          Function.update_of_ne (by unfold DX at ha; omega)]; exact hfr a ha)
      | (rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]
         first | exact h28 | exact h29)
      | (rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), Function.update_self])
      | (rw [Function.update_of_ne (by norm_num), Function.update_self])
      | (rw [Function.update_self, dmPart_zero]; rfl)
      | (intro k' hk'; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
         exact htab k' hk')
  let R4 : (ℕ → ℤ) → Prop := fun σ => (∀ a, ¬ DX I DMb a → σ a = σ0 a) ∧ σ 28 = offK I k ∧ σ 29 = k ∧
    σ 31 = szK I k ∧ σ 36 = dmRow I fl k ∧ ∀ k' < k, σ (DMb + k') = dmRow I fl k'
  have s3 : SHT W (St.ifEq (.v 30) (.v 24) (St.forL 32 (.v 31) DME) .skip)
      (fun σ => DI I σ0 fl DMb k 0 σ) R4 (1 + 1 + ((1 + 1 + (forCost I.n 1 DME.cost + 0 + 2)) + 0 + 2)) := by
    apply SHT.ifEq (T1 := forCost I.n 1 DME.cost) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
    · intro σ1 hσ1
      have hfl : flK I k = fl := by
        obtain ⟨⟨hfr, -, -, h30, -, -, -⟩, he⟩ := hσ1
        simp only [Ex.eval, h30, (h.regs I hfr).2.1] at he
        exact_mod_cast he
      have hl := SHT.forL (W := W) (i := 32) (hi := .v 31) (body := DME)
        (P := fun σ => DI I σ0 fl DMb k 0 σ ∧ Ex.eval σ (.v 30) = Ex.eval σ (.v 24))
        (szK I k) (fun t σ => DI I σ0 fl DMb k t σ) (by norm_num) (by simp [Ex.depth]) (by rw [hWW]; omega)
        (fun σ ⟨⟨hfr, h28, h29, h30, h31, h36, htab⟩, _⟩ => ⟨fun a ha => by
            rw [Function.update_of_ne (by unfold DX at ha; omega)]; exact hfr a ha,
          by rw [Function.update_of_ne (by norm_num)]; exact h28,
          by rw [Function.update_of_ne (by norm_num)]; exact h29,
          by rw [Function.update_of_ne (by norm_num)]; exact h30,
          by rw [Function.update_of_ne (by norm_num)]; exact h31,
          by rw [Function.update_of_ne (by norm_num)]; exact h36,
          fun k' hk' => by rw [Function.update_of_ne (by omega)]; exact htab k' hk'⟩)
        (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact hσ.2.2.2.2.1⟩)
        (fun j σ z ⟨hfr, h28, h29, h30, h31, h36, htab⟩ => ⟨fun a ha => by
            rw [Function.update_of_ne (by unfold DX at ha; omega)]; exact hfr a ha,
          by rw [Function.update_of_ne (by norm_num)]; exact h28,
          by rw [Function.update_of_ne (by norm_num)]; exact h29,
          by rw [Function.update_of_ne (by norm_num)]; exact h30,
          by rw [Function.update_of_ne (by norm_num)]; exact h31,
          by rw [Function.update_of_ne (by norm_num)]; exact h36,
          fun k' hk' => by rw [Function.update_of_ne (by omega)]; exact htab k' hk'⟩)
        (fun t ht => dme_ht I σ0 fl PW DMb h k t hk hfl ht)
      refine (hl.mono (fun σ h => h) ?_ (forCost_monoN hsz)) σ1 hσ1
      rintro σ ⟨⟨hfr, h28, h29, h30, h31, h36, htab⟩, -⟩
      exact ⟨hfr, h28, h29, h31, by rw [h36, dmPart_full I fl k hfl], htab⟩
    · intro σ1 hσ1
      have hfl : flK I k ≠ fl := by
        obtain ⟨⟨hfr, -, -, h30, -, -, -⟩, he⟩ := hσ1
        simp only [Ex.eval, h30, (h.regs I hfr).2.1] at he
        exact_mod_cast he
      refine ((SHT.skip (W := W) (fun σ => DI I σ0 fl DMb k 0 σ ∧ Ex.eval σ (.v 30) ≠ Ex.eval σ (.v 24))).mono
        (fun σ h => h) ?_ le_rfl) σ1 hσ1
      rintro σ ⟨⟨hfr, h28, h29, h30, h31, h36, htab⟩, -⟩
      exact ⟨hfr, h28, h29, h31, by rw [h36, dmPart_zero, dmRow_ne I fl k hfl], htab⟩
  have s45 : SHT W (.seq (.wr (.add (.v 43) (.v 29)) (.v 36)) (.asg 28 (.add (.add (.v 28) (.c 3)) (.v 31)))) R4
      (fun σ => DK I σ0 fl DMb (k + 1) σ ∧ σ 29 = k) (5 + 6) := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨hfr, h28, h29, h31, h36, htab⟩
    obtain ⟨-, -, -, h43, -⟩ := h.regs I hfr
    have hsucc := offK_succ I k
    have hl1 : offK I (k + 1) ≤ xL I := by rw [xL_eq]; exact offK_mono I hk
    have e1 : ((DMb : ℤ) + (k : ℤ)).toNat = DMb + k := by omega
    simp only [wp, Ex.ok, Ex.eval, h43, h29, h36, e1, Function.update_of_ne (show (28 : ℕ) ≠ DMb + k by omega),
      Function.update_of_ne (show (31 : ℕ) ≠ DMb + k by omega), h28, h31]
    rw [hWW]
    repeat' apply And.intro
    all_goals try (first | omega | (simp; done))
    all_goals first
      | (intro a ha; rw [Function.update_of_ne (by unfold DX at ha; omega), Function.update_of_ne (by unfold DX at ha; omega)]
         exact hfr a ha)
      | (rw [Function.update_self, hsucc]; push_cast; ring)
      | (intro k' hk'
         rw [Function.update_of_ne (by omega)]
         by_cases hke : k' = k
         · subst hke; rw [Function.update_self]
         · rw [Function.update_of_ne (by omega)]; exact htab k' (by omega))
      | (rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega)]; exact h29)
  have := SHT.seq s12 (SHT.seq s3 s45)
  refine this.mono (fun σ h => h) (fun σ h => h) (by unfold DMBc; omega)

noncomputable def DMPc (n m : ℕ) : ℕ := 6 + forCost m 1 (DMBc n)

set_option maxHeartbeats 1000000 in

theorem dmp_ht {W : ℕ} (σ0 : ℕ → ℤ) (fl PW DMb : ℕ) (h : DPre I W σ0 fl PW DMb) :
    SHT W DMP (· = σ0)
      (fun σ => (∀ a, ¬ DX I DMb a → σ a = σ0 a) ∧ ∀ k < np I, σ (DMb + k) = dmRow I fl k)
      (DMPc I.n (np I)) := by
  have hiB := iB_ge I
  have hxl := xL_ge I
  have hnp := np_le I
  have hL := h.hL; have hLD := h.hLD; have hR := h.hR
  have hE := h.hE
  generalize hQ1 : 2 ^ (I.n + 1) = Q1 at hR
  generalize hWW : 2 ^ W = WW at hR
  refine (SHT.seq (SHT.asg (i := 28) (e := .add (.c 2) (.mul (.v 20) (.v 20))) (Q := DK I σ0 fl DMb 0)
    (by simp [Ex.depth]) ?_) (SHT.forL (np I) (DK I σ0 fl DMb) (by norm_num) (by simp [Ex.depth]) (by rw [hWW]; omega)
      (fun σ ⟨hfr, h28, hm⟩ => ⟨fun a ha => by
          rw [Function.update_of_ne (by unfold DX at ha; omega)]; exact hfr a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact h28,
        fun v hv => by rw [Function.update_of_ne (by omega)]; exact hm v hv⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact (h.regs I hσ.1).1.h21⟩)
      (fun j σ z ⟨hfr, h28, hm⟩ => ⟨fun a ha => by
          rw [Function.update_of_ne (by unfold DX at ha; omega)]; exact hfr a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact h28,
        fun v hv => by rw [Function.update_of_ne (by omega)]; exact hm v hv⟩)
      (fun k hk => dmb_ht I σ0 fl PW DMb h k hk))).mono (fun σ h => h)
    (fun σ h => ⟨h.1.1, h.1.2.2⟩) (by unfold DMPc; simp only [Ex.size]; omega)
  rintro σ rfl
  have hnn : I.n * I.n < WW := by omega
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [Ex.ok, Ex.eval, hE.h20]
    rw [hWW, ← Nat.cast_mul]
    repeat' apply And.intro
    all_goals (first | omega | simp; omega)
  · refine ⟨fun a ha => by rw [Function.update_of_ne (by unfold DX at ha; omega)], ?_, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    simp only [Function.update_self, Ex.eval, hE.h20, offK]; simp

end KColoringFaster.TB
end


