-- Prove2me | Definitions.hex_67.hex_15.Def_KCF_ZBX_4
-- name    : KCF_ZBX_4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:46:57.512456+00:00
-- url     : https://prove2.me/theorems/6715e4bd-1011-47cb-ba45-1081b0bebbc2
-- title:
--   Zamir's bounded-degree list colouring: inclusion–exclusion evaluation
-- statement:
--   RAM evaluation of Zamir's inclusion–exclusion sum $\sum_{V\subseteq U}(-1)^{|U\setminus V|}\sum_{T\subseteq T(V)}(-1)^{|T|}\prod_j \beta_j(V,T\cap S_j)$ from the per-colour zeta tables: the product over the palette, the inner sum over $T$, and the outer sum over subsets $V$ of $U$, each with a Hoare triple and an explicit cost.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM-model algorithm of Theorem 3.5; it bundles definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir, Breaking the 2^n barrier for 5-coloring and 6-coloring (ICALP 2021), Theorem 1.3, as Theorem 3.5 of Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, p. 10

import Mathlib
import Definitions.hex_55.hex_4f.Def_KCF_ZBX_3

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

def tmN (τ F : ℕ) (TL : ℕ → ℕ) (len : ℕ) : ℕ :=
  ∑ i ∈ range len, if τ.testBit i = true ∧ F.testBit (TL i) = true then 2 ^ TL i else 0

theorem tmf_eq (τ F : ℕ) (TL : ℕ → ℕ) (len : ℕ) : tmf τ F TL len = (tmN τ F TL len : ℤ) := by
  unfold tmf tmN; push_cast
  apply sum_congr rfl; intro i _
  unfold bz; split_ifs <;> simp_all

theorem tmN_lt (τ F : ℕ) (TL : ℕ → ℕ) (len q : ℕ) (hTL : ∀ i < len, TL i < q)
    (hinj : ∀ i < len, ∀ j < len, TL i = TL j → i = j) : tmN τ F TL len < 2 ^ q := by
  have h1 : tmN τ F TL len ≤ ∑ i ∈ range len, 2 ^ TL i := by
    unfold tmN; apply sum_le_sum; intro i _; split_ifs <;> simp
  have h2 : ∑ i ∈ range len, 2 ^ TL i = ∑ t ∈ (range len).image TL, 2 ^ t := by
    rw [sum_image]; intro i hi j hj h; exact hinj i (mem_range.1 hi) j (mem_range.1 hj) h
  have h3 : ∑ t ∈ (range len).image TL, 2 ^ t < 2 ^ q :=
    Nat.geomSum_lt le_rfl (fun t ht => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ht; exact hTL i (mem_range.1 hi))
  omega

variable (cx : Cx) (Δ' d : ℕ)

structure HR (t0 : ℕ) (SXf : ℕ → ℕ) (Tv : ℕ → ℕ → ℕ → ℤ) (σ : ℕ → ℤ) : Prop where
  rc : RC cx Δ' d σ
  r23 : σ 23 = NE cx.I
  r32 : σ 32 = 2 ^ (CS cx Δ' d 0).card
  r33 : σ 33 = cx.Z + 64 * cx.L
  r34 : σ 34 = 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card)
  r53 : σ 53 = t0
  fst : Arr cx 13 (NE cx.I) (firstf cx) σ
  sx : Arr cx 27 (NE cx.I) (fun p => (SXf p : ℤ)) σ
  tab : ∀ p < NE cx.I, IsFirst cx.I p → ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
    σ (TBp cx Δ' d t0 p + t * 2 ^ (CS cx Δ' d 0).card + x) = Tv p t x

theorem HR.fr {t0 : ℕ} {SXf : ℕ → ℕ} {Tv : ℕ → ℕ → ℕ → ℤ} {σ1 σ : ℕ → ℤ} {S : ℕ → Prop}
    (h : HR cx Δ' d t0 SXf Tv σ1) (hF : Fr σ1 S σ)
    (hS : ∀ a, S a → (35 ≤ a ∧ a < 64 ∧ a ≠ 53) ∨ Sl cx 28 a) : HR cx Δ' d t0 SXf Tv σ := by
  have hZ := cx.Z_eq; have hNE := cx.NE_le
  have g : ∀ a, (a < 35 ∨ a = 53 ∨ 64 ≤ a ∧ a < cx.ar 28 0 ∨ cx.ar 29 0 ≤ a) → σ a = σ1 a := fun a ha =>
    hF a (fun h' => by
      rcases hS a h' with h'' | h''
      · unfold Cx.ar at ha; omega
      · unfold Sl at h''; unfold Cx.ar at h'' ha; omega)
  refine ⟨h.rc.fr cx Δ' d hF (fun a ha => by
      rcases hS a ha with h' | h'
      · left; omega
      · right; unfold Sl at h'; unfold Cx.ar at h' ⊢; nlinarith [h'.1]),
    (g 23 (by omega)).trans h.r23, (g 32 (by omega)).trans h.r32, (g 33 (by omega)).trans h.r33,
    (g 34 (by omega)).trans h.r34, (g 53 (by omega)).trans h.r53,
    fun e he => (g _ (Or.inr (Or.inr (Or.inl (by unfold Cx.ar; omega))))).trans (h.fst e he),
    fun e he => (g _ (Or.inr (Or.inr (Or.inl (by unfold Cx.ar; omega))))).trans (h.sx e he),
    fun p hp hf t ht x hx => (g _ (Or.inr (Or.inr (Or.inr (by unfold TBp Cx.ar; omega))))).trans
      (h.tab p hp hf t ht x hx)⟩

noncomputable def pf (Tv : ℕ → ℕ → ℕ → ℤ) (SXf : ℕ → ℕ) (TL : ℕ → ℕ) (len τ x p0 : ℕ) : ℤ :=
  ∏ p ∈ range p0, if IsFirst cx.I p then Tv p (tmN τ (SXf p) TL len) x else 1

def SPB (a : ℕ) : Prop := a = 35 ∨ a = 49 ∨ a = 50 ∨ a = 56 ∨ STM a

noncomputable def HPBc (len : ℕ) : ℕ := 1 + 8 + ((9 + ((2 + forCost len 1 50) + (10 + 11))) + 0 + 2)

theorem pf_bnd (Tv : ℕ → ℕ → ℕ → ℤ) (SXf : ℕ → ℕ) (TL : ℕ → ℕ) (len τ x M : ℕ)
    (hTv : ∀ p t x, 0 ≤ Tv p t x ∧ Tv p t x ≤ 2 ^ M) :
    ∀ p0, 0 ≤ pf cx Tv SXf TL len τ x p0 ∧ pf cx Tv SXf TL len τ x p0 ≤ 2 ^ (M * p0) := by
  intro p0; induction p0 with
  | zero => simp [pf]
  | succ k ih =>
    unfold pf at ih ⊢; rw [prod_range_succ]
    have h2 : (2 : ℤ) ^ (M * (k + 1)) = 2 ^ (M * k) * 2 ^ M := by rw [mul_add, mul_one, pow_add]
    have hM : (1 : ℤ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
    split_ifs
    · have := hTv k (tmN τ (SXf k) TL len) x
      exact ⟨mul_nonneg ih.1 this.1, by rw [h2]; exact mul_le_mul ih.2 this.2 this.1 (by positivity)⟩
    · rw [mul_one]; refine ⟨ih.1, ih.2.trans ?_⟩; rw [h2]; nlinarith [ih.1]

set_option maxHeartbeats 1000000 in
theorem hpbl_ht {C D : ℕ} (hRm : Room cx C D) (t0 τ x len : ℕ) (TL SXf : ℕ → ℕ) (Tv : ℕ → ℕ → ℕ → ℤ)
    (hτ : τ < 2 ^ cx.W) (hlen : len ≤ cx.I.n) (hTL : ∀ i < len, TL i < (CS cx Δ' d 1).card)
    (hinj : ∀ i < len, ∀ j < len, TL i = TL j → i = j) (hx : x < 2 ^ (CS cx Δ' d 0).card)
    (hTv : ∀ p t x, 0 ≤ Tv p t x ∧ Tv p t x ≤ 2 ^ (CS cx Δ' d 0).card)
    (hSX : ∀ p < NE cx.I, SXf p < 2 ^ (CS cx Δ' d 1).card) (hbW : TBp cx Δ' d t0 cx.L < 2 ^ cx.W)
    (P : (ℕ → ℤ) → Prop) (hPF : ∀ σ1 σ, P σ1 → Fr σ1 SPB σ → P σ)
    (hread : ∀ σ, P σ → HR cx Δ' d t0 SXf Tv σ ∧ σ 37 = τ ∧ σ 59 = len ∧
      Arr cx 28 len (fun i => (TL i : ℤ)) σ ∧ σ 36 = x) :
    SHT cx.W (St.forL 35 (.v 23) HPB) (fun σ => P σ ∧ σ 49 = 1)
      (fun σ => (P σ ∧ σ 49 = pf cx Tv SXf TL len τ x (NE cx.I)) ∧ σ 35 = NE cx.I)
      (forCost (NE cx.I) 1 (HPBc len)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hqm : 2 ^ (q + m) = 2 ^ q * 2 ^ m := pow_add 2 q m
  have hPu : ∀ σ a (z : ℤ), SPB a → P σ → P (Function.update σ a z) :=
    fun σ a z ha h => hPF σ _ h (Fr.rfl'.upd ha z)
  have hpfb : ∀ p0 ≤ NE cx.I, (pf cx Tv SXf TL len τ x p0).natAbs < 2 ^ cx.W := by
    intro p0 hp0
    have hb := pf_bnd cx Tv SXf TL len τ x m hTv p0
    have : m * p0 ≤ 4 * cx.L ^ 2 + 64 * cx.L + 64 := by nlinarith
    have h2 := hRm.pw this
    have h3 : (2 : ℤ) ^ (m * p0) = ((2 ^ (m * p0) : ℕ) : ℤ) := by push_cast; rfl
    rw [h3] at hb; exact nabN hb.1 hb.2 h2
  refine foldS_ht (W := cx.W) (i := 35) (r := 49) (hi := .v 23) (B := HPB) (Tb := HPBc len) (NE cx.I) P
    (pf cx Tv SXf TL len τ x) (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ z h => hPu σ 35 z (Or.inl rfl) h)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp only [Ex.eval]; exact (hread σ h).1.r23⟩) ?_ |>.mono
    (fun σ h => ⟨h.1, by rw [h.2]; simp [pf]⟩) (fun σ h => h) le_rfl
  intro p0 hp0
  refine SHT.pin ?_
  rintro σ1 ⟨⟨hP, h49⟩, h35⟩
  obtain ⟨hH, h37, h59, hA28, h36⟩ := hread σ1 hP
  have hB := hH.rc.base
  have ef : EV cx.W σ1 (RA 13 35) (firstf cx p0) :=
    EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega) (hH.fst p0 hp0)
  refine (SHT.ite (T1 := 9 + ((2 + forCost len 1 50) + (10 + 11))) (T2 := 0)
    (by simp [Ex.depth]) (by simp [RA_depth])
    (fun σ' h => ⟨(EV.c1 (W := cx.W) (σ := σ') (by omega)).1, by rw [h]; exact ef.1⟩) ?_ ?_).cost_le
    (by unfold HPBc; simp [RA, AR, Ex.size])
  · refine SHT.pin ?_
    rintro σ' ⟨hσ', hc⟩
    rw [hσ'] at hc
    simp only [Ex.eval] at hc; rw [ef.2] at hc
    have hfst : IsFirst cx.I p0 := by
      unfold firstf at hc; split_ifs at hc with h; exact h; norm_num at hc
    rw [hσ']

    obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 50 (SXf p0 : ℤ) := ⟨_, rfl⟩
    have t1 : SHT cx.W (.asg 50 (RA 27 35)) (· = σ1) (· = σ2) 9 := by
      apply SHT.asgV (by simp [RA_depth]); intro σ hσ; rw [hσ]
      exact ⟨by norm_num, _, EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega) (hH.sx p0 hp0), hσ2.symm⟩
    have hP2 : P σ2 := hσ2 ▸ hPu σ1 50 _ (by unfold SPB; omega) hP

    let Q : (ℕ → ℤ) → Prop := fun σ => P σ ∧ σ 49 = pf cx Tv SXf TL len τ x p0 ∧ σ 35 = p0 ∧ σ 50 = SXf p0
    have hQ2 : Q σ2 := ⟨hP2, by rw [hσ2, upd_ne (by norm_num)]; exact h49, by rw [hσ2, upd_ne (by norm_num)]; exact h35,
      by rw [hσ2, Function.update_self]⟩
    have tm := tm_ht cx Δ' d hRm τ (SXf p0) 50 len TL ⟨by norm_num, by unfold STM; omega⟩ hlen
      (fun i hi => by have := hTL i hi; omega) hτ (lt_trans (hSX p0 hp0) (hpw q hc1)) Q
      (fun σ1 σ h1 h2 => ⟨hPF σ1 σ h1.1 (fun a ha => h2 a (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr h)))))),
        by rw [h2 49 (by unfold STM; omega)]; exact h1.2.1, by rw [h2 35 (by unfold STM; omega)]; exact h1.2.2.1,
        by rw [h2 50 (by unfold STM; omega)]; exact h1.2.2.2⟩)
      (fun σ h => ⟨(hread σ h.1).1.rc, (hread σ h.1).2.1, h.2.2.2, (hread σ h.1).2.2.1, (hread σ h.1).2.2.2.1⟩)
    have htm : tmN τ (SXf p0) TL len < 2 ^ q := tmN_lt τ (SXf p0) TL len q hTL hinj
    refine SHT.seq t1 (SHT.seq (tm.mono (fun σ h => h ▸ hQ2) (fun σ h => h) le_rfl) ?_)
    refine SHT.pin ?_
    rintro σ3 ⟨hQ3, h60⟩
    obtain ⟨hH3, _, _, _, h36'⟩ := hread σ3 hQ3.1
    set b := TBp cx Δ' d t0 p0 with hbdef
    have hbL : b + 2 ^ q * 2 ^ m ≤ TBp cx Δ' d t0 cx.L := by
      rw [hbdef]; unfold TBp; rw [← hm, ← hq, ← hqm]
      have := Nat.mul_le_mul_right (2 ^ (q + m)) (show t0 * cx.L + p0 + 1 ≤ t0 * cx.L + cx.L by omega)
      rw [add_mul, one_mul] at this; omega
    obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = Function.update σ3 56 (b : ℤ) := ⟨_, rfl⟩
    have t3 : SHT cx.W (.asg 56 BB) (· = σ3) (· = σ4) 10 := by
      refine (SHT.asgV (by simp [BB, Ex.depth]) ?_).cost_le (by simp [BB, Ex.size])
      intro σ hσ; rw [hσ]
      have e34 : σ3 34 = ((2 ^ (q + m) : ℕ) : ℤ) := by rw [hH3.r34]; push_cast; rfl
      have hL1 : t0 * cx.L + p0 + 1 ≤ (t0 * cx.L + p0 + 1) * 2 ^ (q + m) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      have hbb : cx.Z + 64 * cx.L + (t0 * cx.L + p0) * 2 ^ (q + m) = b := by rw [hbdef]; unfold TBp; rw [← hm, ← hq]
      have hL2 : (t0 * cx.L + p0) * 2 ^ (q + m) < 2 ^ cx.W := by
        have h1 : (t0 * cx.L + p0) * 2 ^ (q + m) ≤ b := by rw [hbdef]; unfold TBp; rw [← hm, ← hq]; omega
        have h2 : TBp cx Δ' d t0 cx.L < 2 ^ cx.W := hbW
        omega
      exact ⟨by norm_num, _, (EV.addN (EV.v (by norm_num) (show σ3 33 = ((cx.Z + 64 * cx.L : ℕ) : ℤ) by
        rw [hH3.r33]; push_cast; try ring))
        (EV.mulN (EV.addN (EV.mulN (EV.v (by norm_num) hH3.r53) (EV.v (by norm_num) hH3.rc.base.h16) (by nlinarith))
          (EV.v (by norm_num) hQ3.2.2.1) (by nlinarith)) (EV.v (by norm_num) e34) hL2) (by rw [hqm] at hL2; omega)).eq
        (by rw [← hbb]; try push_cast; try ring), hσ4.symm⟩
    have hQ4 : Q σ4 := ⟨hPu σ3 56 _ (by unfold SPB; omega) hQ3.1 |> (hσ4 ▸ ·),
      by rw [hσ4, upd_ne (by norm_num)]; exact hQ3.2.1, by rw [hσ4, upd_ne (by norm_num)]; exact hQ3.2.2.1,
      by rw [hσ4, upd_ne (by norm_num)]; exact hQ3.2.2.2⟩
    obtain ⟨hH4, _, _, _, h36''⟩ := hread σ4 hQ4.1
    have hval := hH4.tab p0 hp0 hfst _ htm x hx
    have t4 : SHT cx.W (.asg 49 (.mul (.v 49) (.rd CELL))) (· = σ4)
        (fun σ => (P σ ∧ σ 49 = pf cx Tv SXf TL len τ x (p0 + 1)) ∧ σ 35 = p0) 11 := by
      refine (SHT.asgV (by simp [CELL, Ex.depth]) ?_).cost_le (by simp [CELL, Ex.size])
      intro σ hσ; rw [hσ]
      have hA : b + tmN τ (SXf p0) TL len * 2 ^ m + x < 2 ^ cx.W := by
        have : tmN τ (SXf p0) TL len * 2 ^ m + x < 2 ^ q * 2 ^ m := by
          have := Nat.mul_le_mul_right (2 ^ m) (show tmN τ (SXf p0) TL len + 1 ≤ 2 ^ q by omega)
          rw [add_mul] at this; omega
        have : TBp cx Δ' d t0 cx.L < 2 ^ cx.W := hbW
        omega
      have e60 : σ4 60 = ((tmN τ (SXf p0) TL len : ℕ) : ℤ) := by
        rw [hσ4, upd_ne (by norm_num), h60, tmf_eq]
      have e32 : σ4 32 = ((2 ^ m : ℕ) : ℤ) := by rw [hH4.r32]; push_cast; rfl
      have ecell : EV cx.W σ4 CELL ((b + tmN τ (SXf p0) TL len * 2 ^ m + x : ℕ) : ℤ) := by
        unfold CELL
        exact EV.addN (EV.addN (EV.v (by norm_num) (by rw [hσ4, Function.update_self]))
          (EV.mulN (EV.v (by norm_num) e60) (EV.v (by norm_num) e32) (by omega)) (by omega))
          (EV.v (by norm_num) h36'') hA
      have hb64 : 64 ≤ b := by rw [hbdef]; unfold TBp; omega
      have erd : EV cx.W σ4 (.rd CELL) (Tv p0 (tmN τ (SXf p0) TL len) x) := EV.rd ecell (by omega) hval
      have hsucc : pf cx Tv SXf TL len τ x p0 * Tv p0 (tmN τ (SXf p0) TL len) x =
          pf cx Tv SXf TL len τ x (p0 + 1) := by
        unfold pf; rw [prod_range_succ, if_pos hfst]
      refine ⟨by norm_num, _, (EV.mul (EV.v (by norm_num) hQ4.2.1) erd (by rw [hsucc]; exact hpfb _ (by omega))).eq
        hsucc, ⟨hPu σ4 49 _ (by unfold SPB; omega) hQ4.1, Function.update_self _ _ _⟩, ?_⟩
      rw [upd_ne (by norm_num)]; exact hQ4.2.2.1
    simp only [St.seqs]
    exact (SHT.seq t3 t4).cost_le (by norm_num)
  · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
    rintro σ' ⟨hσ', hc⟩
    rw [hσ'] at hc ⊢
    simp only [Ex.eval] at hc; rw [ef.2] at hc
    have hfst : ¬ IsFirst cx.I p0 := by
      intro h; unfold firstf at hc; rw [if_pos h] at hc; exact hc le_rfl
    refine ⟨⟨hP, ?_⟩, h35⟩
    rw [h49]; unfold pf; rw [prod_range_succ, if_neg hfst, mul_one]

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

noncomputable def popN (τ k : ℕ) : ℤ := ∑ i ∈ range k, bz τ i

theorem popN_bnd (τ k : ℕ) : 0 ≤ popN τ k ∧ popN τ k ≤ k := by
  induction k with
  | zero => simp [popN]
  | succ k ih =>
    unfold popN at ih ⊢; rw [sum_range_succ]
    rcases bz_01 τ k with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith [ih.1, ih.2]

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def termf (Tv : ℕ → ℕ → ℕ → ℤ) (SXf : ℕ → ℕ) (TL : ℕ → ℕ) (len x : ℕ) (px : ℤ) (τ : ℕ) : ℤ :=
  (1 - 2 * (((CS cx Δ' d 0).card - px + popN τ len) % 2)) * pf cx Tv SXf TL len τ x (NE cx.I)

theorem termf_bnd (Tv : ℕ → ℕ → ℕ → ℤ) (SXf : ℕ → ℕ) (TL : ℕ → ℕ) (len x : ℕ) (px : ℤ) (τ : ℕ)
    (hTv : ∀ p t x, 0 ≤ Tv p t x ∧ Tv p t x ≤ 2 ^ (CS cx Δ' d 0).card) :
    |termf cx Δ' d Tv SXf TL len x px τ| ≤ 2 ^ ((CS cx Δ' d 0).card * NE cx.I) := by
  have hb := pf_bnd cx Tv SXf TL len τ x _ hTv (NE cx.I)
  unfold termf
  rcases Int.emod_two_eq_zero_or_one (((CS cx Δ' d 0).card : ℤ) - px + popN τ len) with h | h <;> rw [h] <;>
    simp only [abs_mul] <;> norm_num <;> rw [abs_of_nonneg hb.1] <;> exact hb.2

def SHTAU (a : ℕ) : Prop := a = 39 ∨ a = 45 ∨ a = 48 ∨ a = 51 ∨ SPB a

noncomputable def HTAUc (len N : ℕ) : ℕ := 2 + (forCost len 1 15 + (2 + (forCost N 1 (HPBc len) + (8 + 10))))

set_option maxHeartbeats 1000000 in
theorem htau_ht {C D : ℕ} (hRm : Room cx C D) (t0 τ x len : ℕ) (px : ℤ) (TL SXf : ℕ → ℕ)
    (Tv : ℕ → ℕ → ℕ → ℤ) (hτ : τ < 2 ^ cx.W) (hlen : len ≤ cx.I.n) (hTL : ∀ i < len, TL i < (CS cx Δ' d 1).card)
    (hinj : ∀ i < len, ∀ j < len, TL i = TL j → i = j) (hx : x < 2 ^ (CS cx Δ' d 0).card)
    (hpx : 0 ≤ px ∧ px ≤ (CS cx Δ' d 0).card)
    (hTv : ∀ p t x, 0 ≤ Tv p t x ∧ Tv p t x ≤ 2 ^ (CS cx Δ' d 0).card)
    (hSX : ∀ p < NE cx.I, SXf p < 2 ^ (CS cx Δ' d 1).card) (hbW : TBp cx Δ' d t0 cx.L < 2 ^ cx.W)
    (P : (ℕ → ℤ) → Prop) (hPF : ∀ σ1 σ, P σ1 → Fr σ1 SHTAU σ → P σ)
    (hread : ∀ σ, P σ → HR cx Δ' d t0 SXf Tv σ ∧ σ 37 = τ ∧ σ 59 = len ∧
      Arr cx 28 len (fun i => (TL i : ℤ)) σ ∧ σ 36 = x ∧ σ 46 = px) (h0 : ℤ)
    (hb : (h0 + termf cx Δ' d Tv SXf TL len x px τ).natAbs < 2 ^ cx.W) :
    SHT cx.W HTAU (fun σ => P σ ∧ σ 45 = h0)
      (fun σ => P σ ∧ σ 45 = h0 + termf cx Δ' d Tv SXf TL len x px τ) (HTAUc len (NE cx.I)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0
  set m := (CS cx Δ' d 0).card with hm
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hPu : ∀ σ a (z : ℤ), SHTAU a → P σ → P (Function.update σ a z) :=
    fun σ a z ha h => hPF σ _ h (Fr.rfl'.upd ha z)
  let P' : (ℕ → ℤ) → Prop := fun σ => P σ ∧ σ 45 = h0
  have hP'u : ∀ σ a (z : ℤ), SHTAU a → a ≠ 45 → P' σ → P' (Function.update σ a z) :=
    fun σ a z ha hne h => ⟨hPu σ a z ha h.1, by rw [upd_ne (Ne.symm hne)]; exact h.2⟩
  have hpfb := pf_bnd cx Tv SXf TL len τ x m hTv (NE cx.I)
  have hmN : m * NE cx.I ≤ 4 * cx.L ^ 2 + 64 * cx.L + 64 := by nlinarith
  have hpfW : (pf cx Tv SXf TL len τ x (NE cx.I)).natAbs < 2 ^ cx.W := by
    have h3 : (2 : ℤ) ^ (m * NE cx.I) = ((2 ^ (m * NE cx.I) : ℕ) : ℤ) := by push_cast; rfl
    rw [h3] at hpfb; exact nabN hpfb.1 hpfb.2 (hRm.pw hmN)
  have s1 : SHT cx.W (.asg 48 (.c 0)) P' (fun σ => P' σ ∧ σ 48 = popN τ 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); intro σ h
    exact ⟨by norm_num, 0, EV.c0, hP'u σ 48 0 (by unfold SHTAU; omega) (by norm_num) h, by simp [popN]⟩
  have s2 := fold_ht (W := cx.W) (i := 39) (r := 48) (hi := .v 59) (E := .add (.v 48) (BIT (.v 37) (P2 39)))
    len P' (popN τ) (by norm_num) (by norm_num) (by norm_num) (by simp [Ex.depth])
    (by simp [BIT, P2, RA, AR, Ex.depth]) (by have := hpw 0 (by omega); omega)
    (fun σ z h => hP'u σ 39 z (by unfold SHTAU; omega) (by norm_num) h)
    (fun σ z h => hP'u σ 48 z (by unfold SHTAU; omega) (by norm_num) h)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp only [Ex.eval]; exact (hread σ h.1).2.2.1⟩)
    (by
      intro i hi σ hP h39 h48
      obtain ⟨hH, h37, _⟩ := hread σ hP.1
      have bx := EV_BIT (EV.v (W := cx.W) (r := 37) (by norm_num) h37)
        (hH.rc.P2 cx Δ' d hRm (r := 39) (by norm_num) h39 (by omega)) hτ (by omega)
      have hs : popN τ i + bz τ i = popN τ (i + 1) := by simp only [popN, sum_range_succ]
      have hb2 := popN_bnd τ (i + 1)
      refine (EV.add (EV.v (by norm_num) h48) bx ?_).eq hs
      rw [hs]; exact nabN hb2.1 hb2.2 (by have := hpw len hlen; have := Nat.lt_two_pow_self (n := len); omega))
  have s3 : SHT cx.W (.asg 49 (.c 1)) (fun σ => (P' σ ∧ σ 48 = popN τ len) ∧ σ 39 = len)
      (fun σ => (P' σ ∧ σ 48 = popN τ len) ∧ σ 49 = 1) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); intro σ h
    exact ⟨by norm_num, 1, EV.c1 (by omega), ⟨hP'u σ 49 1 (by unfold SHTAU SPB; omega) (by norm_num) h.1.1,
      by rw [upd_ne (by norm_num)]; exact h.1.2⟩, Function.update_self _ _ _⟩
  have s4 := hpbl_ht cx Δ' d hRm t0 τ x len TL SXf Tv hτ hlen hTL hinj hx hTv hSX hbW
    (fun σ => P' σ ∧ σ 48 = popN τ len)
    (fun σ1 σ h1 h2 => ⟨⟨hPF σ1 σ h1.1.1 (fun a ha => h2 a (fun h => ha (Or.inr (Or.inr (Or.inr (Or.inr h)))))),
      by rw [h2 45 (by unfold SPB STM; omega)]; exact h1.1.2⟩, by rw [h2 48 (by unfold SPB STM; omega)]; exact h1.2⟩)
    (fun σ h => by obtain ⟨a1, a2, a3, a4, a5, _⟩ := hread σ h.1.1; exact ⟨a1, a2, a3, a4, a5⟩)

  set e51 : ℤ := ((m : ℤ) - px + popN τ len) % 2 with he51
  have he01 : e51 = 0 ∨ e51 = 1 := Int.emod_two_eq_zero_or_one _
  have s5 : SHT cx.W (.asg 51 (.mod (.add (.sub (.v 27) (.v 46)) (.v 48)) (.c 2)))
      (fun σ => ((P' σ ∧ σ 48 = popN τ len) ∧ σ 49 = pf cx Tv SXf TL len τ x (NE cx.I)) ∧ σ 35 = NE cx.I)
      (fun σ => P' σ ∧ σ 49 = pf cx Tv SXf TL len τ x (NE cx.I) ∧ σ 51 = e51) 8 := by
    apply SHT.asgV (by simp [Ex.depth]); intro σ h
    obtain ⟨hH, _, _, _, _, h46⟩ := hread σ h.1.1.1.1
    have hpb := popN_bnd τ len
    have hmW : m < 2 ^ cx.W := lt_trans Nat.lt_two_pow_self (hpw m hc0)
    have hlW : len < 2 ^ cx.W := lt_trans Nat.lt_two_pow_self (hpw len hlen)
    have hmm : m + len < 2 ^ cx.W := by
      have := hRm.pw (e := 2 * cx.L) (by nlinarith); have := Nat.lt_two_pow_self (n := 2 * cx.L); omega
    have e1 := EV.sub (EV.v (W := cx.W) (r := 27) (by norm_num) (show σ 27 = (m : ℤ) from hH.rc.r27))
      (EV.v (W := cx.W) (r := 46) (by norm_num) h46) (by exact nabN (by linarith) (by linarith) hmW)
    have e2 := EV.add e1 (EV.v (W := cx.W) (r := 48) (by norm_num) h.1.1.2)
      (nabN (by linarith) (show (m : ℤ) - px + popN τ len ≤ ((m + len : ℕ) : ℤ) by push_cast; linarith) hmm)
    have e3 := EV.mod e2 (EV.c (W := cx.W) (σ := σ) (z := 2) (by rw [show (2:ℤ).natAbs = 2 from rfl]; omega))
      (by rw [← he51]; exact B01.nab he01 (by omega))
    exact ⟨by norm_num, _, e3, ⟨hP'u σ 51 _ (by unfold SHTAU; omega) (by norm_num) h.1.1.1,
      by rw [upd_ne (by norm_num)]; exact h.1.2, Function.update_self _ _ _⟩⟩
  have s6 : SHT cx.W (.asg 45 (.add (.v 45) (.mul (.sub (.c 1) (.mul (.c 2) (.v 51))) (.v 49))))
      (fun σ => P' σ ∧ σ 49 = pf cx Tv SXf TL len τ x (NE cx.I) ∧ σ 51 = e51)
      (fun σ => P σ ∧ σ 45 = h0 + termf cx Δ' d Tv SXf TL len x px τ) 10 := by
    apply SHT.asgV (by simp [Ex.depth]); intro σ h
    have e2c : EV cx.W σ (.c 2) 2 := EV.c (by rw [show (2:ℤ).natAbs = 2 from rfl]; omega)
    have em := EV.mul e2c (EV.v (W := cx.W) (r := 51) (by norm_num) h.2.2)
      (by rcases he01 with h' | h' <;> rw [h'] <;> norm_num <;> omega)
    have h1W : 1 < 2 ^ cx.W := by omega
    have es := EV.sub (EV.c1 (W := cx.W) (σ := σ) (by omega)) em
      (by rcases he01 with h' | h' <;> rw [h'] <;> simpa using h1W)
    have ept := EV.mul es (EV.v (W := cx.W) (r := 49) (by norm_num) h.2.1) (by
      rcases he01 with h' | h' <;> rw [h'] <;> simpa using hpfW)
    have ht : h0 + (1 - 2 * e51) * pf cx Tv SXf TL len τ x (NE cx.I) = h0 + termf cx Δ' d Tv SXf TL len x px τ := by
      unfold termf; rw [he51]
    refine ⟨by norm_num, _, (EV.add (EV.v (W := cx.W) (r := 45) (by norm_num) h.1.2) ept (by rw [ht]; exact hb)).eq ht,
      hPu σ 45 _ (by unfold SHTAU; omega) h.1.1, Function.update_self _ _ _⟩
  simp only [HTAU, St.seqs]
  refine (SHT.seq s1 (SHT.seq (s2.mono (fun σ h => h) (fun σ h => h) le_rfl) (SHT.seq s3 (SHT.seq s4
    (SHT.seq s5 s6))))).mono (fun σ h => h) (fun σ h => h) ?_
  unfold HTAUc; simp [BIT, P2, RA, AR, Ex.size]

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def innerf (Tv : ℕ → ℕ → ℕ → ℤ) (SXf : ℕ → ℕ) (x M : ℕ) : ℤ :=
  ∑ τ ∈ range (2 ^ (TLset cx Δ' d x M).card),
    termf cx Δ' d Tv SXf (atIn (TLset cx Δ' d x M)) (TLset cx Δ' d x M).card x
      (popN x (CS cx Δ' d 0).card) τ

def SHX (a : ℕ) : Prop := SHTAU a ∨ a = 37 ∨ a = 46 ∨ STL cx a

noncomputable def HXc (m q len N : ℕ) : ℕ := 2 + (forCost m 1 15 + (TLc m q + forCost (2 ^ len) 8 (HTAUc len N)))

theorem sum_bnd (f : ℕ → ℤ) (B : ℤ) (hf : ∀ i, |f i| ≤ B) (k : ℕ) : |∑ i ∈ range k, f i| ≤ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]; push_cast
    calc |∑ i ∈ range k, f i + f k| ≤ |∑ i ∈ range k, f i| + |f k| := abs_add_le _ _
      _ ≤ k * B + B := add_le_add ih (hf k)
      _ = (k + 1) * B := by ring

set_option maxHeartbeats 1000000 in
theorem hx_ht {C D : ℕ} (hRm : Room cx C D) (t0 x Mv : ℕ) (SXf : ℕ → ℕ) (Tv : ℕ → ℕ → ℕ → ℤ)
    (hx : x < 2 ^ (CS cx Δ' d 0).card) (hMv : Mv < 2 ^ (CS cx Δ' d 1).card)
    (hTv : ∀ p t x, 0 ≤ Tv p t x ∧ Tv p t x ≤ 2 ^ (CS cx Δ' d 0).card)
    (hSX : ∀ p < NE cx.I, SXf p < 2 ^ (CS cx Δ' d 1).card) (hbW : TBp cx Δ' d t0 cx.L < 2 ^ cx.W)
    (P : (ℕ → ℤ) → Prop) (hPF : ∀ σ1 σ, P σ1 → Fr σ1 (SHX cx) σ → P σ)
    (hread : ∀ σ, P σ → HR cx Δ' d t0 SXf Tv σ ∧ σ 36 = x ∧ σ 47 = Mv) (h0 : ℤ)
    (hb : |h0| + 2 ^ (TLset cx Δ' d x Mv).card * 2 ^ ((CS cx Δ' d 0).card * NE cx.I) < (2 : ℤ) ^ cx.W) :
    SHT cx.W HX (fun σ => P σ ∧ σ 45 = h0) (fun σ => P σ ∧ σ 45 = h0 + innerf cx Δ' d Tv SXf x Mv)
      (HXc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (TLset cx Δ' d x Mv).card (NE cx.I)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  set S := TLset cx Δ' d x Mv with hS
  set len := S.card with hlen
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hSq : S ⊆ range q := TLset_sub cx Δ' d x Mv
  have hlq : len ≤ q := by have := card_le_card hSq; simpa using this
  have hxW : x < 2 ^ cx.W := lt_trans hx (hpw m hc0)
  have hPu : ∀ σ a (z : ℤ), SHX cx a → P σ → P (Function.update σ a z) :=
    fun σ a z ha h => hPF σ _ h (Fr.rfl'.upd ha z)
  let P' : (ℕ → ℤ) → Prop := fun σ => P σ ∧ σ 45 = h0
  have hP'u : ∀ σ a (z : ℤ), SHX cx a → a ≠ 45 → P' σ → P' (Function.update σ a z) :=
    fun σ a z ha hne h => ⟨hPu σ a z ha h.1, by rw [upd_ne (Ne.symm hne)]; exact h.2⟩
  have s1 : SHT cx.W (.asg 46 (.c 0)) P' (fun σ => P' σ ∧ σ 46 = popN x 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); intro σ h
    exact ⟨by norm_num, 0, EV.c0, hP'u σ 46 0 (by unfold SHX; omega) (by norm_num) h, by simp [popN]⟩
  have s2 := fold_ht (W := cx.W) (i := 39) (r := 46) (hi := .v 27) (E := .add (.v 46) (BIT (.v 36) (P2 39)))
    m P' (popN x) (by norm_num) (by norm_num) (by norm_num) (by simp [Ex.depth])
    (by simp [BIT, P2, RA, AR, Ex.depth]) (by have := hpw 0 (by omega); omega)
    (fun σ z h => hP'u σ 39 z (by unfold SHX SHTAU; omega) (by norm_num) h)
    (fun σ z h => hP'u σ 46 z (by unfold SHX; omega) (by norm_num) h)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp only [Ex.eval]; exact (hread σ h.1).1.rc.r27⟩)
    (by
      intro i hi σ hP h39 h46
      obtain ⟨hH, h36, _⟩ := hread σ hP.1
      have bx := EV_BIT (EV.v (W := cx.W) (r := 36) (by norm_num) h36)
        (hH.rc.P2 cx Δ' d hRm (r := 39) (by norm_num) h39 (by omega)) hxW (by omega)
      have hs : popN x i + bz x i = popN x (i + 1) := by simp only [popN, sum_range_succ]
      have hb2 := popN_bnd x (i + 1)
      refine (EV.add (EV.v (by norm_num) h46) bx ?_).eq hs
      rw [hs]; exact nabN hb2.1 hb2.2 (by have := hpw m hc0; have := Nat.lt_two_pow_self (n := m); omega))
  let P'' : (ℕ → ℤ) → Prop := fun σ => P' σ ∧ σ 46 = popN x m
  have s3 := tlist_ht cx Δ' d hRm x Mv 47 ⟨by norm_num, by norm_num, by unfold STL Sl Cx.ar; omega⟩ hx hMv P''
    (fun σ1 σ h1 h2 => ⟨⟨hPF σ1 σ h1.1.1 (fun a ha => h2 a (fun h => ha (Or.inr (Or.inr (Or.inr h))))),
      by rw [h2 45 (by unfold STL Sl Cx.ar; omega)]; exact h1.1.2⟩,
      by rw [h2 46 (by unfold STL Sl Cx.ar; omega)]; exact h1.2⟩)
    (fun σ h => ⟨(hread σ h.1.1).1.rc, (hread σ h.1.1).2.1, (hread σ h.1.1).2.2⟩)

  let Q : (ℕ → ℤ) → Prop := fun σ => (P σ ∧ σ 46 = popN x m) ∧
    Arr cx 28 len (fun i => (atIn S i : ℤ)) σ ∧ σ 59 = len
  let tf : ℕ → ℤ := termf cx Δ' d Tv SXf (atIn S) len x (popN x m)
  let acc : ℕ → ℤ := fun k => h0 + ∑ τ ∈ range k, tf τ
  have hBt : ∀ τ, |tf τ| ≤ 2 ^ (m * NE cx.I) := fun τ => termf_bnd cx Δ' d Tv SXf _ _ _ _ τ hTv
  have hacc : ∀ k ≤ 2 ^ len, |acc k| < 2 ^ cx.W := by
    intro k hk
    have h1 := sum_bnd tf _ hBt k
    have h2 : (k : ℤ) * 2 ^ (m * NE cx.I) ≤ 2 ^ len * 2 ^ (m * NE cx.I) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    calc |acc k| ≤ |h0| + |∑ τ ∈ range k, tf τ| := abs_add_le _ _
      _ < 2 ^ cx.W := by linarith
  have hNl : 2 ^ len + 2 < 2 ^ cx.W := by
    have h1 : len ≤ cx.L := by omega
    have := hRm.pw (e := len + 2) (by nlinarith)
    have h4 : 2 ^ (len + 2) = 2 ^ len * 4 := by rw [pow_add]; norm_num
    have := Nat.one_le_two_pow (n := len); omega
  have s4 := foldS_ht (W := cx.W) (i := 37) (r := 45) (hi := P2 59) (B := HTAU) (Tb := HTAUc len (NE cx.I))
    (2 ^ len) Q acc (by norm_num) (by norm_num) (by simp [P2, RA, AR, Ex.depth]) hNl
    (fun σ z h => ⟨⟨hPu σ 37 z (by unfold SHX; omega) h.1.1, by rw [upd_ne (by norm_num)]; exact h.1.2⟩,
      h.2.1.upd (fun i hi => by unfold Cx.ar; omega) z, by rw [upd_ne (by norm_num)]; exact h.2.2⟩)
    (fun σ h => by
      have e := (hread σ h.1.1).1.rc.P2 cx Δ' d hRm (r := 59) (by norm_num) h.2.2 (by omega)
      exact ⟨e.1, by rw [e.2]; try push_cast⟩)
    (by
      intro τ hτ
      have hτW : τ < 2 ^ cx.W := lt_trans hτ (hpw len (by omega))
      have ht := htau_ht cx Δ' d hRm t0 τ x len (popN x m) (atIn S) SXf Tv hτW (by omega)
        (fun i hi => mem_range.1 (hSq (atIn_spec hi).1)) (fun i hi j hj h => atIn_inj' S hi hj h) hx
        (by have := popN_bnd x m; exact ⟨this.1, this.2⟩) hTv hSX hbW (fun σ => Q σ ∧ σ 37 = τ)
        (fun σ1 σ h1 h2 => ⟨⟨⟨hPF σ1 σ h1.1.1.1 (fun a ha => h2 a (fun h => ha (Or.inl h))),
            by rw [h2 46 (by unfold SHTAU SPB STM; omega)]; exact h1.1.1.2⟩,
            h1.1.2.1.fr h2 (fun i hi => by unfold SHTAU SPB STM Cx.ar; omega),
            by rw [h2 59 (by unfold SHTAU SPB STM; omega)]; exact h1.1.2.2⟩,
          by rw [h2 37 (by unfold SHTAU SPB STM; omega)]; exact h1.2⟩)
        (fun σ h => ⟨(hread σ h.1.1.1).1, h.2, h.1.2.2, h.1.2.1, (hread σ h.1.1.1).2.1, h.1.1.2⟩)
        (acc τ) (by
          have : acc τ + tf τ = acc (τ + 1) := by simp only [acc, sum_range_succ]; ring
          show (acc τ + tf τ).natAbs < 2 ^ cx.W
          rw [this]; have := hacc (τ + 1) (by omega)
          have h2 : ((acc (τ + 1)).natAbs : ℤ) < ((2 ^ cx.W : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs]; push_cast; exact this
          exact_mod_cast h2)
      refine ht.mono (fun σ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun σ h => ⟨⟨h.1.1, ?_⟩, h.1.2⟩) le_rfl
      rw [h.2]; simp only [acc, sum_range_succ]; ring)
  simp only [HX, St.seqs]
  refine (SHT.seq s1 (SHT.seq (s2.mono (fun σ h => h) (fun σ h => h.1) le_rfl)
    (SHT.seq s3 (s4.mono (fun σ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2.1, h.2.2⟩, by rw [h.1.1.2]; simp [acc]⟩)
      (fun σ h => ⟨h.1.1.1.1, by rw [h.1.2]; rfl⟩) le_rfl)))).mono (fun σ h => h) (fun σ h => h) ?_
  unfold HXc TLc; simp only [← hm, ← hq]; simp [BIT, P2, RA, AR, Ex.size]

noncomputable def Hs (Tv : ℕ → ℕ → ℕ → ℤ) (SXf : ℕ → ℕ) : ℤ :=
  ∑ x ∈ range (2 ^ (CS cx Δ' d 0).card), innerf cx Δ' d Tv SXf x (2 ^ (CS cx Δ' d 1).card - 1)

def SHS (a : ℕ) : Prop := SHX cx a ∨ a = 36 ∨ a = 47

noncomputable def HSUMc (m q N : ℕ) (len : ℕ → ℕ) : ℕ :=
  2 + (11 + forCostV (2 ^ m) 1 (fun x => HXc m q (len x) N))

theorem innerf_bnd (Tv : ℕ → ℕ → ℕ → ℤ) (SXf : ℕ → ℕ) (x M : ℕ)
    (hTv : ∀ p t x, 0 ≤ Tv p t x ∧ Tv p t x ≤ 2 ^ (CS cx Δ' d 0).card) (hM : M < 2 ^ (CS cx Δ' d 1).card) :
    |innerf cx Δ' d Tv SXf x M| ≤ 2 ^ (CS cx Δ' d 1).card * 2 ^ ((CS cx Δ' d 0).card * NE cx.I) := by
  unfold innerf
  have h1 := sum_bnd _ _ (fun τ => termf_bnd cx Δ' d Tv SXf (atIn (TLset cx Δ' d x M)) (TLset cx Δ' d x M).card x
    (popN x (CS cx Δ' d 0).card) τ hTv) (2 ^ (TLset cx Δ' d x M).card)
  have hl : (TLset cx Δ' d x M).card ≤ (CS cx Δ' d 1).card := by
    have := card_le_card (TLset_sub cx Δ' d x M); simpa using this
  have h2 : ((2 ^ (TLset cx Δ' d x M).card : ℕ) : ℤ) ≤ 2 ^ (CS cx Δ' d 1).card := by
    push_cast; exact pow_le_pow_right₀ (by norm_num) hl
  calc _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

set_option maxHeartbeats 1000000 in
theorem hsum_ht {C D : ℕ} (hRm : Room cx C D) (t0 : ℕ) (SXf : ℕ → ℕ) (Tv : ℕ → ℕ → ℕ → ℤ)
    (hTv : ∀ p t x, 0 ≤ Tv p t x ∧ Tv p t x ≤ 2 ^ (CS cx Δ' d 0).card)
    (hSX : ∀ p < NE cx.I, SXf p < 2 ^ (CS cx Δ' d 1).card) (hbW : TBp cx Δ' d t0 cx.L < 2 ^ cx.W)
    (P : (ℕ → ℤ) → Prop) (hPF : ∀ σ1 σ, P σ1 → Fr σ1 (SHS cx) σ → P σ)
    (hread : ∀ σ, P σ → HR cx Δ' d t0 SXf Tv σ) :
    SHT cx.W HSUM P (fun σ => P σ ∧ σ 45 = Hs cx Δ' d Tv SXf)
      (HSUMc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (NE cx.I)
        (fun x => (TLset cx Δ' d x (2 ^ (CS cx Δ' d 1).card - 1)).card)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  set N := NE cx.I with hN
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hPu : ∀ σ a (z : ℤ), SHS cx a → P σ → P (Function.update σ a z) :=
    fun σ a z ha h => hPF σ _ h (Fr.rfl'.upd ha z)
  have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have s1 : SHT cx.W (.asg 45 (.c 0)) P (fun σ => P σ ∧ σ 45 = 0) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); intro σ h
    exact ⟨by norm_num, 0, EV.c0, hPu σ 45 0 (by unfold SHS SHX SHTAU; omega) h, Function.update_self _ _ _⟩
  have s2 : SHT cx.W (.asg 47 (.sub (P2 28) (.c 1))) (fun σ => P σ ∧ σ 45 = 0)
      (fun σ => (P σ ∧ σ 47 = ((2 ^ q - 1 : ℕ) : ℤ)) ∧ σ 45 = 0) 11 := by
    refine (SHT.asgV (by simp [P2, RA, AR, Ex.depth]) ?_).cost_le (by simp [P2, RA, AR, Ex.size])
    intro σ h
    have hH := hread σ h.1
    have ep := hH.rc.P2 cx Δ' d hRm (r := 28) (by norm_num) hH.rc.r28 hc1
    exact ⟨by norm_num, _, EV.subN ep (EV.one (by omega)) hq1 (hpw q hc1),
      ⟨hPu σ 47 _ (by unfold SHS; omega) h.1, Function.update_self _ _ _⟩, by rw [upd_ne (by norm_num)]; exact h.2⟩
  let acc : ℕ → ℤ := fun k => ∑ x ∈ range k, innerf cx Δ' d Tv SXf x (2 ^ q - 1)
  set B : ℤ := 2 ^ q * 2 ^ (m * N) with hB
  have hBn : ∀ x, |innerf cx Δ' d Tv SXf x (2 ^ q - 1)| ≤ B := fun x =>
    innerf_bnd cx Δ' d Tv SXf x (2 ^ q - 1) hTv (by rw [← hq]; omega)
  have hbig : (2 : ℤ) ^ m * B < 2 ^ cx.W := by
    have : m + (q + m * N) ≤ 4 * cx.L ^ 2 + 64 * cx.L + 64 := by nlinarith
    have h := hRm.pw this
    have : (2 : ℤ) ^ m * B = ((2 ^ (m + (q + m * N)) : ℕ) : ℤ) := by rw [hB]; push_cast; ring
    rw [this]; exact_mod_cast h
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun x0 σ => (P σ ∧ σ 47 = ((2 ^ q - 1 : ℕ) : ℤ)) ∧ σ 45 = acc x0
  have hNm : 2 ^ m + 2 < 2 ^ cx.W := by
    have := hRm.pw (e := m + 2) (by nlinarith)
    have h4 : 2 ^ (m + 2) = 2 ^ m * 4 := by rw [pow_add]; norm_num
    have := Nat.one_le_two_pow (n := m); omega
  have s3 : SHT cx.W (St.forL 36 (.v 32) HX) (Inv 0) (fun σ => Inv (2 ^ m) σ ∧ σ 36 = 2 ^ m)
      (forCostV (2 ^ m) 1 (fun x => HXc m q (TLset cx Δ' d x (2 ^ q - 1)).card N)) := by
    refine SHT.forLV (2 ^ m) Inv _ (by norm_num) (by simp [Ex.depth]) hNm ?_ ?_ ?_ ?_
    · intro σ h
      exact ⟨⟨hPu σ 36 0 (by unfold SHS; omega) h.1.1, by rw [upd_ne (by norm_num)]; exact h.1.2⟩,
        by rw [upd_ne (by norm_num)]; exact h.2⟩
    · intro j σ _ h
      exact ⟨by norm_num [Ex.ok], by simp only [Ex.eval]; rw [(hread σ h.1.1).r32]; push_cast; rfl⟩
    · intro j σ z h
      exact ⟨⟨hPu σ 36 z (by unfold SHS; omega) h.1.1, by rw [upd_ne (by norm_num)]; exact h.1.2⟩,
        by rw [upd_ne (by norm_num)]; exact h.2⟩
    · intro x0 hx0
      have hacc : |acc x0| ≤ x0 * B := sum_bnd _ _ hBn x0
      have hl : (TLset cx Δ' d x0 (2 ^ q - 1)).card ≤ q := by
        have := card_le_card (TLset_sub cx Δ' d x0 (2 ^ q - 1)); simpa using this
      have hb : |acc x0| + 2 ^ (TLset cx Δ' d x0 (2 ^ q - 1)).card * 2 ^ (m * N) < (2 : ℤ) ^ cx.W := by
        have h1 : (2 : ℤ) ^ (TLset cx Δ' d x0 (2 ^ q - 1)).card * 2 ^ (m * N) ≤ B :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
        have h2 : ((x0 + 1 : ℕ) : ℤ) ≤ 2 ^ m := by exact_mod_cast hx0
        have hB0 : 0 ≤ B := by positivity
        have h3 : ((x0 + 1 : ℕ) : ℤ) * B ≤ 2 ^ m * B := mul_le_mul_of_nonneg_right h2 hB0
        push_cast at h3; nlinarith
      have hx := hx_ht cx Δ' d hRm t0 x0 (2 ^ q - 1) SXf Tv hx0 (by rw [← hq]; omega) hTv hSX hbW
        (fun σ => (P σ ∧ σ 47 = ((2 ^ q - 1 : ℕ) : ℤ)) ∧ σ 36 = x0)
        (fun σ1 σ h1 h2 => ⟨⟨hPF σ1 σ h1.1.1 (fun a ha => h2 a (fun h => ha (Or.inl h))),
          by rw [h2 47 (by unfold SHX SHTAU SPB STM STL Sl Cx.ar; omega)]; exact h1.1.2⟩,
          by rw [h2 36 (by unfold SHX SHTAU SPB STM STL Sl Cx.ar; omega)]; exact h1.2⟩)
        (fun σ h => ⟨hread σ h.1.1, h.2, h.1.2⟩) (acc x0) hb
      refine hx.mono (fun σ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) (fun σ h => ⟨⟨h.1.1, ?_⟩, h.1.2⟩) le_rfl
      rw [h.2]; simp only [acc, sum_range_succ]
  simp only [HSUM, St.seqs]
  refine (SHT.seq s1 (SHT.seq s2 (s3.mono (fun σ h => ⟨h.1, by rw [h.2]; simp [acc]⟩)
    (fun σ h => ⟨h.1.1.1, by rw [h.1.2]; rfl⟩) le_rfl))).mono (fun σ h => h) (fun σ h => h) ?_
  unfold HSUMc; simp only [← hm, ← hq, ← hN]; omega

end KColoringFaster.ZB
end


