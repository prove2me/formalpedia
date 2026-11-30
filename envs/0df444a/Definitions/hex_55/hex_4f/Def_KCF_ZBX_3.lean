-- Prove2me | Definitions.hex_55.hex_4f.Def_KCF_ZBX_3
-- name    : KCF_ZBX_3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:40:28.284125+00:00
-- url     : https://prove2.me/theorems/554f217f-ce57-5091-88a9-79c9fe4f1524
-- title:
--   Zamir's bounded-degree list colouring: per-colour zeta tables
-- statement:
--   RAM construction of the per-colour zeta tables of Zamir's algorithm: for each colour $j$ of the palette, the table $Z_j(T,x)=\#\{V\subseteq x: \dots\}$ of independent-set counts over subsets of $U$, laid out in fresh memory blocks, specified abstractly by the structure ZTab and computed for all colours by a loop whose cost is $\sum_x 2^{|T(x)|}$ up to polynomial factors.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM-model algorithm of Theorem 3.5; it bundles definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir, Breaking the 2^n barrier for 5-coloring and 6-coloring (ICALP 2021), Theorem 1.3, as Theorem 3.5 of Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, p. 10

import Mathlib
import Definitions.hex_28.hex_af.Def_KCF_ZBX_2

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

variable (cx : Cx) (Δ' d : ℕ)

def STB (b : ℕ) (a : ℕ) : Prop :=
  (36 ≤ a ∧ a ≤ 44) ∨ (56 ≤ a ∧ a ≤ 63) ∨ Sl cx 28 a ∨
    (b ≤ a ∧ a < b + 2 ^ (CS cx Δ' d 1).card * 2 ^ (CS cx Δ' d 0).card)

noncomputable def TBLc (m q : ℕ) (len : ℕ → ℕ) : ℕ :=
  10 + (9 + (9 + (forCostV (2 ^ m) 1 (fun x => INITXc m q (len x)) +
    forCost m 1 (forCostV (2 ^ m) 1 (fun x => ZETAXc m q (len x))))))

structure ZTab (DX SX : ℕ) (Z : ℕ → ℕ → ℕ → ℤ) : Prop where
  z0 : ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
    bits t ⊆ TLset cx Δ' d x SX → Z 0 t x = g0f cx Δ' d x DX
  zz : ∀ k ≤ (CS cx Δ' d 0).card, ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
    bits t ⊆ bits SX → ¬ bits t ⊆ TLset cx Δ' d x SX → Z k t x = 0
  zm : ∀ k < (CS cx Δ' d 0).card, ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
    x.testBit k = true → Z (k + 1) t x = Z k t x + Z k t (x - 2 ^ k)
  zn : ∀ k < (CS cx Δ' d 0).card, ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
    ¬ x.testBit k = true → Z (k + 1) t x = Z k t x
  zb : ∀ k ≤ (CS cx Δ' d 0).card, ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
    0 ≤ Z k t x ∧ Z k t x ≤ 2 ^ k

theorem TLset_bits (x SX : ℕ) : TLset cx Δ' d x SX ⊆ bits SX :=
  fun s hs => mem_bits.2 (TLset_bit cx Δ' d x SX s hs)

set_option maxHeartbeats 1000000 in
theorem tbl_ht {C D : ℕ} (hRm : Room cx C D) (t0 p DX SX : ℕ) (Z : ℕ → ℕ → ℕ → ℤ)
    (hDX : DX < 2 ^ (CS cx Δ' d 0).card) (hSX : SX < 2 ^ (CS cx Δ' d 1).card)
    (hZ : ZTab cx Δ' d DX SX Z) (σ0 : ℕ → ℤ) (hRC : RC cx Δ' d σ0)
    (h32 : σ0 32 = 2 ^ (CS cx Δ' d 0).card) (h33 : σ0 33 = cx.Z + 64 * cx.L) (h53 : σ0 53 = t0)
    (h35 : σ0 35 = p) (h34 : σ0 34 = 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card))
    (hDXa : σ0 (cx.ar 26 p) = DX) (hSXa : σ0 (cx.ar 27 p) = SX) (hp : p < cx.L)
    (hbW : cx.Z + 64 * cx.L + (t0 * cx.L + p + 1) * 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card) < 2 ^ cx.W)
    (hfresh : ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
      σ0 (cx.Z + 64 * cx.L + (t0 * cx.L + p) * 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card) +
        t * 2 ^ (CS cx Δ' d 0).card + x) = 0) :
    SHT cx.W TBL (· = σ0)
      (fun σ => Fr σ0 (STB cx Δ' d (cx.Z + 64 * cx.L + (t0 * cx.L + p) *
          2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card))) σ ∧
        ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
          σ (cx.Z + 64 * cx.L + (t0 * cx.L + p) * 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card) +
            t * 2 ^ (CS cx Δ' d 0).card + x) =
          if bits t ⊆ bits SX then Z (CS cx Δ' d 0).card t x else 0)
      (TBLc (CS cx Δ' d 0).card (CS cx Δ' d 1).card (fun x => (TLset cx Δ' d x SX).card)) := by
  have hZe := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  have hNm : 2 ^ m + 2 < 2 ^ cx.W := by
    have h1 : m ≤ cx.L := by omega
    have h2 : 0 ≤ 4 * cx.L ^ 2 := Nat.zero_le _
    have := hRm.pw (e := m + 2) (by omega)
    have h4 : 2 ^ (m + 2) = 2 ^ m * 4 := by rw [pow_add]; norm_num
    have := Nat.one_le_two_pow (n := m); omega
  have hpm2 : 2 ^ (m + 2) < 2 ^ cx.W := hRm.pw (by have h2 : 0 ≤ 4 * cx.L ^ 2 := Nat.zero_le _; omega)
  set b := cx.Z + 64 * cx.L + (t0 * cx.L + p) * 2 ^ (q + m) with hbdef
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hqm : 2 ^ (q + m) = 2 ^ q * 2 ^ m := pow_add 2 q m
  have hbW' : b + 2 ^ q * 2 ^ m < 2 ^ cx.W := by
    have : b + 2 ^ (q + m) = cx.Z + 64 * cx.L + (t0 * cx.L + p + 1) * 2 ^ (q + m) := by
      rw [hbdef]; ring
    rw [← hqm]; omega
  have hb : cx.ar 64 0 ≤ b := by unfold Cx.ar; omega
  have hb64 : 64 ≤ b := by unfold Cx.ar at hb; omega
  have hcl : ∀ t x, t < 2 ^ q → x < 2 ^ m → b + t * 2 ^ m + x < b + 2 ^ q * 2 ^ m := fun t x ht hx => by
    have := Nat.mul_le_mul_right (2 ^ m) (show t + 1 ≤ 2 ^ q by omega); rw [add_mul] at this; omega
  have hSTB : ∀ a, STB cx Δ' d b a → (35 ≤ a ∧ a < 64) ∨ cx.ar 22 0 ≤ a := by
    intro a ha; rcases ha with h | h | h | h
    · left; omega
    · left; omega
    · right; unfold Sl at h; unfold Cx.ar at h ⊢; nlinarith [h.1]
    · right; unfold Cx.ar at hb ⊢; omega
  have hcSl : ∀ t x', ¬ Sl cx 28 (b + t * 2 ^ m + x') := fun t x' h => by
    unfold Sl at h; unfold Cx.ar at h hb; omega
  have hSIX : ∀ x, x < 2 ^ m → ∀ a, SIX cx Δ' d b x a → STB cx Δ' d b a := by
    intro x hx a ha; rcases ha with h | h | h | ⟨t, ht, rfl⟩
    · left; omega
    · right; left; omega
    · right; right; left; exact h
    · right; right; right; exact ⟨by omega, hcl t x ht hx⟩

  have hcol : ∀ x x', x < 2 ^ m → x' < 2 ^ m → x' ≠ x → ∀ t, ¬ SIX cx Δ' d b x (b + t * 2 ^ m + x') := by
    intro x x' hx hx' hne t h; rcases h with h | h | h | ⟨t', _, h⟩
    · omega
    · omega
    · exact hcSl t _ h
    · rw [← hm] at h
      have := cell_inj (M := 2 ^ m) (t := t) (t' := t') hx' hx (by omega); omega
  have hrd : ∀ σ, Fr σ0 (STB cx Δ' d b) σ → RC cx Δ' d σ ∧ σ 32 = 2 ^ m := fun σ h =>
    ⟨hRC.fr cx Δ' d h hSTB, by rw [h 32 (by unfold STB Sl Cx.ar; omega)]; exact h32⟩
  have hB := hRC.base
  have hpL : p < cx.L := hp

  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = Function.update σ0 56 (b : ℤ) := ⟨_, rfl⟩
  have t1 : SHT cx.W (.asg 56 BB) (· = σ0) (· = σ1) 10 := by
    refine (SHT.asgV (by simp [BB, Ex.depth]) ?_).cost_le (by simp [BB, Ex.size])
    intro σ hσ; rw [hσ]
    have e34 : σ0 34 = ((2 ^ (q + m) : ℕ) : ℤ) := by rw [h34]; push_cast; rfl
    have hL1 : t0 * cx.L + p + 1 ≤ (t0 * cx.L + p + 1) * 2 ^ (q + m) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hL2 : t0 * cx.L ≤ t0 * cx.L + p := by omega
    exact ⟨by norm_num, _, (EV.addN (EV.v (by norm_num) (show σ0 33 = ((cx.Z + 64 * cx.L : ℕ) : ℤ) by
      rw [h33]; push_cast; try ring))
      (EV.mulN (EV.addN (EV.mulN (EV.v (by norm_num) h53) (EV.v (by norm_num) hB.h16) (by omega))
        (EV.v (by norm_num) h35) (by omega)) (EV.v (by norm_num) e34) (by nlinarith)) (by omega)).eq
      (by rw [hbdef]; try push_cast; try ring), hσ1.symm⟩
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 57 (DX : ℤ) := ⟨_, rfl⟩
  have t2 : SHT cx.W (.asg 57 (RA 26 35)) (· = σ1) (· = σ2) 9 := by
    apply SHT.asgV (by simp [RA_depth]); intro σ hσ; rw [hσ]
    have hB1 : Base cx σ1 := by rw [hσ1]; exact hB.upd 56 _ (by unfold Wr; omega)
    exact ⟨by norm_num, _, EV_RA hB1 (by norm_num)
      (by rw [hσ1, upd_ne (by norm_num)]; exact h35) (by unfold Cx.ar; omega)
      (by rw [hσ1, upd_ne (by unfold Cx.ar; omega)]; exact hDXa), hσ2.symm⟩
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 58 (SX : ℤ) := ⟨_, rfl⟩
  have t3 : SHT cx.W (.asg 58 (RA 27 35)) (· = σ2) (· = σ3) 9 := by
    apply SHT.asgV (by simp [RA_depth]); intro σ hσ; rw [hσ]
    have hB2 : Base cx σ2 := by rw [hσ2, hσ1]; exact (hB.upd 56 _ (by unfold Wr; omega)).upd 57 _ (by unfold Wr; omega)
    exact ⟨by norm_num, _, EV_RA hB2 (by norm_num)
      (by rw [hσ2, upd_ne (by norm_num), hσ1, upd_ne (by norm_num)]; exact h35) (by unfold Cx.ar; omega)
      (by rw [hσ2, upd_ne (by unfold Cx.ar; omega), hσ1, upd_ne (by unfold Cx.ar; omega)]; exact hSXa), hσ3.symm⟩
  have hF3 : Fr σ0 (STB cx Δ' d b) σ3 := by
    rw [hσ3, hσ2, hσ1]
    exact ((Fr.rfl'.upd (by unfold STB; omega) _).upd (by unfold STB; omega) _).upd (by unfold STB; omega) _
  have hc3 : ∀ a, b ≤ a → σ3 a = σ0 a := fun a ha => by
    rw [hσ3, upd_ne (by omega), hσ2, upd_ne (by omega), hσ1, upd_ne (by omega)]

  let RG : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (STB cx Δ' d b) σ ∧ σ 56 = b ∧ σ 57 = DX ∧ σ 58 = SX
  have hRG : ∀ σ1 σ, RG σ1 → ∀ (S : ℕ → Prop), Fr σ1 S σ → (∀ a, S a → STB cx Δ' d b a) →
      ¬ S 56 → ¬ S 57 → ¬ S 58 → RG σ := fun σ1 σ h S hF hS h56 h57 h58 =>
    ⟨Fr.ext h.1 hF hS, by rw [hF 56 h56]; exact h.2.1, by rw [hF 57 h57]; exact h.2.2.1,
      by rw [hF 58 h58]; exact h.2.2.2⟩
  have hRG3 : RG σ3 := ⟨hF3, by rw [hσ3, upd_ne (by norm_num), hσ2, upd_ne (by norm_num), hσ1, Function.update_self],
    by rw [hσ3, upd_ne (by norm_num), hσ2, Function.update_self], by rw [hσ3, Function.update_self]⟩
  have hRGu : ∀ σ a (z : ℤ), (a = 36 ∨ a = 38) → RG σ → RG (Function.update σ a z) := fun σ a z ha h =>
    ⟨h.1.upd (by unfold STB; omega) z, by rw [upd_ne (by omega)]; exact h.2.1,
      by rw [upd_ne (by omega)]; exact h.2.2.1, by rw [upd_ne (by omega)]; exact h.2.2.2⟩
  have hSIX56 : ∀ x, ¬ SIX cx Δ' d b x 56 ∧ ¬ SIX cx Δ' d b x 57 ∧ ¬ SIX cx Δ' d b x 58 ∧ ¬ SIX cx Δ' d b x 36 ∧
      ¬ SIX cx Δ' d b x 38 := fun x =>
    ⟨by unfold SIX Sl Cx.ar; omega, by unfold SIX Sl Cx.ar; omega, by unfold SIX Sl Cx.ar; omega,
     by unfold SIX Sl Cx.ar; omega, by unfold SIX Sl Cx.ar; omega⟩
  have hcu : ∀ σ a (z : ℤ), a < 64 → ∀ t x, Function.update σ a z (b + t * 2 ^ m + x) = σ (b + t * 2 ^ m + x) :=
    fun σ a z ha t x => upd_ne (by omega)

  let Inv1 : ℕ → (ℕ → ℤ) → Prop := fun x0 σ => RG σ ∧ ∀ t < 2 ^ q, ∀ x < 2 ^ m,
    σ (b + t * 2 ^ m + x) = if x < x0 then (if bits t ⊆ bits SX then Z 0 t x else 0) else 0
  have s4 : SHT cx.W (St.forL 36 (.v 32) INITX) (· = σ3) (fun σ => Inv1 (2 ^ m) σ ∧ σ 36 = 2 ^ m)
      (forCostV (2 ^ m) 1 (fun x => INITXc m q (TLset cx Δ' d x SX).card)) := by
    refine SHT.forLV (2 ^ m) Inv1 _ (by norm_num) (by simp [Ex.depth])
      hNm ?_ ?_ ?_ ?_
    · intro σ hσ; rw [hσ]
      refine ⟨hRGu σ3 36 0 (Or.inl rfl) hRG3, fun t ht x hx => ?_⟩
      rw [hcu σ3 36 0 (by norm_num), if_neg (by omega), hc3 _ (by omega)]
      exact hfresh t ht x hx
    · intro j σ _ h
      exact ⟨by norm_num [Ex.ok], by simp only [Ex.eval, (hrd σ h.1.1).2]; push_cast; rfl⟩
    · intro j σ z h
      exact ⟨hRGu σ 36 z (Or.inl rfl) h.1, fun t ht x hx => by rw [hcu σ 36 z (by norm_num)]; exact h.2 t ht x hx⟩
    · intro x0 hx0
      refine SHT.pin ?_
      rintro σ ⟨⟨hG, hc⟩, h36⟩
      obtain ⟨hRCσ, h32σ⟩ := hrd σ hG.1
      refine (initx_ht cx Δ' d hRm x0 b DX SX hx0 hDX hSX σ hRCσ h36 hG.2.1 hG.2.2.1 hG.2.2.2 h32σ hb hbW').mono
        (fun _ h => h) ?_ le_rfl
      rintro σ' ⟨hF, hcx⟩
      refine ⟨⟨hRG σ σ' hG _ hF (hSIX x0 hx0) (hSIX56 x0).1 (hSIX56 x0).2.1 (hSIX56 x0).2.2.1, fun t ht x hx => ?_⟩,
        by rw [hF 36 (hSIX56 x0).2.2.2.1]; exact h36⟩
      by_cases hxx : x = x0
      · subst hxx
        have e1 := hc t ht x hx
        rw [if_neg (lt_irrefl _)] at e1
        rw [hcx t ht, e1, if_pos (Nat.lt_succ_self _)]
        by_cases h1 : bits t ⊆ TLset cx Δ' d x SX
        · rw [if_pos h1, if_pos (h1.trans (TLset_bits cx Δ' d x SX)), hZ.z0 t ht x hx h1]
        · rw [if_neg h1]
          by_cases h2 : bits t ⊆ bits SX
          · rw [if_pos h2, hZ.zz 0 (by omega) t ht x hx h2 h1]
          · rw [if_neg h2]
      · rw [hF _ (hcol x0 x hx0 hx hxx t), hc t ht x hx]
        by_cases h1 : x < x0
        · rw [if_pos h1, if_pos (show x < x0 + 1 by omega)]
        · rw [if_neg h1, if_neg (show ¬ x < x0 + 1 by omega)]

  let Inv2 : ℕ → (ℕ → ℤ) → Prop := fun k σ => RG σ ∧ ∀ t < 2 ^ q, ∀ x < 2 ^ m,
    σ (b + t * 2 ^ m + x) = if bits t ⊆ bits SX then Z k t x else 0
  have s5 : SHT cx.W (St.forL 38 (.v 27) (St.forL 36 (.v 32) ZETAX)) (fun σ => Inv1 (2 ^ m) σ ∧ σ 36 = 2 ^ m)
      (fun σ => Inv2 m σ ∧ σ 38 = m)
      (forCost m 1 (forCostV (2 ^ m) 1 (fun x => ZETAXc m q (TLset cx Δ' d x SX).card))) := by
    refine SHT.forL m Inv2 (Tb := forCostV (2 ^ m) 1 (fun x => ZETAXc m q (TLset cx Δ' d x SX).card))
      (by norm_num) (by simp [Ex.depth]) (by have := hpw m hc0; omega) ?_ ?_ ?_ ?_
    · rintro σ ⟨⟨hG, hc⟩, _⟩
      refine ⟨hRGu σ 38 0 (Or.inr rfl) hG, fun t ht x hx => ?_⟩
      rw [hcu σ 38 0 (by norm_num), hc t ht x hx, if_pos hx]
    · intro j σ _ h
      exact ⟨by norm_num [Ex.ok], by simp only [Ex.eval]; exact (hrd σ h.1.1).1.r27⟩
    · intro j σ z h
      exact ⟨hRGu σ 38 z (Or.inr rfl) h.1, fun t ht x hx => by rw [hcu σ 38 z (by norm_num)]; exact h.2 t ht x hx⟩
    · intro k hk
      let Inv3 : ℕ → (ℕ → ℤ) → Prop := fun x0 σ => (RG σ ∧ σ 38 = k) ∧ ∀ t < 2 ^ q, ∀ x < 2 ^ m,
        σ (b + t * 2 ^ m + x) = if bits t ⊆ bits SX then (if x < x0 then Z (k + 1) t x else Z k t x) else 0
      refine (SHT.forLV (2 ^ m) Inv3 _ (by norm_num) (by simp [Ex.depth]) hNm ?_ ?_ ?_ ?_).mono
        (fun σ h => h) ?_ le_rfl
      · rintro σ ⟨⟨hG, hc⟩, h38⟩
        refine ⟨⟨hRGu σ 36 0 (Or.inl rfl) hG, by rw [upd_ne (by norm_num)]; exact h38⟩, fun t ht x hx => ?_⟩
        rw [hcu σ 36 0 (by norm_num), hc t ht x hx]
        split_ifs <;> first | rfl | omega
      · intro j σ _ h
        exact ⟨by norm_num [Ex.ok], by simp only [Ex.eval, (hrd σ h.1.1.1).2]; push_cast; rfl⟩
      · intro j σ z h
        exact ⟨⟨hRGu σ 36 z (Or.inl rfl) h.1.1, by rw [upd_ne (by norm_num)]; exact h.1.2⟩,
          fun t ht x hx => by rw [hcu σ 36 z (by norm_num)]; exact h.2 t ht x hx⟩
      · intro x0 hx0
        refine SHT.pin ?_
        rintro σ ⟨⟨⟨hG, h38⟩, hc⟩, h36⟩
        obtain ⟨hRCσ, h32σ⟩ := hrd σ hG.1
        have hval : x0.testBit k = true → ∀ t < 2 ^ q,
            (σ (b + t * 2 ^ m + x0) + σ (b + t * 2 ^ m + (x0 - 2 ^ k))).natAbs < 2 ^ cx.W := by
          intro hbit t ht
          have hxk : 2 ^ k ≤ x0 := Nat.ge_two_pow_of_testBit hbit
          have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have e1 := hc t ht x0 hx0
          have e2 := hc t ht (x0 - 2 ^ k) (by omega)
          rw [if_neg (lt_irrefl _)] at e1
          rw [if_pos (show x0 - 2 ^ k < x0 by omega)] at e2
          have b1 := hZ.zb k (by omega) t ht x0 hx0
          have b2 := hZ.zb (k + 1) (by omega) t ht (x0 - 2 ^ k) (by rw [← hm]; omega)
          have hk2 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
          have hkm : (2 : ℤ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          have hm2 : ((2 ^ (m + 2) : ℕ) : ℤ) = 4 * 2 ^ m := by push_cast; ring
          rw [e1, e2]
          apply nabN (B := 2 ^ (m + 2)) _ _ hpm2
          · split_ifs <;> linarith [b1.1, b2.1]
          · rw [hm2]; split_ifs <;> linarith [b1.2, b2.2]
        refine (zetax_ht cx Δ' d hRm x0 b SX k hx0 hk hSX σ hRCσ h36 h38 hG.2.1 hG.2.2.2 h32σ hb hbW'
          hval).mono (fun _ h => h) ?_ le_rfl
        rintro σ' ⟨hF, hcx⟩
        refine ⟨⟨⟨hRG σ σ' hG _ hF (hSIX x0 hx0) (hSIX56 x0).1 (hSIX56 x0).2.1 (hSIX56 x0).2.2.1,
          by rw [hF 38 (hSIX56 x0).2.2.2.2]; exact h38⟩, fun t ht x hx => ?_⟩,
          by rw [hF 36 (hSIX56 x0).2.2.2.1]; exact h36⟩
        by_cases hxx : x = x0
        · subst hxx
          have e1 := hc t ht x hx
          rw [if_neg (lt_irrefl _)] at e1
          rw [hcx t ht, if_pos (Nat.lt_succ_self _)]
          by_cases hbit : x.testBit k = true
          · have hxk : 2 ^ k ≤ x := Nat.ge_two_pow_of_testBit hbit
            have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            by_cases h1 : bits t ⊆ TLset cx Δ' d x SX
            · have h2 : bits t ⊆ bits SX := h1.trans (TLset_bits cx Δ' d x SX)
              have e2 := hc t ht (x - 2 ^ k) (by omega)
              rw [if_pos (show x - 2 ^ k < x by omega), if_pos h2] at e2
              rw [if_pos ⟨hbit, h1⟩, e1, e2, if_pos h2, if_pos h2, hZ.zm k hk t ht x hx hbit,
                hZ.zn k hk t ht (x - 2 ^ k) (by rw [← hm]; omega) (by rw [testBit_sub_two_pow hbit]; simp)]
            · rw [if_neg (fun h => h1 h.2), e1]
              by_cases h2 : bits t ⊆ bits SX
              · rw [if_pos h2, if_pos h2, hZ.zz k (by omega) t ht x hx h2 h1, hZ.zz (k + 1) (by omega) t ht x hx h2 h1]
              · rw [if_neg h2, if_neg h2]
          · rw [if_neg (fun h => hbit h.1), e1]
            by_cases h2 : bits t ⊆ bits SX
            · rw [if_pos h2, if_pos h2, hZ.zn k hk t ht x hx hbit]
            · rw [if_neg h2, if_neg h2]
        · rw [hF _ (hcol x0 x hx0 hx hxx t), hc t ht x hx]
          by_cases h1 : x < x0
          · rw [if_pos h1, if_pos (show x < x0 + 1 by omega)]
          · rw [if_neg h1, if_neg (show ¬ x < x0 + 1 by omega)]
      · rintro σ ⟨⟨⟨hG, h38⟩, hc⟩, _⟩
        refine ⟨⟨hG, fun t ht x hx => ?_⟩, h38⟩
        rw [hc t ht x hx, if_pos hx]
  simp only [TBL, St.seqs]
  refine (SHT.seq t1 (SHT.seq t2 (SHT.seq t3 (SHT.seq s4 s5)))).mono (fun σ h => h) ?_ ?_
  · rintro σ ⟨⟨hG, hc⟩, _⟩
    exact ⟨hG.1, hc⟩
  · unfold TBLc; simp only [← hm, ← hq]; omega

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB
open KColoringFaster.IE (bits mem_bits bits_subset_range testBit_sub_two_pow)

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def TB0 (t0 : ℕ) : ℕ :=
  cx.Z + 64 * cx.L + t0 * cx.L * 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card)

noncomputable def TBp (t0 p : ℕ) : ℕ :=
  cx.Z + 64 * cx.L + (t0 * cx.L + p) * 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card)

def STABS (t0 : ℕ) (a : ℕ) : Prop :=
  (35 ≤ a ∧ a ≤ 44) ∨ (56 ≤ a ∧ a ≤ 63) ∨ Sl cx 28 a ∨
    (TB0 cx Δ' d t0 ≤ a ∧ a < TBp cx Δ' d t0 (NE cx.I))

noncomputable def TABc (m q : ℕ) (SXf : ℕ → ℕ) (N : ℕ) : ℕ :=
  forCostV N 1 (fun p => 1 + 8 + (TBLc m q (fun x => (TLset cx Δ' d x (SXf p)).card) + 0 + 2))

set_option maxHeartbeats 1000000 in
theorem tables_ht {C D : ℕ} (hRm : Room cx C D) (t0 : ℕ) (DXf SXf : ℕ → ℕ) (Z : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hDX : ∀ p < NE cx.I, DXf p < 2 ^ (CS cx Δ' d 0).card) (hSX : ∀ p < NE cx.I, SXf p < 2 ^ (CS cx Δ' d 1).card)
    (hZ : ∀ p < NE cx.I, IsFirst cx.I p → ZTab cx Δ' d (DXf p) (SXf p) (Z p)) (σ0 : ℕ → ℤ) (hRC : RC cx Δ' d σ0)
    (h23 : σ0 23 = NE cx.I)
    (h32 : σ0 32 = 2 ^ (CS cx Δ' d 0).card) (h33 : σ0 33 = cx.Z + 64 * cx.L) (h53 : σ0 53 = t0)
    (h34 : σ0 34 = 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card))
    (hF : Arr cx 13 (NE cx.I) (firstf cx) σ0)
    (hDXa : Arr cx 26 (NE cx.I) (fun p => (DXf p : ℤ)) σ0) (hSXa : Arr cx 27 (NE cx.I) (fun p => (SXf p : ℤ)) σ0)
    (hbW : TBp cx Δ' d t0 cx.L < 2 ^ cx.W)
    (hfresh : ∀ a, TB0 cx Δ' d t0 ≤ a → σ0 a = 0) :
    SHT cx.W TABLES (· = σ0)
      (fun σ => Fr σ0 (STABS cx Δ' d t0) σ ∧
        ∀ p < NE cx.I, IsFirst cx.I p → ∀ t < 2 ^ (CS cx Δ' d 1).card, ∀ x < 2 ^ (CS cx Δ' d 0).card,
          σ (TBp cx Δ' d t0 p + t * 2 ^ (CS cx Δ' d 0).card + x) =
            if bits t ⊆ bits (SXf p) then Z p (CS cx Δ' d 0).card t x else 0)
      (TABc cx Δ' d (CS cx Δ' d 0).card (CS cx Δ' d 1).card SXf (NE cx.I)) := by
  have hZe := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hc0 := CS_card_le cx Δ' d 0; have hc1 := CS_card_le cx Δ' d 1
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  set N := NE cx.I with hN
  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have hqm : 2 ^ (q + m) = 2 ^ q * 2 ^ m := pow_add 2 q m
  have hTBp : ∀ p, TBp cx Δ' d t0 p = TB0 cx Δ' d t0 + p * 2 ^ (q + m) := fun p => by
    unfold TBp TB0; rw [← hm, ← hq]; ring
  have hTBmono : ∀ p p', p ≤ p' → TBp cx Δ' d t0 p ≤ TBp cx Δ' d t0 p' := fun p p' h => by
    rw [hTBp, hTBp]; have := Nat.mul_le_mul_right (2 ^ (q + m)) h; omega
  have hTB0 : cx.ar 64 0 ≤ TB0 cx Δ' d t0 := by unfold TB0 Cx.ar; omega
  have hTBs : ∀ p, TBp cx Δ' d t0 p + 2 ^ q * 2 ^ m = TBp cx Δ' d t0 (p + 1) := fun p => by
    rw [hTBp, hTBp, ← hqm]; ring
  have hTB00 : TBp cx Δ' d t0 0 = TB0 cx Δ' d t0 := by rw [hTBp]; simp
  have hTBge : ∀ p, TB0 cx Δ' d t0 ≤ TBp cx Δ' d t0 p := fun p => hTB00 ▸ hTBmono 0 p (Nat.zero_le _)
  have hcl : ∀ p t x, t < 2 ^ q → x < 2 ^ m → TBp cx Δ' d t0 p + t * 2 ^ m + x < TBp cx Δ' d t0 (p + 1) :=
    fun p t x ht hx => by
    have := Nat.mul_le_mul_right (2 ^ m) (show t + 1 ≤ 2 ^ q by omega); rw [add_mul] at this
    rw [hTBp, hTBp, add_mul, one_mul, hqm]; omega
  have hSTABS : ∀ a, STABS cx Δ' d t0 a → (35 ≤ a ∧ a < 64) ∨ cx.ar 22 0 ≤ a := by
    intro a ha; rcases ha with h | h | h | h
    · left; omega
    · left; omega
    · right; unfold Sl at h; unfold Cx.ar at h ⊢; nlinarith [h.1]
    · right; unfold Cx.ar at hTB0 ⊢; omega
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun p0 σ => Fr σ0 (STABS cx Δ' d t0) σ ∧
    (∀ a, TBp cx Δ' d t0 p0 ≤ a → σ a = σ0 a) ∧
    ∀ p < p0, IsFirst cx.I p → ∀ t < 2 ^ q, ∀ x < 2 ^ m,
      σ (TBp cx Δ' d t0 p + t * 2 ^ m + x) = if bits t ⊆ bits (SXf p) then Z p m t x else 0
  have hInvu : ∀ p0 σ (z : ℤ), Inv p0 σ → Inv p0 (Function.update σ 35 z) := by
    intro p0 σ z ⟨h1, h2, h3⟩
    refine ⟨h1.upd (by unfold STABS; omega) z, fun a ha => ?_, fun p hp hf t ht x hx => ?_⟩
    · rw [upd_ne (by have := hTBmono 0 p0 (Nat.zero_le _); rw [hTBp] at this; unfold Cx.ar at hTB0; omega)]
      exact h2 a ha
    · rw [upd_ne (by have := hTBmono 0 p (Nat.zero_le _); rw [hTBp] at this; unfold Cx.ar at hTB0; omega)]
      exact h3 p hp hf t ht x hx
  refine (SHT.forLV N Inv _ (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_).mono
    (fun σ h => h) ?_ le_rfl
  · intro σ hσ; rw [hσ]
    exact hInvu 0 σ0 0 ⟨Fr.rfl', fun a _ => rfl, fun p hp => absurd hp (by omega)⟩
  · intro j σ _ h
    exact ⟨by norm_num [Ex.ok], by simp only [Ex.eval]; rw [h.1 23 (by unfold STABS Sl Cx.ar TB0; omega)]; exact h23⟩
  · intro j σ z h; exact hInvu j σ z h
  · intro p0 hp0
    refine SHT.pin ?_
    rintro σ ⟨⟨hFr, hab, hdone⟩, h35⟩
    have hRCσ := hRC.fr cx Δ' d hFr hSTABS
    have rd : ∀ a, a < 35 ∨ (45 ≤ a ∧ a < 56) ∨ (cx.ar 11 0 ≤ a ∧ a < cx.ar 28 0) → σ a = σ0 a := fun a ha =>
      hFr a (by unfold STABS Sl; unfold Cx.ar at ha ⊢; unfold TB0; omega)
    have hfa := hF p0 hp0
    have ef : EV cx.W σ (RA 13 35) (firstf cx p0) :=
      EV_RA hRCσ.base (by norm_num) h35 (by unfold Cx.ar; omega)
        ((rd _ (Or.inr (Or.inr (by unfold Cx.ar; omega)))).trans hfa)
    refine (SHT.ite (T1 := TBLc m q (fun x => (TLset cx Δ' d x (SXf p0)).card)) (T2 := 0)
      (by simp [Ex.depth]) (by simp [RA_depth])
      (fun σ' h => ⟨(EV.c1 (W := cx.W) (σ := σ') (by omega)).1, by rw [h]; exact ef.1⟩) ?_ ?_).cost_le
      (by simp [RA, AR, Ex.size])
    · refine SHT.pin ?_
      rintro σ' ⟨hσ', hc⟩
      rw [hσ'] at hc
      simp only [Ex.eval] at hc; rw [ef.2] at hc
      have hfst : IsFirst cx.I p0 := by
        unfold firstf at hc; split_ifs at hc with h; exact h; norm_num at hc
      have hbW' : cx.Z + 64 * cx.L + (t0 * cx.L + p0 + 1) * 2 ^ (q + m) < 2 ^ cx.W := by
        have e : cx.Z + 64 * cx.L + (t0 * cx.L + p0 + 1) * 2 ^ (q + m) = TBp cx Δ' d t0 (p0 + 1) := by
          unfold TBp; rw [← hm, ← hq]; ring
        rw [e]; exact lt_of_le_of_lt (hTBmono _ _ (by omega)) hbW
      have hfr : ∀ t < 2 ^ q, ∀ x < 2 ^ m,
          σ (cx.Z + 64 * cx.L + (t0 * cx.L + p0) * 2 ^ (q + m) + t * 2 ^ m + x) = 0 := by
        intro t ht x hx
        have e : cx.Z + 64 * cx.L + (t0 * cx.L + p0) * 2 ^ (q + m) = TBp cx Δ' d t0 p0 := by
          unfold TBp; rw [← hm, ← hq]
        rw [e, hab _ (by omega), hfresh _ (by rw [hTBp] at *; omega)]
      have tb := tbl_ht cx Δ' d hRm t0 p0 (DXf p0) (SXf p0) (Z p0) (hDX p0 hp0) (hSX p0 hp0)
        (hZ p0 hp0 hfst) σ hRCσ (by rw [rd 32 (by omega)]; exact h32) (by rw [rd 33 (by omega)]; exact h33)
        (by rw [rd 53 (by omega)]; exact h53) h35 (by rw [rd 34 (by omega)]; exact h34)
        (by rw [rd _ (Or.inr (Or.inr (by unfold Cx.ar; omega)))]; exact hDXa p0 hp0)
        (by rw [rd _ (Or.inr (Or.inr (by unfold Cx.ar; omega)))]; exact hSXa p0 hp0) (by omega) hbW' hfr
      refine (tb.mono (fun _ h => h.trans hσ') ?_ le_rfl)
      rintro σ'' ⟨hF2, hc2⟩
      have e : cx.Z + 64 * cx.L + (t0 * cx.L + p0) * 2 ^ (q + m) = TBp cx Δ' d t0 p0 := by
        unfold TBp; rw [← hm, ← hq]
      rw [e] at hF2 hc2
      have hblk : ∀ a, STB cx Δ' d (TBp cx Δ' d t0 p0) a → a < TB0 cx Δ' d t0 ∨
          (TBp cx Δ' d t0 p0 ≤ a ∧ a < TBp cx Δ' d t0 (p0 + 1)) := by
        intro a ha; rcases ha with h | h | h | h
        · left; unfold Cx.ar at hTB0; omega
        · left; unfold Cx.ar at hTB0; omega
        · left; unfold Sl at h; unfold Cx.ar at h hTB0; nlinarith [h.2]
        · right; exact ⟨h.1, by rw [← hTBs]; exact h.2⟩
      refine ⟨⟨Fr.ext hFr hF2 (fun a ha => ?_), fun a ha => ?_, fun p hp hf t ht x hx => ?_⟩, ?_⟩
      · rcases ha with h | h | h | h
        · left; omega
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right
          simp only [← hm, ← hq] at h
          have := hTBge p0; have := hTBmono (p0 + 1) N (by omega); have := hTBs p0
          exact ⟨by omega, show a < TBp cx Δ' d t0 N by omega⟩
      · rw [hF2 a (fun h => by
          have := hTBge p0; have := hTBmono p0 (p0 + 1) (by omega)
          rcases hblk a h with h' | h' <;> omega)]
        exact hab a (le_trans (hTBmono p0 (p0 + 1) (by omega)) ha)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp' | rfl
        · rw [hF2 _ (fun h => by
            have := hcl p t x ht hx; have := hTBmono (p + 1) p0 (by omega); have := hTBge p
            rcases hblk _ h with h' | h' <;> omega)]
          exact hdone p hp' hf t ht x hx
        · exact hc2 t ht x hx
      · rw [hF2 35 (by unfold STB Sl Cx.ar; omega)]; exact h35
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ' ⟨hσ', hc⟩
      rw [hσ'] at hc ⊢
      simp only [Ex.eval] at hc; rw [ef.2] at hc
      have hfst : ¬ IsFirst cx.I p0 := by
        intro h; unfold firstf at hc; rw [if_pos h] at hc; exact hc le_rfl
      refine ⟨⟨hFr, fun a ha => hab a (le_trans (hTBmono p0 (p0 + 1) (by omega)) ha),
        fun p hp hf t ht x hx => ?_⟩, h35⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp' | rfl
      · exact hdone p hp' hf t ht x hx
      · exact absurd hf hfst
  · rintro σ ⟨⟨hFr, _, hdone⟩, _⟩
    exact ⟨hFr, hdone⟩

end KColoringFaster.ZB
end


