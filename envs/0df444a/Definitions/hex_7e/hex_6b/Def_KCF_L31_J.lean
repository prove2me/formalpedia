-- Prove2me | Definitions.hex_7e.hex_6b.Def_KCF_L31_J
-- name    : KCF_L31_J
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:30:05.305717+00:00
-- url     : https://prove2.me/theorems/7e6ba77a-61f3-4941-a28b-fa78fde1d0a7
-- title:
--   Initialisation and output of the search
-- statement:
--   The initialisation of the search of Lemma 3.1 (reading $n$, setting $R=4L$, the free region and the offsets) and the output step writing the found coloring $(c(0),\dots,c(n-1))$ as the program output.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_4d.hex_0e.Def_KCF_L31_I

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def INIT : St :=
  .seq (.asg 40 (.rd (.v 17))) (.seq (.asg 41 (.mul (.c 4) (.v 16)))
    (.seq (.asg 43 (.add (.add (.v 18) (.v 16)) (.c 2))) (.seq (.asg 44 (.v 17))
      (.seq (.asg 47 OFF0) (.seq (.asg 77 (.c 0)) (.asg 78 (.c 0)))))))

def FIN : St := .seq (.wr (.v 18) (.v 40)) (.asg 19 (.v 18))

structure IP (cx : Ctx) (σ : ℕ → ℤ) : Prop where
  h16 : σ 16 = cx.L
  h17 : σ 17 = cx.inB
  h18 : σ 18 = cx.OB
  hin : ∀ j, j < cx.L → σ (cx.inB + j) = cx.x.getD j 0
  h40 : σ 40 = cx.I.n
  h41 : σ 41 = cx.R
  h42 : σ 42 = cx.ST
  h43 : σ 43 = cx.NB0
  h44 : σ 44 = cx.inB
  h47 : σ 47 = cx.inB + offN cx.I 0
  h77 : σ 77 = 0
  h78 : σ 78 = 0
  hz : ∀ a, cx.OB ≤ a → σ a = 0

theorem IP.bs {cx : Ctx} {σ : ℕ → ℤ} (h : IP cx σ) : BS cx σ :=
  ⟨h.h16, h.h17, h.h18, h.hin, h.h40, h.h43, h.hz _ le_rfl⟩

theorem IP.vi {cx : Ctx} {σ : ℕ → ℤ} (h : IP cx σ) (hn : 1 ≤ cx.I.n) : VI cx 0 σ := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hn1 : 1 ≤ cx.I.n * cx.I.n := Nat.mul_pos hn hn
  have hL3 : 3 ≤ cx.L := by
    have h := offN_le_len cx.I cx.I.n le_rfl
    have : cx.I.n ≤ ∑ u ∈ Finset.range cx.I.n, (1 + szN cx.I u) := by
      calc cx.I.n = ∑ u ∈ Finset.range cx.I.n, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun u _ => by omega
    unfold offN at h; omega
  refine ⟨⟨h.h16, h.h17, h.h18, h.hin, h.h40, h.h41, h.h42, h.hz _ le_rfl,
    ⟨cx.NB0, h.h43, le_rfl, fun a ha => h.hz a (by omega)⟩⟩, Nat.zero_le _, h.h47, Or.inl h.h78,
    ⟨0, 0, by rw [h.h77]; simp, by simp [sumS], by rw [h.h43]; simp, Nat.zero_le _⟩, fun _ => ⟨fun u hu => absurd hu (by omega),
      cx.inB, h.h44, by omega, ?_⟩⟩
  unfold JReg; rw [fixI_zero]
  refine ⟨fun j hj => ?_, ⟨cx.NB0, h.h43, by omega⟩, Or.inl (by omega)⟩
  rw [h.hin j (by omega), hx]

noncomputable def outOf (cx : Ctx) (σ : ℕ → ℤ) : List ℤ :=
  (List.finRange cx.I.n).map fun v : Fin cx.I.n => σ (cx.OB + 1 + (v : ℕ))

theorem outOf_length (cx : Ctx) (σ : ℕ → ℤ) : (outOf cx σ).length = cx.I.n := by
  simp [outOf]

theorem outOf_getD (cx : Ctx) (σ : ℕ → ℤ) (i : ℕ) (hi : i < cx.I.n) :
    (outOf cx σ).getD i 0 = σ (cx.OB + 1 + i) := by
  unfold outOf
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem OutOK.good {cx : Ctx} {σ : ℕ → ℤ} (h : OutOK cx σ) : IsColoringOutput cx.I (outOf cx σ) := by
  obtain ⟨c, h1, h2⟩ := h
  refine ⟨fun v => c v, ⟨fun v => ?_, fun u v ha => h2 u u.2 v v.2 ⟨u.2, v.2, ha⟩⟩, ?_⟩
  · have := (h1 v v.2).2; unfold LN at this; rwa [dif_pos v.2] at this
  · unfold outOf encColoring
    apply List.map_congr_left
    intro v _
    exact (h1 v v.2).1

theorem natAbs_lt_of (z : ℤ) (W : ℕ) (h1 : 0 ≤ z) (h2 : z < (2 : ℤ) ^ W) : z.natAbs < 2 ^ W := by
  have := Int.natAbs_of_nonneg h1
  have h3 : ((z.natAbs : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by rw [this]; push_cast; exact h2
  exact_mod_cast h3

theorem init_ht (cx : Ctx) (σ0 : ℕ → ℤ) (hRoom : Room cx) (hR4 : cx.R = 4 * cx.L)
    (h : PreS cx.x σ0 ∧ σ0 42 = cx.ST) :
    SHT cx.W INIT (· = σ0) (IP cx) INIT.cost := by
  obtain ⟨hP, h42⟩ := h
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW := room_basic cx hRoom
  have hW0 : cx.W ≠ 0 := by rintro h; rw [h] at hW; simp at hW
  have hWz : ((cx.NB0 + 4 * cx.L + 200 : ℕ) : ℤ) < (2 : ℤ) ^ cx.W := by exact_mod_cast hW
  push_cast at hWz
  obtain ⟨h16, h17, h18, hin, hz⟩ := hP
  have hLx : cx.x.length = cx.L := rfl
  have hinB' : inBase cx.L = cx.inB := rfl
  simp only [hLx, hinB'] at h16 h17 h18 hin hz
  have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
  have hrd : σ0 cx.inB = cx.I.n := by
    rw [show cx.inB = cx.inB + 0 by ring, hin 0 (by omega), hx, encList_getD_zero]
  apply SHT.of_wp (by simp [INIT, OFF0, St.dok, Ex.depth]) _ le_rfl
  intro σ hσ; subst σ
  simp only [INIT, OFF0, wp, Ex.ok, Ex.eval, Int.toNat_natCast, hrd, Function.update_self, h16, h17, h18,
    Function.update_of_ne (show (16 : ℕ) ≠ 40 by norm_num), Function.update_of_ne (show (16 : ℕ) ≠ 41 by norm_num),
    Function.update_of_ne (show (17 : ℕ) ≠ 40 by norm_num), Function.update_of_ne (show (17 : ℕ) ≠ 41 by norm_num),
    Function.update_of_ne (show (17 : ℕ) ≠ 43 by norm_num), Function.update_of_ne (show (17 : ℕ) ≠ 44 by norm_num),
    Function.update_of_ne (show (18 : ℕ) ≠ 40 by norm_num), Function.update_of_ne (show (18 : ℕ) ≠ 41 by norm_num),
    Function.update_of_ne (show (16 : ℕ) ≠ 43 by norm_num), Function.update_of_ne (show (40 : ℕ) ≠ 41 by norm_num),
    Function.update_of_ne (show (40 : ℕ) ≠ 43 by norm_num), Function.update_of_ne (show (40 : ℕ) ≠ 44 by norm_num),
    Function.update_of_ne (show (17 : ℕ) ≠ 47 by norm_num), Function.update_of_ne (show (40 : ℕ) ≠ 47 by norm_num)]
  have hnz : ((cx.I.n : ℤ) * cx.I.n) = ((cx.I.n * cx.I.n : ℕ) : ℤ) := by push_cast; ring
  simp only [hnz]
  refine ⟨by norm_num, ⟨by norm_num, by omega⟩, by norm_num,
    ⟨by simp [hW0]; omega, by norm_num, by omega⟩, by norm_num,
    ⟨⟨by norm_num, by norm_num, natAbs_lt_of _ _ (by omega) (by omega)⟩, by simp; omega,
      natAbs_lt_of _ _ (by omega) (by omega)⟩, by norm_num, by norm_num, by norm_num,
    ⟨⟨by norm_num, by simp [hW0], natAbs_lt_of _ _ (by omega) (by omega)⟩,
      ⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩, natAbs_lt_of _ _ (by omega) (by omega)⟩,
    by norm_num, by simp [hW0], by norm_num, by simp [hW0], ?_⟩
  have hR : (cx.R : ℤ) = 4 * cx.L := by rw [hR4]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.update_self, ne_eq, Function.update_apply, offN, Finset.range_zero, Finset.sum_empty]
  all_goals first
    | (intro j hj; have h1 : cx.inB + j ≠ 78 := by omega
       have h2 : cx.inB + j ≠ 77 := by omega
       have h3 : cx.inB + j ≠ 47 := by omega
       have h4 : cx.inB + j ≠ 44 := by omega
       have h5 : cx.inB + j ≠ 43 := by omega
       have h6 : cx.inB + j ≠ 41 := by omega
       have h7 : cx.inB + j ≠ 40 := by omega
       simp [h1, h2, h3, h4, h5, h6, h7, hin j hj])
    | (intro a ha; have h1 : a ≠ 78 := by omega
       have h2 : a ≠ 77 := by omega
       have h3 : a ≠ 47 := by omega
       have h4 : a ≠ 44 := by omega
       have h5 : a ≠ 43 := by omega
       have h6 : a ≠ 41 := by omega
       have h7 : a ≠ 40 := by omega
       simp [h1, h2, h3, h4, h5, h6, h7]; exact hz a (by omega))
    | (simp [h16, h17, h18, h42, hR, hOB, hNB0]; try ring)

noncomputable def gF (cx : Ctx) (σ : ℕ → ℤ) : ℝ := if OutOK cx σ then 1 else 0

theorem gF_inv16 (cx : Ctx) : Inv16 (gF cx) := by
  intro r r' h
  have hOB := (OB_ge cx).1
  unfold gF
  have e : OutOK cx r ↔ OutOK cx r' :=
    ⟨fun H => H.congr fun u _ => (h _ (by omega)).symm, fun H => H.congr fun u _ => h _ (by omega)⟩
  simp only [e]

theorem fin_ht (cx : Ctx) (σ0 : ℕ → ℤ) (hRoom : Room cx) (h18 : σ0 18 = cx.OB) (h40 : σ0 40 = cx.I.n) :
    SHT cx.W FIN (· = σ0) (fun σ => PostS cx.W (outOf cx σ0) σ) FIN.cost := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW : 4 * cx.NB0 + 200 < 2 ^ cx.W := by
    unfold Room at hRoom; have := Nat.one_le_two_pow (n := cx.E); omega
  have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
  have hWz : ((4 * cx.NB0 + 200 : ℕ) : ℤ) < (2 : ℤ) ^ cx.W := by exact_mod_cast hW
  push_cast at hWz
  apply SHT.of_wp (by simp [FIN, St.dok, Ex.depth]) _ le_rfl
  intro σ hσ; subst σ
  simp only [FIN, wp, Ex.ok, Ex.eval, h18, h40, Int.toNat_natCast]
  refine ⟨by norm_num, by norm_num, by omega, by norm_num, by norm_num, ?_⟩
  refine ⟨cx.OB, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · rw [Function.update_self, Function.update_of_ne (by omega), h18]
  · rw [outOf_length]; omega
  · rw [Function.update_of_ne (by omega), Function.update_self, outOf_length]
  · intro i hi
    rw [outOf_length] at hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), outOf_getD _ _ _ hi]

theorem fin_psht (cx : Ctx) (hRoom : Room cx) :
    PSHT cx.W (.st FIN) (fun σ => σ 18 = cx.OB ∧ σ 40 = cx.I.n)
      (fun σ => ∃ out : List ℤ, out.length ≤ cx.L ∧ PostS cx.W out σ)
      (goodPot cx.W (IsColoringOutput cx.I)) (gF cx) 0 FIN.cost := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
  apply PSHT.st _ (goodPot_inv16 _ _) (gF_inv16 cx)
  intro σ0 ⟨h18, h40⟩
  refine (fin_ht cx σ0 hRoom h18 h40).mono (fun _ h => h) ?_ le_rfl
  intro σ hP
  refine ⟨⟨outOf cx σ0, by rw [outOf_length]; omega, hP⟩, ?_⟩
  unfold gF goodPot
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨outOf cx σ0, hP, h1.good⟩ h2
  · norm_num
  · norm_num

theorem hV_le_gF (cx : Ctx) (δ : ℝ) (hδ : 0 ≤ δ) (σ : ℕ → ℤ) (h : VI cx cx.I.n σ) :
    hV cx δ cx.I.n σ ≤ gF cx σ := by
  obtain ⟨TD, m, h77, hTD, -, -⟩ := h.hTD
  have hS := sumS_le cx.I cx.I.n le_rfl
  have hLe : cx.L = (encList cx.I).length := rfl
  have hTL : (TD : ℝ) ≤ cx.L := by exact_mod_cast (show TD ≤ cx.L by omega)
  have hlin : δ * ((σ 77).toNat : ℝ) - δ * cx.L ≤ 0 := by
    rw [h77, Int.toNat_natCast]; nlinarith
  unfold hV gF
  have hG : GoodV cx cx.I.n σ → OutOK cx σ := by
    rintro ⟨h78, hLN, ⟨c', hc1, hc2⟩⟩
    obtain ⟨hpos, -⟩ := h.hJ h78
    refine ⟨fOf cx σ, fun u hu => ⟨?_, hLN u hu⟩, ?_⟩
    · unfold fOf; rw [Int.toNat_of_nonneg (hpos u hu).1]
    · intro i hi j hj ⟨hi', hj', hadj⟩
      have e : ∀ (v : Fin cx.I.n), c' v = fOf cx σ v := fun v => by
        have := hc1 v
        simp only [fixI, if_pos v.2, Finset.mem_singleton] at this
        exact this
      have := hc2 ⟨i, hi⟩ ⟨j, hj⟩ hadj
      have e1 := e ⟨i, hi⟩
      have e2 := e ⟨j, hj⟩
      exact fun hh => this (e1.trans (hh.trans e2.symm))
  split_ifs with h1 h2
  · linarith
  · exact absurd (hG h1) h2
  · linarith
  · linarith

end KColoringFaster.ListBootstrap.L31


