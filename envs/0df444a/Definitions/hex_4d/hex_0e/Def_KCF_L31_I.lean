-- Prove2me | Definitions.hex_4d.hex_0e.Def_KCF_L31_I
-- name    : KCF_L31_I
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:24:11.273215+00:00
-- url     : https://prove2.me/theorems/4d0e6fb1-4359-4ae7-accb-af3ca6e934fc
-- title:
--   Brute force for small instances
-- statement:
--   Exhaustive search over all choices $c(v)\in L(v)$ by mixed-radix enumeration, used when $n<n_0$: it outputs a proper list coloring whenever one exists, in time $\mathrm{poly}(L)\cdot L^{n}$.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_e4.hex_f6.Def_KCF_L31_H

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def PP (s : ℕ → ℕ) (u : ℕ) : ℕ := ∏ v ∈ Finset.range u, s v

def menc (s d : ℕ → ℕ) (n : ℕ) : ℕ := ∑ u ∈ Finset.range n, d u * PP s u

def mdig (s : ℕ → ℕ) (idx u : ℕ) : ℕ := idx / PP s u % s u

theorem PP_succ (s : ℕ → ℕ) (u : ℕ) : PP s (u + 1) = PP s u * s u := by
  simp [PP, Finset.prod_range_succ]

theorem PP_pos (s : ℕ → ℕ) (n : ℕ) (h : ∀ u < n, 0 < s u) : 0 < PP s n := by
  unfold PP; exact Finset.prod_pos fun u hu => h u (Finset.mem_range.mp hu)

theorem menc_lt (s d : ℕ → ℕ) : ∀ n, (∀ u < n, d u < s u) → menc s d n < PP s n
  | 0, _ => by simp [menc, PP]
  | n + 1, h => by
    have ih := menc_lt s d n (fun u hu => h u (by omega))
    have hd := h n (by omega)
    rw [menc, Finset.sum_range_succ, ← menc, PP_succ]
    have : d n * PP s n + PP s n ≤ PP s n * s n := by
      rw [mul_comm (PP s n)]; nlinarith
    omega

theorem PP_dvd (s : ℕ → ℕ) (u n : ℕ) (h : u < n) : PP s u * s u ∣ PP s n := by
  rw [← PP_succ]
  unfold PP
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr h)

theorem mdig_menc (s d : ℕ → ℕ) : ∀ n, (∀ u < n, d u < s u) → ∀ u < n, mdig s (menc s d n) u = d u
  | 0, _, u, hu => absurd hu (by omega)
  | n + 1, h, u, hu => by
    have hlt := menc_lt s d n (fun v hv => h v (by omega))
    have hpos : ∀ v < n + 1, 0 < s v := fun v hv => by have := h v hv; omega
    rw [menc, Finset.sum_range_succ, ← menc]
    rcases Nat.lt_or_ge u n with hun | hun
    · obtain ⟨Q, hQ⟩ := PP_dvd s u n hun
      have hPu := PP_pos s u (fun v hv => hpos v (by omega))
      unfold mdig
      rw [hQ, show d n * (PP s u * s u * Q) = PP s u * (d n * s u * Q) by ring,
        Nat.add_mul_div_left _ _ hPu, show d n * s u * Q = s u * (d n * Q) by ring,
        Nat.add_mul_mod_self_left]
      exact mdig_menc s d n (fun v hv => h v (by omega)) u hun
    · have hun' : u = n := by omega
      subst hun'
      have hPn := PP_pos s u (fun v hv => hpos v (by omega))
      unfold mdig
      rw [show menc s d u + d u * PP s u = menc s d u + PP s u * d u by ring,
        Nat.add_mul_div_left _ _ hPn, Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (h u (by omega))

theorem PP_le (s : ℕ → ℕ) (L : ℕ) : ∀ j, (∀ u < j, s u ≤ L) → PP s j ≤ L ^ j
  | 0, _ => by simp [PP]
  | j + 1, h => by
    rw [PP_succ, pow_succ]
    exact Nat.mul_le_mul (PP_le s L j (fun u hu => h u (by omega))) (h j (by omega))

def OFF0 : Ex := .add (.add (.v 17) (.c 1)) (.mul (.v 40) (.v 40))

def PRODB : St := .seq (.asg 71 (.rd (.v 57)))
  (.seq (.asg 54 (.mul (.v 54) (.v 71))) (.asg 57 (.add (.add (.v 57) (.c 1)) (.v 71))))

def PROD : St := .seq (.asg 54 (.c 1)) (.seq (.asg 57 OFF0) (St.forL 58 (.v 40) PRODB))

def DECB : St := .seq (.asg 71 (.rd (.v 57))) (.seq (.asg 72 (.mod (.v 56) (.v 71)))
  (.seq (.asg 56 (.div (.v 56) (.v 71))) (.seq (.wr (.add (.v 43) (.v 58))
    (.rd (.add (.add (.v 57) (.c 1)) (.v 72)))) (.asg 57 (.add (.add (.v 57) (.c 1)) (.v 71))))))

def DEC : St := .seq (.asg 56 (.v 55)) (.seq (.asg 57 OFF0) (St.forL 58 (.v 40) DECB))

def ADJ : Ex := .add (.add (.add (.v 17) (.c 1)) (.mul (.v 58) (.v 40))) (.v 79)

def CHKB : St := St.ifEq (.rd ADJ) (.c 1)
  (St.ifEq (.rd (.add (.v 43) (.v 58))) (.rd (.add (.v 43) (.v 79))) (.asg 59 (.c 0)) .skip) .skip

def CHK : St := .seq (.asg 59 (.c 1)) (St.forL 58 (.v 40) (St.forL 79 (.v 40) CHKB))

def COPY : St := St.forL 58 (.v 40) (.wr (.add (.add (.v 18) (.c 1)) (.v 58)) (.rd (.add (.v 43) (.v 58))))

def UPD : St := .ite (.v 59) (.c 0) .skip (.ite (.v 69) (.c 0) (.seq COPY (.asg 69 (.c 1))) .skip)

def BFBODY : St := .seq DEC (.seq CHK UPD)

def BF : St := .seq PROD (.seq (.asg 69 (.c 0)) (St.forL 55 (.v 54) BFBODY))

structure BS (cx : Ctx) (σ : ℕ → ℤ) : Prop where
  h16 : σ 16 = cx.L
  h17 : σ 17 = cx.inB
  h18 : σ 18 = cx.OB
  hin : ∀ j, j < cx.L → σ (cx.inB + j) = cx.x.getD j 0
  h40 : σ 40 = cx.I.n
  h43 : σ 43 = cx.NB0
  hOB : σ cx.OB = 0

theorem BS.transfer {cx : Ctx} {σ0 σ : ℕ → ℤ} (h : BS cx σ0)
    (hfr : ∀ a, (a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 40 ∨ a = 43 ∨ (cx.inB ≤ a ∧ a ≤ cx.OB)) → σ a = σ0 a) :
    BS cx σ := by
  have hOB : cx.OB = cx.inB + cx.L := rfl
  refine ⟨?_, ?_, ?_, fun j hj => ?_, ?_, ?_, ?_⟩
  · rw [hfr 16 (by omega)]; exact h.h16
  · rw [hfr 17 (by omega)]; exact h.h17
  · rw [hfr 18 (by omega)]; exact h.h18
  · rw [hfr _ (by omega)]; exact h.hin j hj
  · rw [hfr 40 (by omega)]; exact h.h40
  · rw [hfr 43 (by omega)]; exact h.h43
  · rw [hfr _ (by omega)]; exact h.hOB

def BRoom (cx : Ctx) : Prop := cx.L ^ cx.I.n + cx.NB0 + 4 * cx.L + 200 < 2 ^ cx.W

theorem ctx_basic (cx : Ctx) : 80 ≤ cx.OB ∧ cx.inB = 16 * cx.L + 64 ∧ cx.OB = cx.inB + cx.L ∧
    cx.NB0 = cx.OB + cx.L + 2 ∧ 1 ≤ cx.L ∧ cx.L = (encList cx.I).length ∧
    1 + cx.I.n * cx.I.n ≤ cx.L ∧ cx.x = encList cx.I := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := OB_ge cx
  exact ⟨h1, h2, h3, h4, h5, rfl, nn_le_len cx.I, rfl⟩

theorem BS.transfer' {cx : Ctx} {σ0 σ : ℕ → ℤ} (h : BS cx σ0)
    (hfr : ∀ a, (16 ≤ a ∧ a < 44) ∨ (cx.inB ≤ a ∧ a ≤ cx.OB) → σ a = σ0 a) : BS cx σ :=
  h.transfer fun a ha => hfr a (by omega)

theorem BRoom.W0 {cx : Ctx} (hB : BRoom cx) : cx.W ≠ 0 := by
  rintro h; unfold BRoom at hB; rw [h] at hB; simp at hB

theorem off0_eval (cx : Ctx) (σ : ℕ → ℤ) (h : BS cx σ) (hB : BRoom cx) :
    OFF0.eval σ = ((cx.inB + offN cx.I 0 : ℕ) : ℤ) ∧ OFF0.ok cx.W σ := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW0 := hB.W0
  unfold BRoom at hB
  simp only [OFF0, Ex.eval, Ex.ok, h.h17, h.h40, offN, Finset.range_zero, Finset.sum_empty]
  refine ⟨by push_cast; ring, ⟨⟨by norm_num, by simp [hW0], ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩⟩
  · rw [show (cx.inB : ℤ) + 1 = ((cx.inB + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
  · rw [show (cx.I.n : ℤ) * cx.I.n = ((cx.I.n * cx.I.n : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    omega
  · rw [show (cx.inB : ℤ) + 1 + cx.I.n * cx.I.n = ((cx.inB + 1 + cx.I.n * cx.I.n : ℕ) : ℤ) by
      push_cast; ring, Int.natAbs_natCast]; omega

theorem szN_le_L (cx : Ctx) (u : ℕ) (hu : u < cx.I.n) : szN cx.I u ≤ cx.L := by
  have := offN_succ_le_len cx.I u hu; show _ ≤ (encList cx.I).length; omega

theorem PP_le_L (cx : Ctx) (j : ℕ) (hj : j ≤ cx.I.n) : PP (szN cx.I) j ≤ cx.L ^ cx.I.n := by
  obtain ⟨-, -, -, -, hL1, -⟩ := ctx_basic cx
  exact (PP_le _ cx.L j (fun u hu => szN_le_L cx u (by omega))).trans (Nat.pow_le_pow_right hL1 hj)

theorem BS.size {cx : Ctx} {σ : ℕ → ℤ} (h : BS cx σ) (u : ℕ) (hu : u < cx.I.n) :
    σ (cx.inB + offN cx.I u) = szN cx.I u := by
  have := offN_succ_le_len cx.I u hu
  rw [h.hin _ (by show _ < (encList cx.I).length; omega)]
  exact encList_size cx.I u hu

theorem BS.col {cx : Ctx} {σ : ℕ → ℤ} (h : BS cx σ) (u k : ℕ) (hu : u < cx.I.n) (hk : k < szN cx.I u) :
    σ (cx.inB + offN cx.I u + 1 + k) = colN cx.I u k := by
  have := offN_succ_le_len cx.I u hu
  rw [show cx.inB + offN cx.I u + 1 + k = cx.inB + (offN cx.I u + 1 + k) by ring,
    h.hin _ (by show _ < (encList cx.I).length; omega)]
  exact encList_col cx.I u k hu hk

def PX (a : ℕ) : Prop := a = 54 ∨ a = 57 ∨ a = 58 ∨ a = 71

noncomputable def adr (cx : Ctx) (j : ℕ) : ℕ := cx.inB + offN cx.I j

theorem adr_succ (cx : Ctx) (j : ℕ) : adr cx (j + 1) = adr cx j + 1 + szN cx.I j := by
  simp only [adr, offN_succ]; ring

theorem adr_lt (cx : Ctx) (j : ℕ) (hj : j < cx.I.n) : adr cx j + 1 + szN cx.I j ≤ cx.OB := by
  have := offN_succ_le_len cx.I j hj
  have hOB : cx.OB = cx.inB + cx.L := rfl
  have hL : cx.L = (encList cx.I).length := rfl
  unfold adr; omega

theorem adr_ge (cx : Ctx) (j : ℕ) : cx.inB + 1 ≤ adr cx j := by
  unfold adr offN; omega

theorem BS.size' {cx : Ctx} {σ : ℕ → ℤ} (h : BS cx σ) (u : ℕ) (hu : u < cx.I.n) :
    σ (adr cx u) = szN cx.I u := h.size u hu

theorem BS.col' {cx : Ctx} {σ : ℕ → ℤ} (h : BS cx σ) (u k : ℕ) (hu : u < cx.I.n) (hk : k < szN cx.I u) :
    σ (adr cx u + 1 + k) = colN cx.I u k := h.col u k hu hk

theorem prod_ht (cx : Ctx) (σ0 : ℕ → ℤ) (h : BS cx σ0) (hB : BRoom cx) :
    SHT cx.W PROD (· = σ0) (fun σ => (∀ a, ¬ PX a → σ a = σ0 a) ∧ σ 54 = PP (szN cx.I) cx.I.n)
      (2 + (OFF0.size + 1 + forCost cx.I.n 1 PRODB.cost)) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW0 := hB.W0
  have hB' := hB
  unfold BRoom at hB'
  obtain ⟨e0, ok0⟩ := off0_eval cx σ0 h hB
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => (∀ a, ¬ PX a → σ a = σ0 a) ∧
    σ 54 = ((PP (szN cx.I) j : ℕ) : ℤ) ∧ σ 57 = ((adr cx j : ℕ) : ℤ)
  have hloop : SHT cx.W (St.forL 58 (.v 40) PRODB) (Inv 0) (fun σ => Inv cx.I.n σ ∧ σ 58 = cx.I.n)
      (forCost cx.I.n 1 PRODB.cost) := by
    have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
    apply SHT.forL cx.I.n Inv (by norm_num) (by simp [Ex.depth]) (by have := Nat.one_le_pow cx.I.n cx.L hL1; omega)
      (fun σ hσ => ⟨fun a ha => by rw [Function.update_of_ne (by simp only [PX] at ha; omega)]; exact hσ.1 a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hσ.1 40 (by simp [PX])]; exact h.h40⟩)
      (fun j σ z hσ => ⟨fun a ha => by rw [Function.update_of_ne (by simp only [PX] at ha; omega)]; exact hσ.1 a ha,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2⟩)
    intro j hj
    apply SHT.of_wp (by simp [PRODB, St.dok, Ex.depth]) _ le_rfl
    rintro σ ⟨⟨hfr, h54, h57⟩, h58⟩
    have hal := adr_lt cx j hj
    have hag := adr_ge cx j
    have hs3 : σ ((adr cx j : ℕ) : ℤ).toNat = szN cx.I j := by
      rw [Int.toNat_natCast, hfr _ (by simp only [PX]; omega)]; exact h.size' j hj
    have hPP := PP_le_L cx (j + 1) (by omega)
    rw [PP_succ] at hPP
    simp only [PRODB, wp, Ex.ok, Ex.eval, h57, hs3, Function.update_self,
      Function.update_of_ne (show (54 : ℕ) ≠ 71 by norm_num), Function.update_of_ne (show (57 : ℕ) ≠ 71 by norm_num),
      Function.update_of_ne (show (57 : ℕ) ≠ 54 by norm_num), Function.update_of_ne (show (71 : ℕ) ≠ 54 by norm_num), h54]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, by norm_num, ⟨by norm_num, by norm_num, ?_⟩, by norm_num,
      ⟨⟨by norm_num, by simp [hW0], ?_⟩, by norm_num, ?_⟩, ⟨fun a ha => ?_, ?_, ?_⟩, ?_⟩
    · rw [← Nat.cast_mul, Int.natAbs_natCast]; omega
    · rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, Int.natAbs_natCast]; omega
    · rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, ← Nat.cast_add, Int.natAbs_natCast]; omega
    · simp only [PX] at ha
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hfr a (by simp only [PX]; omega)
    · rw [Function.update_of_ne (by norm_num), Function.update_self, PP_succ]; push_cast; ring
    · rw [Function.update_self, adr_succ]; push_cast; ring
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
        Function.update_of_ne (by norm_num)]; exact h58
  have e0' : OFF0.eval σ0 = ((adr cx 0 : ℕ) : ℤ) := e0
  have h1 : SHT cx.W (.asg 54 (.c 1)) (· = σ0) (fun σ => (∀ a, a ≠ 54 → σ a = σ0 a) ∧ σ 54 = 1) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst σ
    exact ⟨by norm_num, by simp [Ex.ok, hW0], fun a ha => Function.update_of_ne ha _ _, by simp [Ex.eval]⟩
  have h2 : SHT cx.W (.asg 57 OFF0) (fun σ => (∀ a, a ≠ 54 → σ a = σ0 a) ∧ σ 54 = 1) (Inv 0)
      (OFF0.size + 1) := by
    apply SHT.asg (by simp [OFF0, Ex.depth])
    rintro σ ⟨hfr, h54⟩
    have hev : ∀ e : Ex, e = OFF0 → e.eval σ = e.eval σ0 ∧ (e.ok cx.W σ ↔ e.ok cx.W σ0) := by
      rintro e rfl
      simp [OFF0, Ex.eval, Ex.ok, hfr 17 (by norm_num), hfr 40 (by norm_num)]
    obtain ⟨hev1, hev2⟩ := hev OFF0 rfl
    refine ⟨by norm_num, hev2.mpr ok0, fun a ha => ?_, ?_, ?_⟩
    · simp only [PX] at ha
      rw [Function.update_of_ne (by omega)]; exact hfr a (by omega)
    · rw [Function.update_of_ne (by norm_num), h54]; simp [PP]
    · rw [Function.update_self, hev1, e0']
  refine (h1.seq (h2.seq hloop)).mono (fun _ h => h) (fun σ (hσ : Inv cx.I.n σ ∧ σ 58 = cx.I.n) =>
    ⟨hσ.1.1, hσ.1.2.1⟩) ?_
  omega

theorem s_pos_of_PP (s : ℕ → ℕ) (n : ℕ) (h : 0 < PP s n) (u : ℕ) (hu : u < n) : 0 < s u := by
  rcases Nat.eq_zero_or_pos (s u) with h0 | h0
  · obtain ⟨Q, hQ⟩ := PP_dvd s u n hu
    rw [h0, mul_zero, zero_mul] at hQ; omega
  · exact h0

def DX (a : ℕ) : Prop := a = 56 ∨ a = 57 ∨ a = 58 ∨ a = 71 ∨ a = 72

theorem dec_ht (cx : Ctx) (σ0 : ℕ → ℤ) (h : BS cx σ0) (hB : BRoom cx) (idx : ℕ) (hidx : σ0 55 = idx)
    (hlt : idx < PP (szN cx.I) cx.I.n) :
    SHT cx.W DEC (· = σ0) (fun σ => (∀ a, ¬ DX a → (a < cx.NB0 ∨ cx.NB0 + cx.I.n ≤ a) → σ a = σ0 a) ∧
      ∀ u < cx.I.n, σ (cx.NB0 + u) = colN cx.I u (mdig (szN cx.I) idx u))
      (2 + (OFF0.size + 1 + forCost cx.I.n 1 DECB.cost)) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW0 := hB.W0
  have hB' := hB
  unfold BRoom at hB'
  have hPPL := PP_le_L cx cx.I.n le_rfl
  have hspos := s_pos_of_PP (szN cx.I) cx.I.n (by omega)
  obtain ⟨e0, ok0⟩ := off0_eval cx σ0 h hB
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ =>
    (∀ a, ¬ DX a → (a < cx.NB0 ∨ cx.NB0 + j ≤ a) → σ a = σ0 a) ∧
    σ 56 = ((idx / PP (szN cx.I) j : ℕ) : ℤ) ∧ σ 57 = ((adr cx j : ℕ) : ℤ) ∧
    ∀ u < j, σ (cx.NB0 + u) = colN cx.I u (mdig (szN cx.I) idx u)
  have hloop : SHT cx.W (St.forL 58 (.v 40) DECB) (Inv 0) (fun σ => Inv cx.I.n σ ∧ σ 58 = cx.I.n)
      (forCost cx.I.n 1 DECB.cost) := by
    have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
    apply SHT.forL cx.I.n Inv (by norm_num) (by simp [Ex.depth]) (by have := Nat.one_le_pow cx.I.n cx.L hL1; omega)
      (fun σ hσ => ⟨fun a ha ha' => by rw [Function.update_of_ne (by simp only [DX] at ha; omega)]; exact hσ.1 a ha ha',
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2.1,
        fun u hu => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2.2 u hu⟩)
      (fun j σ _ hσ => ⟨by simp [Ex.ok], by
        simp only [Ex.eval]; rw [hσ.1 40 (by simp [DX]) (by omega)]; exact h.h40⟩)
      (fun j σ z hσ => ⟨fun a ha ha' => by rw [Function.update_of_ne (by simp only [DX] at ha; omega)]; exact hσ.1 a ha ha',
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.1,
        by rw [Function.update_of_ne (by norm_num)]; exact hσ.2.2.1,
        fun u hu => by rw [Function.update_of_ne (by omega)]; exact hσ.2.2.2 u hu⟩)
    intro j hj
    apply SHT.of_wp (by simp [DECB, St.dok, Ex.depth]) _ le_rfl
    rintro σ ⟨⟨hfr, h56, h57, hcol⟩, h58⟩
    have hal := adr_lt cx j hj
    have hag := adr_ge cx j
    have hsj := hspos j hj
    set sj := szN cx.I j with hsjdef
    set md := mdig (szN cx.I) idx j with hmd
    have hmdlt : md < sj := Nat.mod_lt _ hsj
    have hs3 : σ ((adr cx j : ℕ) : ℤ).toNat = sj := by
      rw [Int.toNat_natCast, hfr _ (by simp only [DX]; omega) (by omega)]; exact h.size' j hj
    have hs4 : σ (adr cx j) = sj := by rw [← hs3, Int.toNat_natCast]
    have hm : ((idx / PP (szN cx.I) j : ℕ) : ℤ) % (sj : ℤ) = (md : ℤ) := by
      rw [← Int.natCast_mod]; rfl
    have hd : ((idx / PP (szN cx.I) j : ℕ) : ℤ) / (sj : ℤ) = ((idx / PP (szN cx.I) (j + 1) : ℕ) : ℤ) := by
      rw [← Int.natCast_div, PP_succ, Nat.div_div_eq_div_mul]
    have hta : ((adr cx j : ℕ) : ℤ) + 1 + (md : ℤ) = ((adr cx j + 1 + md : ℕ) : ℤ) := by push_cast; ring
    have hcv : σ (adr cx j + 1 + md) = colN cx.I j md := by
      rw [hfr _ (by simp only [DX]; omega) (by omega)]; exact h.col' j md hj hmdlt
    have h43 : σ 43 = cx.NB0 := by rw [hfr 43 (by simp [DX]) (by omega)]; exact h.h43
    have hwa : (cx.NB0 : ℤ) + (j : ℤ) = ((cx.NB0 + j : ℕ) : ℤ) := by push_cast; ring
    have hidxle : idx / PP (szN cx.I) j ≤ idx := Nat.div_le_self _ _
    have hmdle : md ≤ idx / PP (szN cx.I) j := Nat.mod_le _ _
    simp only [DECB, wp, Ex.ok, Ex.eval, h57, hs4, h56, h43, h58, hm, hd, hta, hwa, Int.toNat_natCast,
      Function.update_self, Function.update_of_ne (show (56 : ℕ) ≠ 71 by norm_num),
      Function.update_of_ne (show (56 : ℕ) ≠ 72 by norm_num), Function.update_of_ne (show (57 : ℕ) ≠ 71 by norm_num),
      Function.update_of_ne (show (57 : ℕ) ≠ 72 by norm_num), Function.update_of_ne (show (57 : ℕ) ≠ 56 by norm_num),
      Function.update_of_ne (show (71 : ℕ) ≠ 72 by norm_num), Function.update_of_ne (show (71 : ℕ) ≠ 56 by norm_num),
      Function.update_of_ne (show (72 : ℕ) ≠ 56 by norm_num), Function.update_of_ne (show (43 : ℕ) ≠ 56 by norm_num),
      Function.update_of_ne (show (43 : ℕ) ≠ 72 by norm_num), Function.update_of_ne (show (43 : ℕ) ≠ 71 by norm_num),
      Function.update_of_ne (show (58 : ℕ) ≠ 56 by norm_num), Function.update_of_ne (show (58 : ℕ) ≠ 72 by norm_num),
      Function.update_of_ne (show (58 : ℕ) ≠ 71 by norm_num),
      Function.update_of_ne (show adr cx j + 1 + md ≠ 56 by omega), Function.update_of_ne (show adr cx j + 1 + md ≠ 72 by omega),
      Function.update_of_ne (show adr cx j + 1 + md ≠ 71 by omega), hcv,
      Function.update_of_ne (show (57 : ℕ) ≠ cx.NB0 + j by omega),
      Function.update_of_ne (show (71 : ℕ) ≠ cx.NB0 + j by omega)]
    have hid1 : idx / PP (szN cx.I) (j + 1) ≤ idx := Nat.div_le_self _ _
    have hc1 : ((adr cx j : ℕ) : ℤ) + 1 = ((adr cx j + 1 : ℕ) : ℤ) := by push_cast; ring
    have hc2 : ((adr cx j : ℕ) : ℤ) + 1 + (sj : ℤ) = ((adr cx j + 1 + sj : ℕ) : ℤ) := by push_cast; ring
    have hsjL : sj ≤ cx.L := szN_le_L cx j hj
    refine ⟨by norm_num, ⟨by norm_num, by exact_mod_cast (show 16 ≤ adr cx j by omega)⟩, by norm_num,
      ⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩, by norm_num,
      ⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩,
      ⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩,
      ⟨⟨⟨by norm_num, by simp [hW0], by rw [hc1, Int.natAbs_natCast]; omega⟩, by norm_num,
        by simp only [Int.natAbs_natCast]; omega⟩, by exact_mod_cast (show 16 ≤ adr cx j + 1 + md by omega)⟩,
      by exact_mod_cast (show 16 ≤ cx.NB0 + j by omega), by norm_num,
      ⟨⟨by norm_num, by simp [hW0], by rw [hc1, Int.natAbs_natCast]; omega⟩, by norm_num,
        by rw [hc2, Int.natAbs_natCast]; omega⟩, ⟨fun a ha ha' => ?_, ?_, ?_, fun u hu => ?_⟩, ?_⟩
    · simp only [DX] at ha
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hfr a (by simp only [DX]; omega) (by omega)
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self, hc2, adr_succ]
    · rcases Nat.lt_or_ge u j with h' | h'
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hcol u h'
      · rw [show u = j by omega, Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by omega), Function.update_of_ne (by norm_num),
        Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]
      exact h58
  have e0' : OFF0.eval σ0 = ((adr cx 0 : ℕ) : ℤ) := e0
  have h1 : SHT cx.W (.asg 56 (.v 55)) (· = σ0) (fun σ => (∀ a, a ≠ 56 → σ a = σ0 a) ∧ σ 56 = idx) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst σ
    exact ⟨by norm_num, by simp [Ex.ok], fun a ha => Function.update_of_ne ha _ _, by simp [Ex.eval, hidx]⟩
  have h2 : SHT cx.W (.asg 57 OFF0) (fun σ => (∀ a, a ≠ 56 → σ a = σ0 a) ∧ σ 56 = idx) (Inv 0)
      (OFF0.size + 1) := by
    apply SHT.asg (by simp [OFF0, Ex.depth])
    rintro σ ⟨hfr, h56⟩
    have hev : ∀ e : Ex, e = OFF0 → e.eval σ = e.eval σ0 ∧ (e.ok cx.W σ ↔ e.ok cx.W σ0) := by
      rintro e rfl
      simp [OFF0, Ex.eval, Ex.ok, hfr 17 (by norm_num), hfr 40 (by norm_num)]
    obtain ⟨hev1, hev2⟩ := hev OFF0 rfl
    refine ⟨by norm_num, hev2.mpr ok0, fun a ha _ => ?_, ?_, ?_, fun u hu => absurd hu (by omega)⟩
    · simp only [DX] at ha
      rw [Function.update_of_ne (by omega)]; exact hfr a (by omega)
    · rw [Function.update_of_ne (by norm_num), h56]; simp [PP]
    · rw [Function.update_self, hev1, e0']
  refine (h1.seq (h2.seq hloop)).mono (fun _ h => h) (fun σ (hσ : Inv cx.I.n σ ∧ σ 58 = cx.I.n) =>
    ⟨hσ.1.1, hσ.1.2.2.2⟩) ?_
  omega

def adjN (I : ListInstance) (i j : ℕ) : Prop := ∃ (hi : i < I.n) (hj : j < I.n), I.G.Adj ⟨i, hi⟩ ⟨j, hj⟩

theorem BS.adj {cx : Ctx} {σ : ℕ → ℤ} (h : BS cx σ) (i j : ℕ) (hi : i < cx.I.n) (hj : j < cx.I.n) :
    σ (cx.inB + (1 + i * cx.I.n + j)) = if adjN cx.I i j then 1 else 0 := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have : i * cx.I.n + j < cx.I.n * cx.I.n := by nlinarith
  rw [h.hin _ (by omega), hx, encList_adj cx.I i j hi hj]
  by_cases ha : cx.I.G.Adj ⟨i, hi⟩ ⟨j, hj⟩
  · rw [if_pos ha, if_pos ⟨hi, hj, ha⟩]
  · rw [if_neg ha, if_neg (fun ⟨_, _, h'⟩ => ha h')]

def CX (a : ℕ) : Prop := a = 58 ∨ a = 59 ∨ a = 79

def okP (I : ListInstance) (c : ℕ → ℤ) (i0 j0 : ℕ) : Prop :=
  (∀ i < i0, ∀ j < I.n, adjN I i j → c i ≠ c j) ∧ (∀ j < j0, adjN I i0 j → c i0 ≠ c j)

theorem chkb_ht (cx : Ctx) (σ0 : ℕ → ℤ) (h : BS cx σ0) (hB : BRoom cx) (c : ℕ → ℤ)
    (hc : ∀ u < cx.I.n, σ0 (cx.NB0 + u) = c u) (i j : ℕ) (hi : i < cx.I.n) (hj : j < cx.I.n) :
    SHT cx.W CHKB
      (fun σ => ((∀ a, ¬ CX a → σ a = σ0 a) ∧ σ 58 = i ∧ (σ 59 = 0 ∨ σ 59 = 1) ∧
        (σ 59 = 1 ↔ okP cx.I c i j)) ∧ σ 79 = j)
      (fun σ => ((∀ a, ¬ CX a → σ a = σ0 a) ∧ σ 58 = i ∧ (σ 59 = 0 ∨ σ 59 = 1) ∧
        (σ 59 = 1 ↔ okP cx.I c i (j + 1))) ∧ σ 79 = j) CHKB.cost := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW0 := hB.W0
  have hB' := hB
  unfold BRoom at hB'
  have hin : i * cx.I.n + j < cx.I.n * cx.I.n := by nlinarith
  have hin2 : i * cx.I.n ≤ cx.I.n * cx.I.n := by nlinarith
  have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
  apply SHT.of_wp (by simp [CHKB, St.ifEq, St.dok, ADJ, Ex.depth]) _ le_rfl
  rintro σ ⟨⟨hfr, h58, h59, hok⟩, h79⟩
  have h17 : σ 17 = cx.inB := by rw [hfr 17 (by simp [CX])]; exact h.h17
  have h40 : σ 40 = cx.I.n := by rw [hfr 40 (by simp [CX])]; exact h.h40
  have h43 : σ 43 = cx.NB0 := by rw [hfr 43 (by simp [CX])]; exact h.h43
  have hADJ : ADJ.eval σ = ((cx.inB + (1 + i * cx.I.n + j) : ℕ) : ℤ) := by
    simp only [ADJ, Ex.eval, h17, h58, h40, h79]; push_cast; ring
  have hADJok : ADJ.ok cx.W σ := by
    simp only [ADJ, Ex.ok, Ex.eval, h17, h58, h40, h79]
    refine ⟨⟨⟨by norm_num, by simp [hW0], ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_⟩, by norm_num, ?_⟩
    · rw [show (cx.inB : ℤ) + 1 = ((cx.inB + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
    · rw [← Nat.cast_mul, Int.natAbs_natCast]; omega
    · rw [show (cx.inB : ℤ) + 1 + (i : ℤ) * cx.I.n = ((cx.inB + 1 + i * cx.I.n : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]; omega
    · rw [show (cx.inB : ℤ) + 1 + (i : ℤ) * cx.I.n + j = ((cx.inB + 1 + i * cx.I.n + j : ℕ) : ℤ) by
        push_cast; ring, Int.natAbs_natCast]; omega
  have hbit : σ (ADJ.eval σ).toNat = if adjN cx.I i j then 1 else 0 := by
    rw [hADJ, Int.toNat_natCast, hfr (cx.inB + (1 + i * cx.I.n + j)) (by simp only [CX]; omega)]
    exact h.adj i j hi hj
  have hci : σ (σ 43 + σ 58).toNat = c i := by
    rw [h43, h58, ← Nat.cast_add, Int.toNat_natCast, hfr (cx.NB0 + i) (by simp only [CX]; omega)]; exact hc i hi
  have hcj : σ (σ 43 + σ 79).toNat = c j := by
    rw [h43, h79, ← Nat.cast_add, Int.toNat_natCast, hfr (cx.NB0 + j) (by simp only [CX]; omega)]; exact hc j hj
  have h43ok : ((cx.NB0 : ℤ) + (i : ℤ)).natAbs < 2 ^ cx.W ∧ ((cx.NB0 : ℤ) + (j : ℤ)).natAbs < 2 ^ cx.W := by
    constructor <;> (rw [← Nat.cast_add, Int.natAbs_natCast]; omega)

  have hkeep : (adjN cx.I i j → c i ≠ c j) →
      ((∀ a, ¬ CX a → σ a = σ0 a) ∧ σ 58 = i ∧ (σ 59 = 0 ∨ σ 59 = 1) ∧
        (σ 59 = 1 ↔ okP cx.I c i (j + 1))) ∧ σ 79 = j := by
    intro hne
    refine ⟨⟨hfr, h58, h59, hok.trans ?_⟩, h79⟩
    unfold okP
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j' hj' => by
        rcases Nat.lt_or_ge j' j with h' | h'
        · exact h2 j' h'
        · rw [show j' = j by omega]; exact hne⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j' hj' => h2 j' (by omega)⟩
  have hzero : adjN cx.I i j → c i = c j →
      ((∀ a, ¬ CX a → Function.update σ 59 0 a = σ0 a) ∧ Function.update σ 59 0 58 = i ∧
        (Function.update σ 59 0 59 = 0 ∨ Function.update σ 59 0 59 = 1) ∧
        (Function.update σ 59 0 59 = 1 ↔ okP cx.I c i (j + 1))) ∧ Function.update σ 59 0 79 = j := by
    intro ha he
    refine ⟨⟨fun a ha' => ?_, by rw [Function.update_of_ne (by norm_num)]; exact h58,
      Or.inl (by rw [Function.update_self]), ?_⟩, by rw [Function.update_of_ne (by norm_num)]; exact h79⟩
    · rw [Function.update_of_ne (by simp only [CX] at ha'; omega)]; exact hfr a ha'
    · rw [Function.update_self]
      constructor
      · intro h0; norm_num at h0
      · rintro ⟨-, h2⟩; exact absurd he (h2 j (by omega) ha)
  have hoi : (σ 43 + σ 58).natAbs < 2 ^ cx.W ∧ 16 ≤ σ 43 + σ 58 := by
    rw [h43, h58]; exact ⟨h43ok.1, by omega⟩
  have hoj : (σ 43 + σ 79).natAbs < 2 ^ cx.W ∧ 16 ≤ σ 43 + σ 79 := by
    rw [h43, h79]; exact ⟨h43ok.2, by omega⟩
  have h16a : 16 ≤ ADJ.eval σ := by
    rw [hADJ]; exact_mod_cast (show 16 ≤ cx.inB + (1 + i * cx.I.n + j) by omega)
  simp only [CHKB, St.ifEq, wp, Ex.ok, Ex.eval, hbit, hci, hcj]
  refine ⟨⟨hADJok, h16a⟩, by simp [hW0], fun hle => ⟨by simp [hW0], ⟨hADJok, h16a⟩, fun hge =>
    ⟨⟨⟨by norm_num, by norm_num, hoi.1⟩, hoi.2⟩, ⟨⟨by norm_num, by norm_num, hoj.1⟩, hoj.2⟩, fun hle2 =>
      ⟨⟨⟨by norm_num, by norm_num, hoj.1⟩, hoj.2⟩, ⟨⟨by norm_num, by norm_num, hoi.1⟩, hoi.2⟩,
        fun hge2 => ⟨by norm_num, by simp, hzero ?_ (le_antisymm hle2 hge2)⟩, fun hn => hkeep ?_⟩,
      fun hn => hkeep ?_⟩, fun hn => hkeep ?_⟩, fun hn => hkeep ?_⟩
  · by_contra hn; rw [if_neg hn] at hge; norm_num at hge
  · intro _ he; exact hn (le_of_eq he.symm)
  · intro _ he; exact hn (le_of_eq he)
  · intro ha; rw [if_pos ha] at hn; norm_num at hn
  · intro ha; rw [if_pos ha] at hn; norm_num at hn

theorem okP_next (I : ListInstance) (c : ℕ → ℤ) (i : ℕ) : okP I c i I.n ↔ okP I c (i + 1) 0 := by
  unfold okP
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i' hi' => ?_, fun j hj => absurd hj (by omega)⟩
    rcases Nat.lt_or_ge i' i with h' | h'
    · exact h1 i' h'
    · rw [show i' = i by omega]; exact h2
  · rintro ⟨h1, -⟩
    exact ⟨fun i' hi' => h1 i' (by omega), h1 i (by omega)⟩

def CHKc (cx : Ctx) : ℕ := 2 + forCost cx.I.n 1 (forCost cx.I.n 1 CHKB.cost)

theorem chk_ht (cx : Ctx) (σ0 : ℕ → ℤ) (h : BS cx σ0) (hB : BRoom cx) (c : ℕ → ℤ)
    (hc : ∀ u < cx.I.n, σ0 (cx.NB0 + u) = c u) :
    SHT cx.W CHK (· = σ0) (fun σ => (∀ a, ¬ CX a → σ a = σ0 a) ∧ (σ 59 = 0 ∨ σ 59 = 1) ∧
      (σ 59 = 1 ↔ ∀ i < cx.I.n, ∀ j < cx.I.n, adjN cx.I i j → c i ≠ c j)) (CHKc cx) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW0 := hB.W0
  have hB' := hB
  unfold BRoom at hB'
  have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
  have hNW : cx.I.n + 2 < 2 ^ cx.W := by have := Nat.one_le_pow cx.I.n cx.L hL1; omega
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun i σ => (∀ a, ¬ CX a → σ a = σ0 a) ∧ (σ 59 = 0 ∨ σ 59 = 1) ∧
    (σ 59 = 1 ↔ okP cx.I c i 0)
  have hbody : ∀ i, i < cx.I.n → SHT cx.W (St.forL 79 (.v 40) CHKB) (fun σ => Inv i σ ∧ σ 58 = i)
      (fun σ => Inv (i + 1) σ ∧ σ 58 = i) (forCost cx.I.n 1 CHKB.cost) := by
    intro i hi
    let InvI : ℕ → (ℕ → ℤ) → Prop := fun j σ => (∀ a, ¬ CX a → σ a = σ0 a) ∧ σ 58 = i ∧
      (σ 59 = 0 ∨ σ 59 = 1) ∧ (σ 59 = 1 ↔ okP cx.I c i j)
    refine (SHT.forL cx.I.n InvI (by norm_num) (by simp [Ex.depth]) hNW ?_ ?_ ?_
      (fun j hj => chkb_ht cx σ0 h hB c hc i j hi hj)).mono (fun _ h => h) ?_ le_rfl
    · rintro σ ⟨⟨hfr, h59, hok⟩, h58⟩
      refine ⟨fun a ha => ?_, by rw [Function.update_of_ne (by norm_num)]; exact h58,
        by rw [Function.update_of_ne (by norm_num)]; exact h59, by rw [Function.update_of_ne (by norm_num)]; exact hok⟩
      rw [Function.update_of_ne (by simp only [CX] at ha; omega)]; exact hfr a ha
    · intro j σ _ hσ
      exact ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hσ.1 40 (by simp [CX])]; exact h.h40⟩
    · rintro j σ z ⟨hfr, h58, h59, hok⟩
      refine ⟨fun a ha => ?_, by rw [Function.update_of_ne (by norm_num)]; exact h58,
        by rw [Function.update_of_ne (by norm_num)]; exact h59, by rw [Function.update_of_ne (by norm_num)]; exact hok⟩
      rw [Function.update_of_ne (by simp only [CX] at ha; omega)]; exact hfr a ha
    · rintro σ ⟨⟨hfr, h58, h59, hok⟩, -⟩
      exact ⟨⟨hfr, h59, hok.trans (okP_next cx.I c i)⟩, h58⟩
  have h1 : SHT cx.W (.asg 59 (.c 1)) (· = σ0) (Inv 0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    intro σ hσ; subst σ
    refine ⟨by norm_num, by simp [Ex.ok, hW0], fun a ha => ?_, Or.inr (by simp [Ex.eval]), ?_⟩
    · rw [Function.update_of_ne (by simp only [CX] at ha; omega)]
    · simp only [Function.update_self, Ex.eval, true_iff]
      exact ⟨fun i hi => absurd hi (by omega), fun j hj => absurd hj (by omega)⟩
  have h2 : SHT cx.W (St.forL 58 (.v 40) (St.forL 79 (.v 40) CHKB)) (Inv 0)
      (fun σ => Inv cx.I.n σ ∧ σ 58 = cx.I.n) (forCost cx.I.n 1 (forCost cx.I.n 1 CHKB.cost)) := by
    refine SHT.forL cx.I.n Inv (by norm_num) (by simp [Ex.depth]) hNW ?_ ?_ ?_ hbody
    · rintro σ ⟨hfr, h59, hok⟩
      refine ⟨fun a ha => ?_, by rw [Function.update_of_ne (by norm_num)]; exact h59,
        by rw [Function.update_of_ne (by norm_num)]; exact hok⟩
      rw [Function.update_of_ne (by simp only [CX] at ha; omega)]; exact hfr a ha
    · intro j σ _ hσ
      exact ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hσ.1 40 (by simp [CX])]; exact h.h40⟩
    · rintro j σ z ⟨hfr, h59, hok⟩
      refine ⟨fun a ha => ?_, by rw [Function.update_of_ne (by norm_num)]; exact h59,
        by rw [Function.update_of_ne (by norm_num)]; exact hok⟩
      rw [Function.update_of_ne (by simp only [CX] at ha; omega)]; exact hfr a ha
  refine (h1.seq h2).mono (fun _ h => h) ?_ le_rfl
  rintro σ ⟨⟨hfr, h59, hok⟩, -⟩
  refine ⟨hfr, h59, hok.trans ⟨fun h' => h'.1, fun h' => ⟨h', fun j hj => absurd hj (by omega)⟩⟩⟩

theorem copy_ht (cx : Ctx) (σ0 : ℕ → ℤ) (h : BS cx σ0) (hB : BRoom cx) :
    SHT cx.W COPY (· = σ0) (fun σ => (∀ a, a ≠ 58 → (a ≤ cx.OB ∨ cx.OB + 1 + cx.I.n ≤ a) → σ a = σ0 a) ∧
      ∀ u < cx.I.n, σ (cx.OB + 1 + u) = σ0 (cx.NB0 + u)) (forCost cx.I.n 1 (5 + 4 + 1)) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW0 := hB.W0
  have hB' := hB
  unfold BRoom at hB'
  have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
  have hNW : cx.I.n + 2 < 2 ^ cx.W := by have := Nat.one_le_pow cx.I.n cx.L hL1; omega
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ =>
    (∀ a, a ≠ 58 → (a ≤ cx.OB ∨ cx.OB + 1 + j ≤ a) → σ a = σ0 a) ∧
    ∀ u < j, σ (cx.OB + 1 + u) = σ0 (cx.NB0 + u)
  refine (SHT.forL cx.I.n Inv (by norm_num) (by simp [Ex.depth]) hNW ?_ ?_ ?_ ?_).mono (fun _ h => h)
    (fun σ hσ => hσ.1) le_rfl
  · intro σ hσ; subst σ
    exact ⟨fun a ha _ => Function.update_of_ne ha _ _, fun u hu => absurd hu (by omega)⟩
  · intro j σ _ hσ
    exact ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hσ.1 40 (by norm_num) (by omega)]; exact h.h40⟩
  · rintro j σ z ⟨hfr, hc⟩
    exact ⟨fun a ha ha' => by rw [Function.update_of_ne ha]; exact hfr a ha ha',
      fun u hu => by rw [Function.update_of_ne (by omega)]; exact hc u hu⟩
  · intro j hj
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hfr, hc⟩, h58⟩
    have h18 : σ 18 = cx.OB := by rw [hfr 18 (by norm_num) (by omega)]; exact h.h18
    have h43 : σ 43 = cx.NB0 := by rw [hfr 43 (by norm_num) (by omega)]; exact h.h43
    have hv : σ (cx.NB0 + j) = σ0 (cx.NB0 + j) := hfr _ (by omega) (by omega)
    simp only [wp, Ex.ok, Ex.eval, h18, h43, h58]
    have e1 : ((cx.OB : ℤ) + 1 + (j : ℤ)) = ((cx.OB + 1 + j : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((cx.NB0 : ℤ) + (j : ℤ)) = ((cx.NB0 + j : ℕ) : ℤ) := by push_cast; ring
    have e3 : ((cx.OB : ℤ) + 1) = ((cx.OB + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3, Int.toNat_natCast, Int.toNat_natCast]
    simp only [Int.natAbs_natCast]
    refine ⟨⟨⟨by norm_num, by simp [hW0], by omega⟩, by norm_num, by omega⟩, ⟨⟨by norm_num, by norm_num, by omega⟩,
      by omega⟩, by omega, ⟨fun a ha ha' => ?_, fun u hu => ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hfr a ha (by omega)
    · rcases Nat.lt_or_ge u j with h' | h'
      · rw [Function.update_of_ne (by omega)]; exact hc u h'
      · rw [show u = j by omega, Function.update_self, hv]
    · rw [Function.update_of_ne (by omega)]; exact h58

def BFX (a : ℕ) : Prop :=
  a = 54 ∨ a = 55 ∨ a = 56 ∨ a = 57 ∨ a = 58 ∨ a = 59 ∨ a = 69 ∨ a = 71 ∨ a = 72 ∨ a = 79

def validI (cx : Ctx) (k : ℕ) : Prop :=
  ∀ i < cx.I.n, ∀ j < cx.I.n, adjN cx.I i j →
    colN cx.I i (mdig (szN cx.I) k i) ≠ colN cx.I j (mdig (szN cx.I) k j)

def OutOK (cx : Ctx) (σ : ℕ → ℤ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ u < cx.I.n, σ (cx.OB + 1 + u) = c u ∧ c u ∈ LN cx.I u) ∧
    ∀ i < cx.I.n, ∀ j < cx.I.n, adjN cx.I i j → c i ≠ c j

structure BI (cx : Ctx) (σ0 : ℕ → ℤ) (k : ℕ) (σ : ℕ → ℤ) : Prop where
  bs : BS cx σ
  hfr : ∀ a, ¬ BFX a → a ≤ cx.OB → σ a = σ0 a
  h54 : σ 54 = PP (szN cx.I) cx.I.n
  h69 : σ 69 = 0 ∨ σ 69 = 1
  hfound : σ 69 = 1 → OutOK cx σ
  hnot : σ 69 = 0 → ∀ k' < k, ¬ validI cx k'

theorem OutOK.congr {cx : Ctx} {σ σ' : ℕ → ℤ} (h : OutOK cx σ)
    (he : ∀ u < cx.I.n, σ' (cx.OB + 1 + u) = σ (cx.OB + 1 + u)) : OutOK cx σ' := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, fun u hu => by rw [he u hu]; exact h1 u hu, h2⟩

noncomputable def BFBc (cx : Ctx) : ℕ :=
  (2 + (OFF0.size + 1 + forCost cx.I.n 1 DECB.cost)) +
    (CHKc cx + (1 + 1 + (0 + (1 + 1 + ((forCost cx.I.n 1 (5 + 4 + 1) + 2) + 0 + 2)) + 2)))

theorem bfbody_ht (cx : Ctx) (σ0 : ℕ → ℤ) (hB : BRoom cx) (k : ℕ) (hk : k < PP (szN cx.I) cx.I.n) :
    SHT cx.W BFBODY (fun σ => BI cx σ0 k σ ∧ σ 55 = k) (fun σ => BI cx σ0 (k + 1) σ ∧ σ 55 = k)
      (BFBc cx) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW0 := hB.W0
  have hspos := s_pos_of_PP (szN cx.I) cx.I.n (by omega)
  have hn2 : cx.I.n ≤ cx.I.n * cx.I.n := Nat.le_mul_self _
  apply SHT.of_forall'
  rintro σ1 ⟨hbi, h55⟩
  let R : (ℕ → ℤ) → Prop := fun σ =>
    (∀ a, ¬ DX a → ¬ CX a → (a < cx.NB0 ∨ cx.NB0 + cx.I.n ≤ a) → σ a = σ1 a) ∧
    (∀ u < cx.I.n, σ (cx.NB0 + u) = colN cx.I u (mdig (szN cx.I) k u)) ∧
    (σ 59 = 0 ∨ σ 59 = 1) ∧ (σ 59 = 1 ↔ validI cx k)
  have hchk : ∀ σ2 : ℕ → ℤ, ((∀ a, ¬ DX a → (a < cx.NB0 ∨ cx.NB0 + cx.I.n ≤ a) → σ2 a = σ1 a) ∧
      ∀ u < cx.I.n, σ2 (cx.NB0 + u) = ((colN cx.I u (mdig (szN cx.I) k u) : ℕ) : ℤ)) →
      SHT cx.W CHK (· = σ2) R (CHKc cx) := by
    rintro σ2 ⟨hfr2, hcol2⟩
    have hbs2 : BS cx σ2 := hbi.bs.transfer' fun a ha => hfr2 a (by simp only [DX]; omega) (by omega)
    refine (chk_ht cx σ2 hbs2 hB (fun u => (colN cx.I u (mdig (szN cx.I) k u) : ℤ)) hcol2).mono
      (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hfr3, h59, hok⟩
    refine ⟨fun a h1 h2 h3 => by rw [hfr3 a h2]; exact hfr2 a h1 h3, fun u hu => ?_, h59, hok.trans ?_⟩
    · rw [hfr3 _ (by simp only [CX]; omega)]; exact hcol2 u hu
    · unfold validI
      constructor
      · intro h i hi j hj ha he; exact h i hi j hj ha (by rw [he])
      · intro h i hi j hj ha he; exact h i hi j hj ha (by exact_mod_cast he)

  have hRf : ∀ σ, R σ → BS cx σ ∧ (∀ a, ¬ BFX a → a ≤ cx.OB → σ a = σ0 a) ∧
      σ 54 = PP (szN cx.I) cx.I.n ∧ σ 55 = k ∧ σ 69 = σ1 69 ∧
      ∀ u < cx.I.n, σ (cx.OB + 1 + u) = σ1 (cx.OB + 1 + u) := by
    rintro σ ⟨hfr, -, -, -⟩
    have g : ∀ a, ¬ BFX a → a < cx.NB0 → σ a = σ1 a := fun a h1 h2 =>
      hfr a (by simp only [BFX, DX] at h1 ⊢; omega) (by simp only [BFX, CX] at h1 ⊢; omega) (Or.inl h2)
    refine ⟨hbi.bs.transfer' fun a ha => ?_, fun a h1 h2 => by rw [g a h1 (by omega)]; exact hbi.hfr a h1 h2,
      ?_, ?_, ?_, fun u hu => ?_⟩
    · rw [hfr a (by simp only [DX]; omega) (by simp only [CX]; omega) (by omega)]
    · rw [hfr 54 (by simp [DX]) (by simp [CX]) (by omega)]; exact hbi.h54
    · rw [hfr 55 (by simp [DX]) (by simp [CX]) (by omega)]; exact h55
    · exact hfr 69 (by simp [DX]) (by simp [CX]) (by omega)
    · exact hfr (cx.OB + 1 + u) (by simp only [DX]; omega) (by simp only [CX]; omega) (by omega)
  have hupd : SHT cx.W UPD R (fun σ => BI cx σ0 (k + 1) σ ∧ σ 55 = k)
      (1 + 1 + (0 + (1 + 1 + ((forCost cx.I.n 1 (5 + 4 + 1) + 2) + 0 + 2)) + 2)) := by
    apply SHT.ite (T1 := 0) (T2 := 1 + 1 + ((forCost cx.I.n 1 (5 + 4 + 1) + 2) + 0 + 2))
      (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok, hW0]⟩)
    · refine (SHT.skip _).mono (fun _ h => h) ?_ le_rfl
      rintro σ ⟨hR, hle⟩
      simp only [Ex.eval] at hle
      obtain ⟨hbs, hfr, h54, h55', h69, hob⟩ := hRf σ hR
      obtain ⟨-, -, h59, hok⟩ := hR
      have h59' : σ 59 = 0 := by omega
      refine ⟨⟨hbs, hfr, h54, by rw [h69]; exact hbi.h69, fun h => (hbi.hfound (h69 ▸ h)).congr hob,
        fun h k' hk' => ?_⟩, h55'⟩
      rcases Nat.lt_or_ge k' k with h' | h'
      · exact hbi.hnot (h69 ▸ h) k' h'
      · rw [show k' = k by omega]; intro hv; have := hok.mpr hv; omega
    · apply SHT.ite (T1 := forCost cx.I.n 1 (5 + 4 + 1) + 2) (T2 := 0)
        (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok, hW0]⟩)
      · apply SHT.of_forall'
        rintro σ3 ⟨⟨hR, hle⟩, hle2⟩
        simp only [Ex.eval] at hle hle2
        obtain ⟨hbs, hfr, h54, h55', h69, hob⟩ := hRf σ3 hR
        obtain ⟨-, hcol, h59, hok⟩ := hR
        have hv : validI cx k := hok.mp (by omega)
        refine SHT.seq (copy_ht cx σ3 hbs hB) ?_
        apply SHT.asg (by simp [Ex.depth])
        rintro σ4 ⟨hfr4, hob4⟩
        refine ⟨by norm_num, by simp [Ex.ok, hW0], ⟨hbs.transfer' fun a ha => ?_, fun a h1 h2 => ?_, ?_,
          Or.inr (by simp [Ex.eval]), fun _ => ?_, fun h => by simp [Ex.eval] at h⟩, ?_⟩
        · rw [Function.update_of_ne (by omega), hfr4 a (by omega) (by omega)]
        · rw [Function.update_of_ne (by simp only [BFX] at h1; omega), hfr4 a (by simp only [BFX] at h1; omega)
            (Or.inl h2)]; exact hfr a h1 h2
        · rw [Function.update_of_ne (by norm_num), hfr4 54 (by norm_num) (by omega)]; exact h54
        · refine ⟨fun u => colN cx.I u (mdig (szN cx.I) k u), fun u hu => ⟨?_, ?_⟩, hv⟩
          · rw [Function.update_of_ne (by omega), hob4 u hu, hcol u hu]
          · exact colN_mem _ _ _ (Nat.mod_lt _ (hspos u hu))
        · rw [Function.update_of_ne (by norm_num), hfr4 55 (by norm_num) (by omega)]; exact h55'
      · refine (SHT.skip _).mono (fun _ h => h) ?_ le_rfl
        rintro σ ⟨⟨hR, hle⟩, hle2⟩
        simp only [Ex.eval] at hle hle2
        obtain ⟨hbs, hfr, h54, h55', h69, hob⟩ := hRf σ hR
        have h69' : σ 69 = 1 := by rcases hbi.h69 with h | h <;> omega
        refine ⟨⟨hbs, hfr, h54, Or.inr h69', fun _ => (hbi.hfound (by omega)).congr hob,
          fun h => by omega⟩, h55'⟩
  refine (SHT.seq (dec_ht cx σ1 hbi.bs hB k h55 hk) (SHT.of_forall' fun σ2 hσ2 =>
    SHT.seq (hchk σ2 hσ2) hupd)).mono (fun _ h => h) (fun _ h => h) ?_
  unfold BFBc; omega

theorem exists_valid (cx : Ctx) (hc : ListColorable cx.I) :
    ∃ k < PP (szN cx.I) cx.I.n, validI cx k := by
  obtain ⟨col, h1, h2⟩ := hc
  have hmem : ∀ u (hu : u < cx.I.n), col ⟨u, hu⟩ ∈ LN cx.I u := fun u hu => by
    unfold LN; rw [dif_pos hu]; exact h1 _
  let d : ℕ → ℕ := fun u => if hu : u < cx.I.n then Classical.choose (colN_surj cx.I u _ (hmem u hu)) else 0
  have hd : ∀ u (hu : u < cx.I.n), d u < szN cx.I u ∧ colN cx.I u (d u) = col ⟨u, hu⟩ := fun u hu => by
    simp only [d, dif_pos hu]; exact Classical.choose_spec (colN_surj cx.I u _ (hmem u hu))
  refine ⟨menc (szN cx.I) d cx.I.n, menc_lt _ _ _ (fun u hu => (hd u hu).1), ?_⟩
  intro i hi j hj ⟨hi', hj', ha⟩
  rw [mdig_menc _ _ _ (fun u hu => (hd u hu).1) i hi, mdig_menc _ _ _ (fun u hu => (hd u hu).1) j hj,
    (hd i hi).2, (hd j hj).2]
  exact h2 _ _ ha

noncomputable def BFc (cx : Ctx) : ℕ :=
  (2 + (OFF0.size + 1 + forCost cx.I.n 1 PRODB.cost)) +
    (2 + forCost (PP (szN cx.I) cx.I.n) 1 (BFBc cx))

theorem bf_ht (cx : Ctx) (σ0 : ℕ → ℤ) (h : BS cx σ0) (hB : BRoom cx) :
    SHT cx.W BF (· = σ0) (fun σ => BS cx σ ∧ (∀ a, ¬ BFX a → a ≤ cx.OB → σ a = σ0 a) ∧
      (σ 69 = 1 → OutOK cx σ) ∧ (ListColorable cx.I → σ 69 = 1)) (BFc cx) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hW0 := hB.W0
  have hB' := hB
  unfold BRoom at hB'
  have hPPL := PP_le_L cx cx.I.n le_rfl
  refine SHT.seq (prod_ht cx σ0 h hB) (SHT.seq (R := fun σ => BI cx σ0 0 σ) ?_
    (SHT.forL (i := 55) (hi := .v 54) (body := BFBODY) (PP (szN cx.I) cx.I.n) (BI cx σ0) (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_
      (fun k hk => bfbody_ht cx σ0 hB k hk))) |>.mono (fun _ h => h) ?_ le_rfl
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hfr, h54⟩
    have g : ∀ a, ¬ BFX a → Function.update σ 69 (Ex.eval σ (.c 0)) a = σ0 a := fun a ha => by
      rw [Function.update_of_ne (by simp only [BFX] at ha; omega)]; exact hfr a (by simp only [BFX, PX] at ha ⊢; omega)
    refine ⟨by norm_num, by simp [Ex.ok, hW0], h.transfer fun a ha => g a (by simp only [BFX]; omega),
      fun a ha _ => g a ha, by rw [Function.update_of_ne (by norm_num)]; exact h54, Or.inl (by simp [Ex.eval]),
      fun h' => by simp [Ex.eval] at h', fun _ k hk => absurd hk (by omega)⟩
  · intro σ hσ
    have g : ∀ a, a ≠ 55 → Function.update σ 55 0 a = σ a := fun a ha => Function.update_of_ne ha _ _
    exact ⟨hσ.bs.transfer fun a ha => g a (by omega), fun a h1 h2 => by
      rw [g a (by simp only [BFX] at h1; omega)]; exact hσ.hfr a h1 h2,
      by rw [g 54 (by norm_num)]; exact hσ.h54, by rw [g 69 (by norm_num)]; exact hσ.h69,
      fun h' => (hσ.hfound (by rwa [g 69 (by norm_num)] at h')).congr fun u hu => g _ (by omega),
      fun h' => hσ.hnot (by rwa [g 69 (by norm_num)] at h')⟩
  · intro j σ _ hσ
    exact ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact hσ.h54⟩
  · intro j σ z hσ
    have g : ∀ a, a ≠ 55 → Function.update σ 55 z a = σ a := fun a ha => Function.update_of_ne ha _ _
    exact ⟨hσ.bs.transfer fun a ha => g a (by omega), fun a h1 h2 => by
      rw [g a (by simp only [BFX] at h1; omega)]; exact hσ.hfr a h1 h2,
      by rw [g 54 (by norm_num)]; exact hσ.h54, by rw [g 69 (by norm_num)]; exact hσ.h69,
      fun h' => (hσ.hfound (by rwa [g 69 (by norm_num)] at h')).congr fun u hu => g _ (by omega),
      fun h' => hσ.hnot (by rwa [g 69 (by norm_num)] at h')⟩
  · rintro σ ⟨hbi, -⟩
    refine ⟨hbi.bs, hbi.hfr, hbi.hfound, fun hc => ?_⟩
    obtain ⟨k, hk, hv⟩ := exists_valid cx hc
    rcases hbi.h69 with h0 | h1
    · exact absurd hv (hbi.hnot h0 k hk)
    · exact h1

end KColoringFaster.ListBootstrap.L31


