-- Prove2me | Definitions.hex_d4.hex_14.Def_RoundOptVSS_LCProtocol9
-- name    : RoundOptVSS_LCProtocol9
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T12:12:10.884581+00:00
-- url     : https://prove2.me/theorems/d41476b7-5283-5bce-96b7-6be2e50a1e66
-- title:
--   The loops of Protocol 9 as programs of the RoundOptVSS algebraic RAM
-- statement:
--   Support code for the local-computation clause of Theorem 8.7 (Liu-Zhang and Masserova, STOC 2027 submission 1405): the program blocks for the steps of Protocol 9 (initialisation, closure scan, recovery pass, main loop) on the algebraic RAM of `RoundOptVSS.Supplement.Cost`, with their run lemmas. It builds on `RoundOptVSS_LCMachine`; everything is in the namespace `RoundOptVSS.Supplement.DevLC`.
-- source:
--   Liu-Zhang, Masserova, Round-Optimal Statistical Verifiable Secret Sharing with Polynomial Complexity, manuscript (STOC 2027 submission 1405), Theorem 8.7 (support code for local computation), p. 30, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1405.pdf

import Definitions.hex_4c.hex_38.Def_RoundOptVSS_LCMachine

section
/-! The full inputs of `Out` and `Search`, and the two calls. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## The set `Z` -/

def ZTab (HI : ℕ) {n : ℕ} (a : A 𝔼) (Z : Finset (Fin n)) : Prop :=
  ∃ zb : ℕ, HI ≤ zb ∧ a.v 122 = hA zb ∧ ∀ j : Fin n, a.h (zb + j) = if j ∈ Z then 1 else 0

theorem ZTab.same {HI n L : ℕ} {a a' : A 𝔼} {Z : Finset (Fin n)} (T : ZTab HI a Z)
    (s : Same L a a') (hL : L ≤ 100) : ZTab HI a' Z := by
  unfold ZTab at *
  rw [s.v 122 (Or.inr (by omega)) (by omega) (by omega), s.h]
  exact T

def zBody : Blk := idx 26 122 30 ;; vload 27 26 ;; emInt 27

def emZ : Blk := emFor 30 107 zBody

theorem emZ_em {HI FHI W : ℕ} {D : Data 𝔼} {a : A 𝔼} (E : Env HI FHI D a) (S : Sz D W)
    {Z : Finset (Fin D.n)} (T : ZTab HI a Z) : EmV 𝔽 31 emZ a (D.zV Z) (W * 16 + 8) := by
  have hv : D.zV Z = MVal.ofList ((List.range D.n).map fun j =>
      if h : j < D.n then .int (if (⟨j, h⟩ : Fin D.n) ∈ Z then 1 else 0) else .nil) := by
    unfold Data.zV
    rw [ofFn_eq_range_map _ .nil]
  rw [hv]
  have hbody : ∀ j < D.n, ∀ a', Cst a' → SameX 30 a a' → a'.v 30 = (j : ℤ) →
      EmV 𝔽 30 zBody a' (if h : j < D.n then .int (if (⟨j, h⟩ : Fin D.n) ∈ Z then 1 else 0)
        else .nil) 10 := by
    intro j hj a' c' s' h30
    rw [dif_pos hj]
    obtain ⟨zb, _, h122, hT⟩ := T
    have h122' : a'.v 122 = hA zb := (s'.v 122 (Or.inr (by omega))).trans h122
    intro di df hd hf
    unfold zBody
    refine seqA' (k1 := 3) (k2 := 7) (idx_run c' (d := 26) (by omega) (by omega) h122' h30) ?_
      le_rfl
    rintro a1 rfl
    set a1 := a'.setv 26 (hA (zb + j)) with ha1
    have c1 : Cst a1 := c'.setv (by omega) _
    refine stepA (k := 6) (a' := a1.setv 27 (a'.h (zb + j))) rfl
      (e_hload a1 27 26 (k := zb + j) (by simp [ha1])) ?_ |>.mono (by omega) fun _ h => h
    set a2 := a1.setv 27 (a'.h (zb + j)) with ha2
    have c2 : Cst a2 := c1.setv (by omega) _
    have k2 : Keep 30 a' a2 :=
      ((Keep.rfl' 30 a').setv (d := 26) (by omega) (by omega) _).setv (by omega) (by omega) _
    have h27 : a2.v 27 = if (⟨j, hj⟩ : Fin D.n) ∈ Z then 1 else 0 := by
      have : a2.v 27 = a'.h (zb + j) := by simp [ha2]
      rw [this, s'.h]
      exact hT ⟨j, hj⟩
    have h8 : a2.v 8 = sA di := by simp [ha2, ha1, Function.update_apply, hd]
    have h10 : a2.v 10 = sA df := by simp [ha2, ha1, Function.update_apply, hf]
    have em : EmV 𝔽 30 (emInt 27) a2 (.int (if (⟨j, hj⟩ : Fin D.n) ∈ Z then 1 else 0)) 5 := by
      have key : Em 𝔽 20 (emInt 27) a2 ([0] ++ [a2.v 27]) ([] ++ []) (3 + 2) := by
        refine Em.seq (emTag_em c2 0) fun a3 c3 s3 => ?_
        have e : a3.v 27 = a2.v 27 := s3.v 27 (by omega) (by omega) (by omega)
        exact (emVar_em c3 27).cast (by rw [e]) rfl le_rfl
      exact (key.cast (by rw [h27]; rfl) rfl le_rfl).mono (by omega) le_rfl
    refine (em di df h8 h10).mono (by omega) ?_
    rintro a3 ⟨c3, w⟩
    exact ⟨c3, w.pi, w.pf, fun i hi => (w.v i hi).trans (k2.v i hi), k2.s ▸ w.s,
      k2.fs ▸ w.fs, w.h.trans k2.h, w.j.trans k2.j, w.fh.trans k2.fh, w.fx.trans k2.fx⟩
  refine (emFor_em (𝔽 := 𝔽) (c := 30) (nv := 107) (n := D.n) (k := 10) _ E.c
    (by omega) (by omega) E.g.n hbody).mono le_rfl ?_
  have : D.n * (10 + 6) ≤ W * 16 := Nat.mul_le_mul S.n (by omega)
  omega

/-! ## Parameters and instance state -/

def emParOf (av : ℕ) : Blk :=
  Blk.ifLt 0 av (vsub 24 av 1 ;; navEl 102 24 ;; copyVal) (load 100 ;; copyVal)

theorem emParOf_em {HI FHI W av i : ℕ} {D : Data 𝔼} {a : A 𝔼} (E : Env HI FHI D a) (S : Sz D W)
    (hav : 40 ≤ av) (hi : a.v av = (i : ℤ)) (hin : i ≤ D.n) :
    EmV 𝔽 31 (emParOf av) a (D.parOf i) (sk W + 28 * W + 30) := by
  unfold emParOf
  refine (Em.ite (k := sk W + 28 * W + 28) (fun h => ?_) (fun h => ?_)).mono le_rfl (by omega)
  · rw [E.c.z, hi] at h
    have hi0 : i ≠ 0 := by omega
    have hlt : i - 1 < D.mpar.length := by rw [S.mpar]; omega
    have ev : D.parOf i = D.mpar[i - 1] := by
      unfold Data.parOf
      rw [if_neg hi0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    rw [ev]
    intro di df hd hf
    refine seqA' (k1 := 1) (k2 := sk W + 28 * W + 27)
      (Q1 := fun a1 => a1 = a.setv 24 ((i - 1 : ℕ) : ℤ)) ?_ ?_ (by omega)
    · refine lastA (a' := a.setv 24 ((i - 1 : ℕ) : ℤ)) rfl ?_ rfl
      rw [e_vsub, hi, E.c.o]
      congr 2
      omega
    rintro a1 rfl
    set a1 := a.setv 24 ((i - 1 : ℕ) : ℤ) with ha1
    have c1 : Cst a1 := E.c.setv (by omega) _
    have E1 : Env HI FHI D a1 := ⟨c1, E.g.agr ⟨fun _ _ => rfl, fun _ _ => rfl,
      fun g h _ => Function.update_of_ne (by omega) _ _⟩⟩
    refine seqA' (k1 := sk W + 3) (k2 := 28 * W + 15)
      (navEl_nav c1 (g := 102) (kv := 24) (K := i - 1) (W := W) (by omega) le_rfl E1.g.mks.gp
        (by simp [ha1]) hlt S.mks) ?_ (by unfold sk; omega)
    rintro a2 ⟨c2, n2, p2⟩
    have e8 : a2.v 8 = sA di := by
      rw [n2.v 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp [ha1, Function.update_apply, hd]
    have e10 : a2.v 10 = sA df := by
      rw [n2.v 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp [ha1, Function.update_apply, hf]
    refine (emv_copy (L := 20) c2 le_rfl p2 ((lz_mem _ _ (List.getElem_mem hlt)).trans S.mks)
      di df e8 e10).mono le_rfl ?_
    rintro a3 ⟨c3, w⟩
    have kk : Keep 31 a a2 :=
      ((Keep.rfl' 31 a).setv (d := 24) (by omega) (by omega) _).trans (n2.keep (by omega))
    exact ⟨c3, w.pi, w.pf, fun q hq => (w.v q (by omega)).trans (kk.v q hq), kk.s ▸ w.s,
      kk.fs ▸ w.fs, w.h.trans kk.h, w.j.trans kk.j, w.fh.trans kk.fh, w.fx.trans kk.fx⟩
  · rw [E.c.z, hi] at h
    have hi0 : i = 0 := by omega
    have ev : D.parOf i = D.parP := by rw [hi0]; rfl
    rw [ev]
    refine Em.nav (Q := fun a1 => Pt a1 D.parP) (k1 := 2) (k2 := 28 * W + 15) (by omega)
      (load_nav E.c (g := 100) (by omega) E.g.par.gp) (fun a1 c1 _ p1 => ?_) (by omega)
    exact emv_copy c1 (by omega) p1 S.parP

def emSigma (av : ℕ) : Blk := navEl 110 av ;; copyVal

theorem emSigma_em {HI FHI W av i : ℕ} {D : Data 𝔼} {a : A 𝔼} (E : Env HI FHI D a) (S : Sz D W)
    (hav : 40 ≤ av) (hi : a.v av = (i : ℤ)) (hin : i ≤ D.n) :
    EmV 𝔽 31 (emSigma av) a (D.instOf i) (sk W + 28 * W + 30) := by
  have hlt : i < D.inst.length := by rw [S.inst]; omega
  have ev : D.instOf i = D.inst[i] := by
    unfold Data.instOf
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  rw [ev]
  unfold emSigma
  refine Em.nav (Q := fun a1 => Pt a1 D.inst[i]) (k1 := sk W + 3) (k2 := 28 * W + 15) (by omega)
    ?_ (fun a1 c1 _ p1 => ?_) (by omega)
  · refine (navEl_nav E.c (g := 110) (kv := av) (K := i) (W := W) (by omega) (by omega)
      E.g.inst.gp hi hlt S.instL).mono (by unfold sk; omega) fun _ h => h
  · exact emv_copy c1 (by omega) p1 ((lz_mem _ _ (List.getElem_mem hlt)).trans S.instL)

/-! ## The two inputs -/

def emOutIn (av : ℕ) : Blk :=
  emCons (emParOf av) (emCons (emInt 106) (emCons (emSigma av) (emCons emKeys
    (emCons (emTau av) (emTag 2)))))

def emSearchIn (av mv : ℕ) : Blk :=
  emCons (emParOf av) (emCons (emInt 106) (emCons (emSigma av) (emCons (emTau av)
    (emCons emZ (emCons emKeys (emCons (emInt mv) (emTag 2)))))))

theorem ec_facts {W : ℕ} (h : 20 ≤ W) :
    20 * W ≤ W ^ 2 ∧ 20 * W ^ 2 ≤ W ^ 3 ∧ sk W ≤ 17 * W ^ 2 := by
  refine ⟨by rw [pow_two]; exact Nat.mul_le_mul_right W h, ?_, ?_⟩
  · rw [pow_succ W 2, mul_comm (W ^ 2) W]
    exact Nat.mul_le_mul_right _ h
  · unfold sk
    nlinarith

theorem emOutIn_em {HI FHI W av i : ℕ} {D : Data 𝔼} {a : A 𝔼} (E : Env HI FHI D a) (S : Sz D W)
    (hav : 40 ≤ av) (hav' : av < 100) (hi : a.v av = (i : ℤ)) (hin : i ≤ D.n)
    {K : KeyT 𝔼 D.n D.ℓ} (T : KeyTab HI a K) :
    EmV 𝔽 31 (emOutIn av) a (D.outInV i K) (60 * W ^ 3 + 200 * W ^ 2) := by
  have hiW : i ≤ W := hin.trans S.n
  have keepE : ∀ a1, Cst a1 → Same 31 a a1 →
      Env HI FHI D a1 ∧ KeyTab HI a1 K ∧ a1.v av = (i : ℤ) := by
    intro a1 c1 s
    exact ⟨E.same c1 s (by omega), T.same s (by omega),
      (s.v av (Or.inr (by omega)) (by omega) (by omega)).trans hi⟩
  have tr : ∀ {x y z : A 𝔼}, Same 31 x y → Same 31 y z → Same 31 x z := fun s t =>
    ⟨fun i p q r => (t.v i p q r).trans (s.v i p q r), t.h.trans s.h, t.j.trans s.j,
      t.fh.trans s.fh, t.fx.trans s.fx⟩
  unfold emOutIn Data.outInV
  simp only [MVal.ofList]
  have e1 := ec_facts S.w
  refine emv_cons (k1 := sk W + 28 * W + 30) (k2 := 60 * W ^ 3 + 200 * W ^ 2 - 3 -
    (sk W + 28 * W + 30)) E.c (by omega) (fun a1 c1 s1 => ?_) (fun a1 c1 s1 => ?_) ?_
  · obtain ⟨E1, _, h1⟩ := keepE a1 c1 s1
    exact emParOf_em E1 S hav h1 hin
  swap
  · have : sk W + 28 * W + 30 + 3 ≤ 60 * W ^ 3 + 200 * W ^ 2 := by
      obtain ⟨p, q, r⟩ := e1
      have := S.w
      omega
    omega
  refine emv_cons (k1 := 5) (k2 := 60 * W ^ 3 + 200 * W ^ 2 - 11 - (sk W + 28 * W + 30)) c1
    (by omega) (fun a2 c2 s2 => ?_) (fun a2 c2 s2 => ?_) ?_
  · obtain ⟨E2, _, _⟩ := keepE a2 c2 (tr s1 s2)
    exact emv_int c2 (by omega) (by omega) E2.g.i
  swap
  · have : sk W + 28 * W + 30 + 11 ≤ 60 * W ^ 3 + 200 * W ^ 2 := by
      obtain ⟨p, q, r⟩ := e1
      have := S.w
      omega
    omega
  have s02 := tr s1 s2
  refine emv_cons (k1 := sk W + 28 * W + 30)
    (k2 := 60 * W ^ 3 + 200 * W ^ 2 - 14 - 2 * (sk W + 28 * W + 30)) c2
    (by omega) (fun a3 c3 s3 => ?_) (fun a3 c3 s3 => ?_) ?_
  · obtain ⟨E3, _, h3⟩ := keepE a3 c3 (tr s02 s3)
    exact emSigma_em E3 S hav h3 hin
  swap
  · have : 2 * (sk W + 28 * W + 30) + 14 ≤ 60 * W ^ 3 + 200 * W ^ 2 := by
      obtain ⟨p, q, r⟩ := e1
      have := S.w
      omega
    omega
  have s03 := tr s02 s3
  have hk : W * (12 * W + 40) + 8 ≤ 15 * W ^ 2 := by
    have := S.w
    nlinarith
  have ht : W * (2 * sk W + 76 * W + 100) + 8 ≤ 40 * W ^ 3 := by
    obtain ⟨p, q, r⟩ := e1
    have h1 : 2 * sk W + 76 * W + 100 ≤ 39 * W ^ 2 := by
      have := S.w
      omega
    have h2 : W * (2 * sk W + 76 * W + 100) ≤ 39 * W ^ 3 := by
      calc W * (2 * sk W + 76 * W + 100) ≤ W * (39 * W ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 39 * W ^ 3 := by ring
    have := S.w
    omega
  have big : 2 * (sk W + 28 * W + 30) + (W * (12 * W + 40) + 8)
      + (W * (2 * sk W + 76 * W + 100) + 8) + 30 ≤ 60 * W ^ 3 + 200 * W ^ 2 := by
    obtain ⟨p, q, r⟩ := e1
    have := S.w
    omega
  refine emv_cons (k1 := W * (12 * W + 40) + 8)
    (k2 := (W * (2 * sk W + 76 * W + 100) + 8) + 6) c3
    (by omega) (fun a4 c4 s4 => ?_) (fun a4 c4 s4 => ?_) (by omega)
  · obtain ⟨E4, T4, _⟩ := keepE a4 c4 (tr s03 s4)
    exact emKeys_em E4 S T4
  have s04 := tr s03 s4
  refine emv_cons (k1 := W * (2 * sk W + 76 * W + 100) + 8) (k2 := 3) c4 (by omega)
    (fun a5 c5 s5 => ?_) (fun a5 c5 _ => (emv_nil c5).mono (by omega) le_rfl) (by omega)
  obtain ⟨E5, _, h5⟩ := keepE a5 c5 (tr s04 s5)
  exact emTau_em E5 S hav hav' h5 hiW

theorem emSearchIn_em {HI FHI W av mv i : ℕ} {D : Data 𝔼} {a : A 𝔼} (E : Env HI FHI D a)
    (S : Sz D W) (hav : 40 ≤ av) (hav' : av < 100) (hmv : 40 ≤ mv) (hi : a.v av = (i : ℤ))
    (hin : i ≤ D.n) {K : KeyT 𝔼 D.n D.ℓ} (T : KeyTab HI a K) {Z : Finset (Fin D.n)}
    (TZ : ZTab HI a Z) {b : ℤ} (hb : a.v mv = b) :
    EmV 𝔽 31 (emSearchIn av mv) a (D.searchInV i Z K b) (60 * W ^ 3 + 200 * W ^ 2) := by
  have hiW : i ≤ W := hin.trans S.n
  have keepE : ∀ a1, Cst a1 → Same 31 a a1 → Env HI FHI D a1 ∧ KeyTab HI a1 K ∧
      ZTab HI a1 Z ∧ a1.v av = (i : ℤ) ∧ a1.v mv = b := by
    intro a1 c1 s
    exact ⟨E.same c1 s (by omega), T.same s (by omega), TZ.same s (by omega),
      (s.v av (Or.inr (by omega)) (by omega) (by omega)).trans hi,
      (s.v mv (Or.inr (by omega)) (by omega) (by omega)).trans hb⟩
  have tr : ∀ {x y z : A 𝔼}, Same 31 x y → Same 31 y z → Same 31 x z := fun s t =>
    ⟨fun i p q r => (t.v i p q r).trans (s.v i p q r), t.h.trans s.h, t.j.trans s.j,
      t.fh.trans s.fh, t.fx.trans s.fx⟩
  unfold emSearchIn Data.searchInV
  simp only [MVal.ofList]
  obtain ⟨p, q, r⟩ := ec_facts S.w
  have hw := S.w
  have hk : W * (12 * W + 40) + 8 ≤ 15 * W ^ 2 := by nlinarith
  have hz : W * 16 + 8 ≤ W ^ 2 := by omega
  have ht : W * (2 * sk W + 76 * W + 100) + 8 ≤ 40 * W ^ 3 := by
    have h1 : 2 * sk W + 76 * W + 100 ≤ 39 * W ^ 2 := by omega
    have h2 : W * (2 * sk W + 76 * W + 100) ≤ 39 * W ^ 3 := by
      calc W * (2 * sk W + 76 * W + 100) ≤ W * (39 * W ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 39 * W ^ 3 := by ring
    omega
  set cP := sk W + 28 * W + 30 with hcP
  set cT := W * (2 * sk W + 76 * W + 100) + 8 with hcT
  set cK := W * (12 * W + 40) + 8 with hcK
  set cZ := W * 16 + 8 with hcZ
  have big : 2 * cP + cT + cK + cZ + 60 ≤ 60 * W ^ 3 + 200 * W ^ 2 := by omega
  refine emv_cons (k1 := cP) (k2 := cP + cT + cZ + cK + 40) E.c (by omega)
    (fun a1 c1 s1 => ?_) (fun a1 c1 s1 => ?_) (by omega)
  · obtain ⟨E1, _, _, h1, _⟩ := keepE a1 c1 s1
    exact emParOf_em E1 S hav h1 hin
  refine emv_cons (k1 := 5) (k2 := cP + cT + cZ + cK + 30) c1 (by omega)
    (fun a2 c2 s2 => ?_) (fun a2 c2 s2 => ?_) (by omega)
  · obtain ⟨E2, _⟩ := keepE a2 c2 (tr s1 s2)
    exact emv_int c2 (by omega) (by omega) E2.g.i
  have s02 := tr s1 s2
  refine emv_cons (k1 := cP) (k2 := cT + cZ + cK + 25) c2 (by omega)
    (fun a3 c3 s3 => ?_) (fun a3 c3 s3 => ?_) (by omega)
  · obtain ⟨E3, _, _, h3, _⟩ := keepE a3 c3 (tr s02 s3)
    exact emSigma_em E3 S hav h3 hin
  have s03 := tr s02 s3
  refine emv_cons (k1 := cT) (k2 := cZ + cK + 20) c3 (by omega)
    (fun a4 c4 s4 => ?_) (fun a4 c4 s4 => ?_) (by omega)
  · obtain ⟨E4, _, _, h4, _⟩ := keepE a4 c4 (tr s03 s4)
    exact emTau_em E4 S hav hav' h4 hiW
  have s04 := tr s03 s4
  refine emv_cons (k1 := cZ) (k2 := cK + 15) c4 (by omega)
    (fun a5 c5 s5 => ?_) (fun a5 c5 s5 => ?_) (by omega)
  · obtain ⟨E5, _, T5, _⟩ := keepE a5 c5 (tr s04 s5)
    exact emZ_em E5 S T5
  have s05 := tr s04 s5
  refine emv_cons (k1 := cK) (k2 := 11) c5 (by omega)
    (fun a6 c6 s6 => ?_) (fun a6 c6 s6 => ?_) (by omega)
  · obtain ⟨E6, T6, _⟩ := keepE a6 c6 (tr s05 s6)
    exact emKeys_em E6 S T6
  have s06 := tr s05 s6
  refine emv_cons (k1 := 5) (k2 := 3) c6 (by omega)
    (fun a7 c7 s7 => ?_) (fun a7 c7 _ => (emv_nil c7).mono (by omega) le_rfl) (by omega)
  obtain ⟨_, _, _, _, h7⟩ := keepE a7 c7 (tr s06 s7)
  exact emv_int c7 (by omega) (by omega) h7

/-! ## Input sizes -/

theorem lz_ofList (vs : List (MVal 𝔼)) {B : ℕ} (h : ∀ v ∈ vs, lz v ≤ B) :
    lz (MVal.ofList vs) ≤ vs.length * (B + 1) + 1 := by
  induction vs with
  | nil => simp [MVal.ofList, lz, MVal.ints]
  | cons v vs ih =>
    have h1 := h v (by simp)
    have h2 := ih fun w hw => h w (by simp [hw])
    simp only [MVal.ofList, lz_cons, List.length_cons, Nat.succ_mul]
    omega

theorem lz_optV (o : Option (MVal 𝔼)) {B : ℕ} (h : ∀ v, o = some v → lz v ≤ B) :
    lz (optV o) ≤ B + 3 := by
  cases o with
  | none => simp [optV, lz, MVal.ints]
  | some v =>
    have := h v rfl
    simp only [optV, lz_cons]
    have : lz (MVal.int 1 : MVal 𝔼) = 2 := rfl
    omega

theorem lz_flV (l : List 𝔼) : lz (flV l) = 2 * l.length + 1 := by
  unfold lz
  rw [flV_ints]
  have : (consInts (l.map MVal.fld)).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp [consInts, MVal.ints] at ih ⊢
      omega
  simp [this]

section
variable {D : Data 𝔼} {W : ℕ} (S : Sz D W)
include S

theorem lz_keyV (K : KeyT 𝔼 D.n D.ℓ) : lz (D.keyV K) ≤ 3 * W ^ 2 := by
  have hw := S.w
  have h : lz (D.keyV K) ≤ D.n * ((2 * W + 4) + 1) + 1 := by
    refine (lz_ofList _ (B := 2 * W + 4) fun v hv => ?_).trans (by simp)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
    refine lz_optV _ (B := 2 * W + 1) fun u hu => ?_
    cases hK : K j with
    | none => simp [hK] at hu
    | some x =>
      simp [hK] at hu
      rw [← hu, lz_flV]
      have := S.ell
      simp; omega
  have : D.n * ((2 * W + 4) + 1) ≤ W * (2 * W + 5) := Nat.mul_le_mul S.n (by omega)
  nlinarith

theorem lz_tauV (a : ℕ) : lz (D.tauV a) ≤ 2 * W ^ 2 := by
  have hw := S.w
  have h : lz (D.tauV a) ≤ D.n * ((W + 3) + 1) + 1 := by
    refine (lz_ofList _ (B := W + 3) fun v hv => ?_).trans (by simp)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
    exact lz_optV _ fun u hu => S.tau hu
  have : D.n * ((W + 3) + 1) ≤ W * (W + 4) := Nat.mul_le_mul S.n (by omega)
  nlinarith

theorem lz_zV (Z : Finset (Fin D.n)) : lz (D.zV Z) ≤ 3 * W + 1 := by
  have h : lz (D.zV Z) ≤ D.n * (2 + 1) + 1 := by
    refine (lz_ofList _ (B := 2) fun v hv => ?_).trans (by simp)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
    exact le_of_eq rfl
  have := S.n
  omega

theorem lz_outInV (a : ℕ) (K : KeyT 𝔼 D.n D.ℓ) : lz (D.outInV a K) ≤ 7 * W ^ 2 := by
  have hw := S.w
  have h1 := S.parOf a
  have h2 := S.instOf a
  have h3 := lz_keyV S K
  have h4 := lz_tauV S a
  have hi : lz (MVal.int D.i : MVal 𝔼) = 2 := rfl
  have : 20 * W ≤ W ^ 2 := (ec_facts hw).1
  simp only [Data.outInV, MVal.ofList, lz_cons]
  have hn : lz (MVal.nil : MVal 𝔼) = 1 := rfl
  omega

theorem lz_searchInV (a : ℕ) (Z : Finset (Fin D.n)) (K : KeyT 𝔼 D.n D.ℓ) (b : ℤ) :
    lz (D.searchInV a Z K b) ≤ 7 * W ^ 2 := by
  have hw := S.w
  have h1 := S.parOf a
  have h2 := S.instOf a
  have h3 := lz_keyV S K
  have h4 := lz_tauV S a
  have h5 := lz_zV S Z
  have hi : lz (MVal.int D.i : MVal 𝔼) = 2 := rfl
  have hb : lz (MVal.int b : MVal 𝔼) = 2 := rfl
  have : 20 * W ≤ W ^ 2 := (ec_facts hw).1
  simp only [Data.searchInV, MVal.ofList, lz_cons]
  have hn : lz (MVal.nil : MVal 𝔼) = 1 := rfl
  omega

end

theorem valSize_le (v : MVal 𝔼) : valSize v ≤ 2 * lz v := by
  have := flds_le_ints v
  unfold valSize lz
  omega

/-! ## A call -/

/-- Serialise, simulate, extract (`ext`), clean up. -/
def callX (emit : Blk) (prog : Program) (ext : Blk) : Blk :=
  callPre emit prog ;; ext ;; cleanup

/-- The simulated machine is blank. -/
def Zs (a : A 𝔼) : Prop := (a.s = fun _ => 0) ∧ a.fs = fun _ => 0

/-- What an extraction block must leave alone. -/
structure Ext (a a' : A 𝔼) : Prop where
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j
  v : ∀ i, i < 3 ∨ i = 8 ∨ i = 10 ∨ i = 16 ∨ i = 17 ∨ i = 18 → a'.v i = a.v i

theorem Ext.jr {a a' : A 𝔼} (x : Ext a a') {di df ni nf : ℕ} (j : Jr a di df ni nf) :
    Jr a' di df ni nf := by
  refine ⟨⟨(x.v 0 (by omega)).trans j.c.z, (x.v 1 (by omega)).trans j.c.o,
    (x.v 2 (by omega)).trans j.c.f⟩, (x.v 8 (by omega)).trans j.v8,
    (x.v 10 (by omega)).trans j.v10, (x.v 16 (by omega)).trans j.v16,
    (x.v 17 (by omega)).trans j.v17, (x.v 18 (by omega)).trans j.v18, ?_, ?_, ?_, ?_⟩
  · rw [x.s, x.j]; exact j.is
  · rw [x.j]; exact j.ia
  · rw [x.fs, x.j]; exact j.fs
  · rw [x.j]; exact j.fa

/-- The call. `ext` sees the output in the simulated registers. -/
theorem callX_run {a : A 𝔼} (hc : Cst a) (hz : Zs a) {emit ext : Blk} {prog : Program}
    {v w : MVal 𝔼} {ke kx B Lv : ℕ} (hv : lz v ≤ Lv)
    (hem : ∀ a1, Cst a1 → Keep 20 a a1 → EmV 𝔽 31 emit a1 v ke)
    (hrun : RunsWithin 𝔽 prog v w B) {Q : A 𝔼 → Prop}
    (hext : ∀ a1, Cst a1 → Outp a1 w → a1.h = a.h → a1.fh = a.fh →
      (∀ i, i < 3 ∨ 31 ≤ i → a1.v i = a.v i) →
      RunA 𝔽 ext a1 kx (fun a2 => Ext a1 a2 ∧
        ∀ a3, Cst a3 → Zs a3 → Cl a2 a3 → Q a3)) :
    RunA 𝔽 (callX emit prog ext) a (ke + 22 * B + 9 * Lv + kx + 18) Q := by
  unfold callX
  refine seqA' (k1 := ke + 11 * B + 6) (k2 := kx + 11 * B + 9 * Lv + 12)
    (callPre_run hc hz.1 hz.2 (L := 31) (by omega) hem hrun) ?_ (by omega)
  rintro a1 ⟨⟨ni, nf, hni, hnf, j1⟩, o1, h1, fh1, v1⟩
  refine seqA' (k1 := kx) (k2 := 11 * B + 9 * Lv + 12) (hext a1 j1.c o1 h1 fh1 v1) ?_ (by omega)
  rintro a2 ⟨x2, q⟩
  have j2 := x2.jr j1
  have hf := flds_le_ints v
  have hl : v.ints.length ≤ Lv := hv
  refine (cleanup_run j2).mono (by omega) ?_
  rintro a3 ⟨c3, cl, s3, f3⟩
  exact q a3 c3 ⟨s3, f3⟩ cl

end RoundOptVSS.Supplement.DevLC
end

section
/-!
Protocol 9 on the machine. Instance index (`= block number`) in variable `40`; subroutine flag `41`.
Arrays above the input: integer arrays of length `n` at `HI + k n`:
`k = 0` `CDf`, `1` `CDp`, `2` `RHf`, `3` `RHp`, `4` `KRf`, `5` `U`, `6` `Z`, `7` `Cf`, `8` `KF`,
`9` `KP`, `10` `Zb`, `11` `KTf`; field arrays `C` at `FHI`, `KR` at `FHI + nm`, `KT` at `FHI + 2nm`,
output at `FHI + 3nm`.
-/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## The pure form -/

def blk (D : Data 𝔼) (p : ℕ) (k : Fin D.m → 𝔼) : Fin D.ℓ → 𝔼 :=
  fun r => if h : p * D.ℓ + (r : ℕ) < D.m then k ⟨p * D.ℓ + r, h⟩ else 0

structure Orc (D : Data 𝔼) (hh : ℕ) where
  Cdep : Fin D.n → Option (Fin D.m → 𝔼)
  Rhat : Fin D.n → Option (Fin D.m → 𝔼)
  out0 : KeyT 𝔼 D.n D.ℓ → Option (Fin hh → 𝔼)
  outM : Fin D.n → KeyT 𝔼 D.n D.ℓ → Option (Fin D.m → 𝔼)
  srchM : Fin D.n → Finset (Fin D.n) → KeyT 𝔼 D.n D.ℓ → Bool → Option (KeyT 𝔼 D.n D.ℓ)

namespace Orc

variable {D : Data 𝔼} {hh : ℕ} (O : Orc D hh)

open Classical in
noncomputable def bad : Finset (Fin D.n) := Finset.univ.filter fun j => O.Cdep j = none

noncomputable def kraw : Fin D.n → Option (Fin D.m → 𝔼) :=
  fun j => keyOf D.lam (O.Cdep j) (O.Rhat j)

open Classical in
noncomputable def sKeys (a : Fin D.n) (c : Fin D.n → Option (Fin D.m → 𝔼)) : KeyT 𝔼 D.n D.ℓ :=
  fun j => if j ∈ O.bad then none else (c j).map (blk D (a + 1))

open Classical in
noncomputable def rKeys (a : Fin D.n) (Z : Finset (Fin D.n))
    (c : Fin D.n → Option (Fin D.m → 𝔼)) (kt : KeyT 𝔼 D.n D.ℓ) : KeyT 𝔼 D.n D.ℓ :=
  fun j => if j ∉ Z then (c j).map (blk D (a + 1)) else if j ∈ O.bad then none else kt j

noncomputable def found (c : Fin D.n → Option (Fin D.m → 𝔼)) (Z : Finset (Fin D.n))
    (a : Fin D.n) : Bool :=
  decide (a ∉ Z) && (O.srchM a (Z \ O.bad) (O.sKeys a c) true).isSome

noncomputable def zstep (c : Fin D.n → Option (Fin D.m → 𝔼)) (Z : Finset (Fin D.n)) :
    Finset (Fin D.n) :=
  match (List.finRange D.n).find? (O.found c Z) with
  | some a => insert a Z
  | none => Z

noncomputable def close (c : Fin D.n → Option (Fin D.m → 𝔼)) (Z : Finset (Fin D.n)) :
    Finset (Fin D.n) :=
  (O.zstep c)^[D.n + 1] Z

abbrev PSt (D : Data 𝔼) := Finset (Fin D.n) × (Fin D.n → Option (Fin D.m → 𝔼))

/-- What a successful decoding `r` of instance `a` does to the state. -/
noncomputable def upd (s : PSt D) (a : Fin D.n) (res : Option (Fin D.m → 𝔼)) : PSt D :=
  match res with
  | some r => (s.1.erase a, Function.update s.2 a (keyOf D.lam (O.Cdep a) (some r)))
  | none => s

noncomputable def rstep (Z : Finset (Fin D.n)) (s : PSt D) (a : Fin D.n) : PSt D :=
  if a ∈ s.1 then
    match O.srchM a (Z \ O.bad) (O.sKeys a s.2) false with
    | some kt => O.upd s a (O.outM a (O.rKeys a Z s.2 kt))
    | none => s
  else s

noncomputable def rall (Z : Finset (Fin D.n)) (s : PSt D) : PSt D :=
  (List.finRange D.n).foldl (O.rstep Z) s

noncomputable def T (s : PSt D) : PSt D := O.rall (O.close s.2 s.1) s

noncomputable def init1 (s : PSt D) (a : Fin D.n) : PSt D :=
  O.upd (insert a s.1, Function.update s.2 a none) a (O.outM a (fun j => (O.kraw j).map
    (blk D (a + 1))))

noncomputable def s0 : PSt D :=
  (List.finRange D.n).foldl O.init1 (∅, fun _ => none)

open Classical in
noncomputable def starK (s : PSt D) : KeyT 𝔼 D.n D.ℓ :=
  fun j => if j ∈ O.close s.2 s.1 then none else (s.2 j).map (blk D 0)

noncomputable def result : Option (Fin hh → 𝔼) := O.out0 (O.starK (O.T^[D.n + 1] O.s0))

end Orc

/-! ## Memory representation -/

structure Bs (HI FHI : ℕ) (D : Data 𝔼) (a : A 𝔼) : Prop where
  kf : a.v 120 = hA (HI + 8 * D.n)
  kp : a.v 121 = hA (HI + 9 * D.n)
  zb : a.v 122 = hA (HI + 10 * D.n)
  cdf : a.v 123 = hA (HI + 0 * D.n)
  cdp : a.v 124 = hA (HI + 1 * D.n)
  rhf : a.v 125 = hA (HI + 2 * D.n)
  rhp : a.v 126 = hA (HI + 3 * D.n)
  krf : a.v 127 = hA (HI + 4 * D.n)
  u : a.v 128 = hA (HI + 5 * D.n)
  z : a.v 129 = hA (HI + 6 * D.n)
  cf : a.v 130 = hA (HI + 7 * D.n)
  ktf : a.v 131 = hA (HI + 11 * D.n)
  c : a.v 132 = hA FHI
  kr : a.v 133 = hA (FHI + D.n * D.m)
  kt : a.v 134 = hA (FHI + 2 * (D.n * D.m))
  out : a.v 135 = hA (FHI + 3 * (D.n * D.m))
  m4 : a.v 136 = 4 * (D.m : ℤ)
  l4 : a.v 137 = 4 * (D.ℓ : ℤ)

/-- An optional vector stored as a flag at `fl` and entries from the field index `base`. -/
def OVec (a : A 𝔼) (fl base : ℕ) {k : ℕ} (v : Option (Fin k → 𝔼)) : Prop :=
  (v = none ∧ a.h fl = 0) ∨
    ∃ x, v = some x ∧ a.h fl = 1 ∧ ∀ r : Fin k, a.fh (base + r) = x r

/-- An optional vector stored as a flag at `fl` and a field pointer at `pt`. -/
def PVec (FHI : ℕ) (a : A 𝔼) (fl pt : ℕ) {k : ℕ} (v : Option (Fin k → 𝔼)) : Prop :=
  (v = none ∧ a.h fl = 0) ∨
    ∃ x y, v = some x ∧ a.h fl = 1 ∧ a.h pt = hA y ∧ y + k ≤ FHI ∧
      ∀ r : Fin k, a.fh (y + r) = x r

/-- Everything that does not change during Protocol 9. -/
structure Fx (HI FHI : ℕ) (D : Data 𝔼) {hh : ℕ} (O : Orc D hh) (a : A 𝔼) : Prop where
  e : Env HI FHI D a
  b : Bs HI FHI D a
  cd : ∀ j : Fin D.n, PVec FHI a (HI + 0 * D.n + j) (HI + 1 * D.n + j) (O.Cdep j)
  kr : ∀ j : Fin D.n, OVec a (HI + 4 * D.n + j) (FHI + D.n * D.m + j * D.m) (O.kraw j)

def Flags (HI : ℕ) (k : ℕ) {n : ℕ} (a : A 𝔼) (S : Finset (Fin n)) : Prop :=
  ∀ j : Fin n, a.h (HI + k * n + j) = if j ∈ S then 1 else 0

structure St (HI FHI : ℕ) (D : Data 𝔼) (a : A 𝔼) (s : Orc.PSt D) : Prop where
  u : Flags HI 5 a s.1
  c : ∀ j : Fin D.n, OVec a (HI + 7 * D.n + j) (FHI + j * D.m) (s.2 j)

theorem row_lt {n m j r : ℕ} (hj : j < n) (hr : r < m) : j * m + r < n * m := by
  calc j * m + r < j * m + m := by omega
    _ = (j + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right m hj

theorem row_inj {m j j' r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : j * m + r = j' * m + r') :
    j = j' ∧ r = r' := by
  have : j = j' := by
    have e1 : (j * m + r) / m = j := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    have e2 : (j' * m + r') / m = j' := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr', Nat.add_zero]
    rw [h] at e1
    omega
  subst this
  exact ⟨rfl, by omega⟩

/-- The fixed part survives any change that keeps the heap below `HI + 5n`, the field heap below
`FHI` and on the `KR` block, and the variables from `100` on. -/
theorem Fx.keep {HI FHI : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh} {a a' : A 𝔼}
    (F : Fx HI FHI D O a) (c : Cst a')
    (hv : ∀ i, 100 ≤ i → a'.v i = a.v i) (hh' : ∀ x < HI + 5 * D.n, a'.h x = a.h x)
    (hf : ∀ y, y < FHI ∨ (FHI + D.n * D.m ≤ y ∧ y < FHI + 2 * (D.n * D.m)) →
      a'.fh y = a.fh y) : Fx HI FHI D O a' := by
  refine ⟨⟨c, F.e.g.agr ⟨fun x hx => hh' x (by omega), fun y hy => hf y (Or.inl hy),
    fun g h _ => hv g h⟩⟩, ?_, ?_, ?_⟩
  · have b := F.b
    exact ⟨(hv _ (by omega)).trans b.kf, (hv _ (by omega)).trans b.kp,
      (hv _ (by omega)).trans b.zb, (hv _ (by omega)).trans b.cdf,
      (hv _ (by omega)).trans b.cdp, (hv _ (by omega)).trans b.rhf,
      (hv _ (by omega)).trans b.rhp, (hv _ (by omega)).trans b.krf,
      (hv _ (by omega)).trans b.u, (hv _ (by omega)).trans b.z,
      (hv _ (by omega)).trans b.cf, (hv _ (by omega)).trans b.ktf,
      (hv _ (by omega)).trans b.c, (hv _ (by omega)).trans b.kr,
      (hv _ (by omega)).trans b.kt, (hv _ (by omega)).trans b.out,
      (hv _ (by omega)).trans b.m4, (hv _ (by omega)).trans b.l4⟩
  · intro j
    have hj := j.isLt
    rcases F.cd j with ⟨e, h0⟩ | ⟨x, y, e, h1, h2, h3, h4⟩
    · exact Or.inl ⟨e, (hh' _ (by omega)).trans h0⟩
    · refine Or.inr ⟨x, y, e, (hh' _ (by omega)).trans h1, (hh' _ (by omega)).trans h2, h3,
        fun r => ?_⟩
      have := r.isLt
      rw [hf _ (Or.inl (by omega))]; exact h4 r
  · intro j
    have hj := j.isLt
    rcases F.kr j with ⟨e, h0⟩ | ⟨x, e, h1, h4⟩
    · exact Or.inl ⟨e, (hh' _ (by omega)).trans h0⟩
    · refine Or.inr ⟨x, e, (hh' _ (by omega)).trans h1, fun r => ?_⟩
      have := row_lt (m := D.m) hj r.isLt
      rw [hf _ (Or.inr ⟨by omega, by omega⟩)]; exact h4 r

theorem St.keep {HI FHI : ℕ} {D : Data 𝔼} {a a' : A 𝔼} {s : Orc.PSt D} (S : St HI FHI D a s)
    (hh' : ∀ x, (HI + 5 * D.n ≤ x ∧ x < HI + 6 * D.n) ∨
      (HI + 7 * D.n ≤ x ∧ x < HI + 8 * D.n) → a'.h x = a.h x)
    (hf : ∀ y, FHI ≤ y → y < FHI + D.n * D.m → a'.fh y = a.fh y) : St HI FHI D a' s := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := j.isLt
    rw [hh' _ (Or.inl ⟨by omega, by omega⟩)]; exact S.u j
  · have hj := j.isLt
    rcases S.c j with ⟨e, h0⟩ | ⟨x, e, h1, h4⟩
    · exact Or.inl ⟨e, (hh' _ (Or.inr ⟨by omega, by omega⟩)).trans h0⟩
    · refine Or.inr ⟨x, e, (hh' _ (Or.inr ⟨by omega, by omega⟩)).trans h1, fun r => ?_⟩
      have := row_lt (m := D.m) hj r.isLt
      rw [hf _ (by omega) (by omega)]; exact h4 r

/-! ## Loading and storing array entries -/

/-- `d := a[v j]` for the integer array whose base address is in variable `base`. -/
def aget (d base j : ℕ) : Blk := idx 57 base j ;; vload d 57
def aset (base j src : ℕ) : Blk := idx 57 base j ;; vstore 57 src

theorem aget_run {a : A 𝔼} (hc : Cst a) {d base j x k : ℕ} (hd : 3 ≤ d) (hbase : base ≠ 57)
    (hb : a.v base = hA x) (hj : a.v j = (k : ℤ)) :
    RunA 𝔽 (aget d base j) a 4 (fun a' => a' = (a.setv 57 (hA (x + k))).setv d (a.h (x + k))) := by
  unfold aget
  refine seqA' (k1 := 3) (k2 := 1) (idx_run hc (d := 57) (by omega) hbase hb hj) ?_ le_rfl
  rintro a1 rfl
  refine lastA (a' := (a.setv 57 (hA (x + k))).setv d (a.h (x + k))) rfl ?_ rfl
  exact e_hload _ d 57 (k := x + k) (by simp)

theorem aset_run {a : A 𝔼} (hc : Cst a) {base j src x k : ℕ} (hbase : base ≠ 57)
    (hsrc : src ≠ 57) (hb : a.v base = hA x) (hj : a.v j = (k : ℤ)) :
    RunA 𝔽 (aset base j src) a 4 (fun a' => a' =
      { a.setv 57 (hA (x + k)) with h := Function.update a.h (x + k) (a.v src) }) := by
  unfold aset
  refine seqA' (k1 := 3) (k2 := 1) (idx_run hc (d := 57) (by omega) hbase hb hj) ?_ le_rfl
  rintro a1 rfl
  refine lastA (a' := { a.setv 57 (hA (x + k)) with
    h := Function.update a.h (x + k) (a.v src) }) rfl ?_ rfl
  show eff _ _ = _
  rw [e_hstore (a.setv 57 (hA (x + k))) 57 src (k := x + k) (by simp)]
  have : (a.setv 57 (hA (x + k))).v src = a.v src := Function.update_of_ne hsrc _ _
  rw [this]

/-! ## The key table -/

/-- `54 := 4 ℓ · (v 40)`. -/
def offs : Blk := vconst 54 0 ;; forUp 58 40 (vadd 54 54 137)

theorem offs_run {HI FHI : ℕ} {D : Data 𝔼} {a : A 𝔼} (hc : Cst a) (b : Bs HI FHI D a) {p : ℕ}
    (hp : a.v 40 = (p : ℤ)) :
    RunA 𝔽 offs a (p * 4 + 4) (fun a' => Cst a' ∧ a'.v 54 = 4 * ((p * D.ℓ : ℕ) : ℤ) ∧
      (∀ i, i ≠ 54 → i ≠ 58 → a'.v i = a.v i) ∧ a'.h = a.h ∧ a'.fh = a.fh ∧ a'.s = a.s ∧
      a'.fs = a.fs ∧ a'.j = a.j) := by
  unfold offs
  refine stepA (k := p * 4 + 3) (a' := a.setv 54 0) rfl (e_vconst a 54 0) ?_
  set a0 := a.setv 54 0 with ha0
  have c0 : Cst a0 := hc.setv (by omega) _
  refine forUp_run (k := 1) p (fun t b => Cst b ∧ b.v 58 = (t : ℤ) ∧ b.v 40 = (p : ℤ) ∧
    b.v 54 = 4 * ((t * D.ℓ : ℕ) : ℤ) ∧ (∀ i, i ≠ 54 → i ≠ 58 → b.v i = a.v i) ∧ b.h = a.h ∧
    b.fh = a.fh ∧ b.s = a.s ∧ b.fs = a.fs ∧ b.j = a.j) (by omega) ?_ ?_ ?_ ?_ le_rfl
  · refine ⟨c0.setv (by omega) _, by simp, ?_, ?_, fun i h1 h2 => ?_, rfl, rfl, rfl, rfl, rfl⟩
    · simp [ha0, Function.update_apply, hp]
    · simp [ha0, Function.update_apply]
    · simp [ha0, Function.update_apply, h1, h2]
  · rintro t _ b ⟨c, h1, h2, _⟩
    exact ⟨c, h1, h2⟩
  · rintro t _ b' ⟨c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have h137 : b'.v 137 = 4 * (D.ℓ : ℤ) := (h4 137 (by omega) (by omega)).trans b.l4
    refine lastA (a' := b'.setv 54 (4 * (((t + 1) * D.ℓ : ℕ) : ℤ))) rfl ?_ ?_
    · rw [e_vadd, h3, h137]
      congr 2
      push_cast; ring
    have e : ∀ i, i ≠ 54 → (b'.setv 54 (4 * (((t + 1) * D.ℓ : ℕ) : ℤ))).v i = b'.v i :=
      fun i h => Function.update_of_ne h _ _
    refine ⟨c.setv (by omega) _, (e 58 (by omega)).trans h1, (c.setv (by omega) _).setv
      (by omega) _, by simp, ?_, ?_, fun i q1 q2 => ?_, h5, h6, h7, h8, h9⟩
    · simp [Function.update_apply, h2]
    · simp [Function.update_apply]
    · simp only [A.setv, Function.update_apply, if_neg q2, if_neg q1]
      exact h4 i q1 q2
  · rintro b ⟨c, _, _, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨c, h3, h4, h5, h6, h7, h8, h9⟩

/-- What building the key table changes. -/
structure KtF (HI n : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ (31 ≤ i ∧ i < 50) ∨ 60 ≤ i → a'.v i = a.v i
  h : ∀ x, ¬ (HI + 8 * n ≤ x ∧ x < HI + 11 * n) → a'.h x = a.h x
  fh : a'.fh = a.fh
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j

def keyTail : Blk :=
  aset 120 50 55 ;; aset 121 50 56 ;; vadd 51 51 136 ;; vadd 52 52 136 ;; vadd 53 53 137

def keyLoop (body : Blk) : Blk :=
  offs ;; vadd 51 132 54 ;; vadd 52 133 54 ;; mov 53 134 ;; forUp 50 107 (body ;; keyTail)

/-- The row pointers seen by the body at row `j` with instance index `p`. -/
structure Rows (FHI : ℕ) (D : Data 𝔼) (p j : ℕ) (a : A 𝔼) : Prop where
  c : a.v 51 = hA (FHI + j * D.m + p * D.ℓ)
  r : a.v 52 = hA (FHI + D.n * D.m + j * D.m + p * D.ℓ)
  t : a.v 53 = hA (FHI + 2 * (D.n * D.m) + j * D.ℓ)

/-- The body leaves the flag in `55` and the pointer in `56`. -/
def KeyRow (a : A 𝔼) {ℓ : ℕ} (K : Option (Fin ℓ → 𝔼)) : Prop :=
  (K = none ∧ a.v 55 = 0) ∨
    ∃ v y, K = some v ∧ a.v 55 = 1 ∧ a.v 56 = hA y ∧ ∀ r : Fin ℓ, a.fh (y + r) = v r

structure BodyF (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ (31 ≤ i ∧ i < 55) ∨ 60 ≤ i → a'.v i = a.v i
  h : a'.h = a.h
  fh : a'.fh = a.fh
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j

theorem keyLoop_run {HI FHI W : ℕ} {D : Data 𝔼} {a : A 𝔼} (S : Sz D W) (hc : Cst a)
    (b : Bs HI FHI D a) (n107 : a.v 107 = (D.n : ℤ)) {p kb : ℕ} (hp : a.v 40 = (p : ℤ))
    (hpn : p ≤ D.n) {body : Blk} (K : KeyT 𝔼 D.n D.ℓ)
    (hbody : ∀ (j : Fin D.n) (a1 : A 𝔼), Cst a1 → KtF HI D.n a a1 → a1.v 50 = (j : ℕ) →
      Rows FHI D p j a1 → RunA 𝔽 body a1 kb (fun a2 => Cst a2 ∧ BodyF a1 a2 ∧ KeyRow a2 (K j))) :
    RunA 𝔽 (keyLoop body) a (W * (kb + 14) + 4 * W + 20) (fun a' => Cst a' ∧
      KtF HI D.n a a' ∧ KeyTab HI a' K) := by
  unfold keyLoop
  have hpW : p ≤ W := hpn.trans S.n
  refine seqA' (k1 := p * 4 + 4) (k2 := W * (kb + 14) + 16) (offs_run hc b hp) ?_ (by omega)
  rintro a1 ⟨c1, h54, v1, h1, fh1, s1, fs1, j1⟩
  refine stepA (k := W * (kb + 14) + 15)
    (a' := a1.setv 51 (hA (FHI + p * D.ℓ))) rfl ?_ ?_ |>.mono (by omega) fun _ h => h
  · rw [e_vadd, v1 132 (by omega) (by omega), b.c, h54, hA_add]
  set a2 := a1.setv 51 (hA (FHI + p * D.ℓ)) with ha2
  refine stepA (k := W * (kb + 14) + 14)
    (a' := a2.setv 52 (hA (FHI + D.n * D.m + p * D.ℓ))) rfl ?_ ?_ |>.mono (by omega)
      fun _ h => h
  · have e1 : a2.v 133 = hA (FHI + D.n * D.m) := by
      simp [ha2, Function.update_apply, v1 133 (by omega) (by omega), b.kr]
    have e2 : a2.v 54 = 4 * ((p * D.ℓ : ℕ) : ℤ) := by simp [ha2, Function.update_apply, h54]
    rw [e_vadd, e1, e2, ← hA_add]
  set a3 := a2.setv 52 (hA (FHI + D.n * D.m + p * D.ℓ)) with ha3
  have c3 : Cst a3 := (c1.setv (by omega) _).setv (by omega) _
  refine seqA' (k1 := 1) (k2 := W * (kb + 14) + 8) (mov_run c3 53 134) ?_ (by omega)
  rintro a4 rfl
  set a4 := a3.setv 53 (a3.v 134) with ha4
  have c4 : Cst a4 := c3.setv (by omega) _
  have a4v : ∀ i, i ≠ 51 → i ≠ 52 → i ≠ 53 → i ≠ 54 → i ≠ 58 → a4.v i = a.v i := by
    intro i q1 q2 q3 q4 q5
    simp only [ha4, ha3, ha2, A.setv, Function.update_apply, if_neg q3, if_neg q2, if_neg q1]
    exact v1 i q4 q5
  have h134 : a3.v 134 = hA (FHI + 2 * (D.n * D.m)) := by
    simp [ha3, ha2, Function.update_apply, v1 134 (by omega) (by omega), b.kt]
  have k4 : KtF HI D.n a a4 := by
    refine ⟨fun i h => a4v i (by omega) (by omega) (by omega) (by omega) (by omega),
      fun x _ => ?_, ?_, ?_, ?_, ?_⟩
    · show a1.h x = a.h x; rw [h1]
    · exact fh1
    · exact s1
    · exact fs1
    · exact j1
  -- the loop invariant
  set I : ℕ → A 𝔼 → Prop := fun t q => Cst q ∧ q.v 50 = (t : ℤ) ∧ q.v 107 = (D.n : ℤ) ∧
    KtF HI D.n a q ∧ Rows FHI D p t q ∧
    (∀ j : Fin D.n, (j : ℕ) < t → (K j = none ∧ q.h (HI + 8 * D.n + j) = 0) ∨
      ∃ v y, K j = some v ∧ q.h (HI + 8 * D.n + j) = 1 ∧ q.h (HI + 9 * D.n + j) = hA y ∧
        ∀ r : Fin D.ℓ, q.fh (y + r) = v r) with hI
  refine forUp_run (k := kb + 11) D.n I (by omega) ?_ ?_ ?_ ?_ (K := W * (kb + 14) + 8) ?_
  · have r0 : Rows FHI D p 0 (a4.setv 50 0) := by
      refine ⟨?_, ?_, ?_⟩
      · simp [ha4, ha3, ha2, Function.update_apply]
      · simp [ha4, ha3, ha2, Function.update_apply]
      · simp [ha4, Function.update_apply, h134]
    refine ⟨c4.setv (by omega) _, by simp, ?_, ?_, r0, fun j hj => by omega⟩
    · show Function.update a4.v 50 0 107 = _
      rw [Function.update_of_ne (by omega),
        a4v 107 (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact n107
    · refine ⟨fun i h => ?_, k4.h, k4.fh, k4.s, k4.fs, k4.j⟩
      show Function.update a4.v 50 0 i = a.v i
      rw [Function.update_of_ne (by omega)]
      exact k4.v i h
  · rintro t _ q ⟨c, h50, h107, _⟩
    exact ⟨c, h50, h107⟩
  · rintro t ht q ⟨cq, h50, h107, kq, rq, hrows⟩
    refine seqA' (k1 := kb) (k2 := 11) (hbody ⟨t, ht⟩ q cq kq h50 rq) ?_ le_rfl
    rintro q1 ⟨cq1, bf, kr⟩
    have h50' : q1.v 50 = (t : ℤ) := (bf.v 50 (by omega)).trans h50
    have h120 : q1.v 120 = hA (HI + 8 * D.n) := by
      rw [bf.v 120 (by omega), kq.v 120 (by omega)]; exact b.kf
    unfold keyTail
    refine seqA' (k1 := 4) (k2 := 7) (aset_run cq1 (by omega) (by omega) h120 h50') ?_ le_rfl
    rintro q2 rfl
    set q2 : A 𝔼 := { q1.setv 57 (hA (HI + 8 * D.n + t)) with
      h := Function.update q1.h (HI + 8 * D.n + t) (q1.v 55) } with hq2
    have cq2 : Cst q2 := ⟨by simp [hq2, Function.update_apply, cq1.z],
      by simp [hq2, Function.update_apply, cq1.o], by simp [hq2, Function.update_apply, cq1.f]⟩
    have q2v : ∀ i, i ≠ 57 → q2.v i = q1.v i := fun i h => Function.update_of_ne h _ _
    have h121 : q2.v 121 = hA (HI + 9 * D.n) := by
      rw [q2v 121 (by omega), bf.v 121 (by omega), kq.v 121 (by omega)]; exact b.kp
    refine seqA' (k1 := 4) (k2 := 3) (aset_run cq2 (j := 50) (src := 56) (k := t) (by omega)
      (by omega) h121 ((q2v 50 (by omega)).trans h50')) ?_ le_rfl
    rintro q3 rfl
    set q3 : A 𝔼 := { q2.setv 57 (hA (HI + 9 * D.n + t)) with
      h := Function.update q2.h (HI + 9 * D.n + t) (q2.v 56) } with hq3
    have q3v : ∀ i, i ≠ 57 → q3.v i = q1.v i := by
      intro i h
      show Function.update q2.v 57 _ i = _
      rw [Function.update_of_ne h]; exact q2v i h
    have rq1 : Rows FHI D p t q1 := ⟨(bf.v 51 (by omega)).trans rq.c,
      (bf.v 52 (by omega)).trans rq.r, (bf.v 53 (by omega)).trans rq.t⟩
    have h136 : q1.v 136 = 4 * (D.m : ℤ) := by
      rw [bf.v 136 (by omega), kq.v 136 (by omega)]; exact b.m4
    have h137 : q1.v 137 = 4 * (D.ℓ : ℤ) := by
      rw [bf.v 137 (by omega), kq.v 137 (by omega)]; exact b.l4
    have e51 : FHI + (t + 1) * D.m + p * D.ℓ = FHI + t * D.m + p * D.ℓ + D.m := by
      rw [Nat.succ_mul]; omega
    have e52 : FHI + D.n * D.m + (t + 1) * D.m + p * D.ℓ
        = FHI + D.n * D.m + t * D.m + p * D.ℓ + D.m := by
      rw [Nat.succ_mul t D.m]; omega
    have e53 : FHI + 2 * (D.n * D.m) + (t + 1) * D.ℓ
        = FHI + 2 * (D.n * D.m) + t * D.ℓ + D.ℓ := by
      rw [Nat.succ_mul t D.ℓ]; omega
    set q4 := q3.setv 51 (hA (FHI + (t + 1) * D.m + p * D.ℓ)) with hq4
    refine stepA (k := 2) (a' := q4) rfl ?_ ?_
    · rw [e_vadd, q3v 51 (by omega), q3v 136 (by omega), rq1.c, h136, hq4, e51, ← hA_add]
    set q5 := q4.setv 52 (hA (FHI + D.n * D.m + (t + 1) * D.m + p * D.ℓ)) with hq5
    refine stepA (k := 1) (a' := q5) rfl ?_ ?_
    · have a1' : q4.v 52 = q1.v 52 := by
        simp only [hq4, A.setv, Function.update_apply, if_neg (show (52 : ℕ) ≠ 51 by omega)]
        exact q3v 52 (by omega)
      have a2' : q4.v 136 = q1.v 136 := by
        simp only [hq4, A.setv, Function.update_apply, if_neg (show (136 : ℕ) ≠ 51 by omega)]
        exact q3v 136 (by omega)
      rw [e_vadd, a1', a2', rq1.r, h136, hq5, e52, ← hA_add]
    set q6 := q5.setv 53 (hA (FHI + 2 * (D.n * D.m) + (t + 1) * D.ℓ)) with hq6
    refine lastA (a' := q6) rfl ?_ ?_
    · have a1' : q5.v 53 = q1.v 53 := by
        simp only [hq5, hq4, A.setv, Function.update_apply,
          if_neg (show (53 : ℕ) ≠ 51 by omega), if_neg (show (53 : ℕ) ≠ 52 by omega)]
        exact q3v 53 (by omega)
      have a2' : q5.v 137 = q1.v 137 := by
        simp only [hq5, hq4, A.setv, Function.update_apply,
          if_neg (show (137 : ℕ) ≠ 51 by omega), if_neg (show (137 : ℕ) ≠ 52 by omega)]
        exact q3v 137 (by omega)
      rw [e_vadd, a1', a2', rq1.t, h137, hq6, e53, ← hA_add]
    have q6v : ∀ i, i ≠ 51 → i ≠ 52 → i ≠ 53 → i ≠ 57 → q6.v i = q1.v i := by
      intro i w1 w2 w3 w4
      simp only [hq6, hq5, hq4, A.setv, Function.update_apply, if_neg w3, if_neg w2, if_neg w1]
      exact q3v i w4
    have c6 : Cst q6 := ⟨(q6v 0 (by omega) (by omega) (by omega) (by omega)).trans cq1.z,
      (q6v 1 (by omega) (by omega) (by omega) (by omega)).trans cq1.o,
      (q6v 2 (by omega) (by omega) (by omega) (by omega)).trans cq1.f⟩
    have q6h : q6.h = Function.update (Function.update q1.h (HI + 8 * D.n + t) (q1.v 55))
        (HI + 9 * D.n + t) (q1.v 56) := by
      show Function.update q2.h _ (q2.v 56) = _
      rw [q2v 56 (by omega)]
    have q6fh : q6.fh = q.fh := bf.fh
    refine ⟨c6, (q6v 50 (by omega) (by omega) (by omega) (by omega)).trans h50',
      c6.setv (by omega) _, by simp, ?_, ?_, ?_, ?_⟩
    · show Function.update q6.v 50 ((t : ℤ) + 1) 107 = _
      rw [Function.update_of_ne (by omega), q6v 107 (by omega) (by omega) (by omega) (by omega),
        bf.v 107 (by omega)]
      exact h107
    · refine ⟨fun i h => ?_, fun x hx => ?_, q6fh.trans kq.fh, bf.s.trans kq.s,
        bf.fs.trans kq.fs, bf.j.trans kq.j⟩
      · show Function.update q6.v 50 ((t : ℤ) + 1) i = a.v i
        rw [Function.update_of_ne (by omega), q6v i (by omega) (by omega) (by omega) (by omega),
          bf.v i (by omega)]
        exact kq.v i h
      · show q6.h x = a.h x
        rw [q6h, Function.update_of_ne (by omega), Function.update_of_ne (by omega), bf.h]
        exact kq.h x hx
    · refine ⟨?_, ?_, ?_⟩
      · simp [hq6, hq5, hq4, Function.update_apply]
      · simp [hq6, hq5, Function.update_apply]
      · simp [hq6, Function.update_apply]
    · intro j hj
      have hjn := j.isLt
      show (K j = none ∧ q6.h _ = 0) ∨ ∃ v y, K j = some v ∧ q6.h _ = 1 ∧ q6.h _ = hA y ∧
        ∀ r : Fin D.ℓ, q6.fh (y + r) = v r
      rw [q6h, q6fh]
      by_cases hjt : (j : ℕ) = t
      · have ej : (⟨t, ht⟩ : Fin D.n) = j := Fin.ext hjt.symm
        rw [hjt]
        rw [ej] at kr
        have r1 : Function.update (Function.update q1.h (HI + 8 * D.n + t) (q1.v 55))
            (HI + 9 * D.n + t) (q1.v 56) (HI + 8 * D.n + t) = q1.v 55 := by
          rw [Function.update_of_ne (by omega), Function.update_self]
        rw [r1, Function.update_self]
        rcases kr with ⟨e, h55⟩ | ⟨v, y, e, h55, h56, hvec⟩
        · exact Or.inl ⟨e, h55⟩
        · refine Or.inr ⟨v, y, e, h55, h56, fun r => ?_⟩
          rw [← bf.fh]; exact hvec r
      · have r1 : Function.update (Function.update q1.h (HI + 8 * D.n + t) (q1.v 55))
            (HI + 9 * D.n + t) (q1.v 56) (HI + 8 * D.n + j) = q.h (HI + 8 * D.n + j) := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), bf.h]
        have r2 : Function.update (Function.update q1.h (HI + 8 * D.n + t) (q1.v 55))
            (HI + 9 * D.n + t) (q1.v 56) (HI + 9 * D.n + j) = q.h (HI + 9 * D.n + j) := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), bf.h]
        rw [r1, r2]
        exact hrows j (by omega)
  · rintro q ⟨cq, _, _, kq, _, hrows⟩
    refine ⟨cq, kq, HI + 8 * D.n, HI + 9 * D.n, by omega, by omega, ?_, ?_,
      fun j => hrows j j.isLt⟩
    · rw [kq.v 120 (by omega)]; exact b.kf
    · rw [kq.v 121 (by omega)]; exact b.kp
  · have : D.n * (kb + 11 + 3) ≤ W * (kb + 14) := Nat.mul_le_mul S.n (by omega)
    omega

end RoundOptVSS.Supplement.DevLC
end

section
/-! The four key tables, the extraction blocks and the loops of Protocol 9. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## Row bodies -/

def bodyRaw : Blk := aget 55 127 50 ;; mov 56 52

def bodySearch : Blk :=
  aget 55 123 50 ;; Blk.ifLt 0 55 (aget 55 130 50) Blk.skip ;; mov 56 51

def bodyRec : Blk :=
  aget 55 129 50 ;;
    Blk.ifLt 0 55
      (aget 55 123 50 ;; Blk.ifLt 0 55 (aget 55 131 50 ;; mov 56 53) Blk.skip)
      (aget 55 130 50 ;; mov 56 51)

def bodyFinal : Blk :=
  aget 55 129 50 ;; Blk.ifLt 0 55 (vconst 55 0) (aget 55 130 50 ;; mov 56 51)

theorem BodyF.rfl' (a : A 𝔼) : BodyF a a := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem BodyF.setv {a b : A 𝔼} (x : BodyF a b) {d : ℕ} (hd : 55 ≤ d) (hd' : d < 60) (z : ℤ) :
    BodyF a (b.setv d z) := by
  refine ⟨fun i h => ?_, x.h, x.fh, x.s, x.fs, x.j⟩
  show Function.update b.v d z i = a.v i
  rw [Function.update_of_ne (by omega)]; exact x.v i h
theorem BodyF.cst {a a' : A 𝔼} (x : BodyF a a') (c : Cst a) : Cst a' :=
  ⟨(x.v 0 (by omega)).trans c.z, (x.v 1 (by omega)).trans c.o, (x.v 2 (by omega)).trans c.f⟩

/-- `aget` into variable `55` inside a row body. -/
theorem aget55 {a q : A 𝔼} (f : BodyF a q) (c : Cst a) {base x j : ℕ} (hb : a.v base = hA x)
    (hbase : 100 ≤ base) (hj : a.v 50 = (j : ℤ)) :
    RunA 𝔽 (aget 55 base 50) q 4 (fun q' => BodyF a q' ∧ q'.v 55 = a.h (x + j) ∧
      (∀ i, i ≠ 55 → i ≠ 57 → q'.v i = q.v i)) := by
  refine (aget_run (f.cst c) (by omega) (by omega) ((f.v base (by omega)).trans hb)
    ((f.v 50 (by omega)).trans hj)).mono le_rfl ?_
  rintro q' rfl
  refine ⟨(f.setv (d := 57) (by omega) (by omega) _).setv (by omega) (by omega) _, ?_, ?_⟩
  · simp [f.h]
  · intro i h1 h2
    simp [Function.update_apply, h1, h2]

theorem mov56 {a q : A 𝔼} (f : BodyF a q) (c : Cst a) (s : ℕ) :
    RunA 𝔽 (mov 56 s) q 1 (fun q' => BodyF a q' ∧ q'.v 56 = q.v s ∧
      (∀ i, i ≠ 56 → q'.v i = q.v i)) := by
  refine (mov_run (f.cst c) 56 s).mono le_rfl ?_
  rintro q' rfl
  exact ⟨f.setv (by omega) (by omega) _, by simp, fun i h => Function.update_of_ne h _ _⟩

section Bodies

variable {HI FHI W : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh}

/-- The row of a block read from a stored vector of length `m`. -/
theorem blk_row {a : A 𝔼} {base j p : ℕ} (hp : p ≤ D.n) (x : Fin D.m → 𝔼)
    (h : ∀ r : Fin D.m, a.fh (base + j * D.m + r) = x r) :
    ∀ r : Fin D.ℓ, a.fh (base + j * D.m + p * D.ℓ + r) = blk D p x r := by
  intro r
  have hr := r.isLt
  have : p * D.ℓ + (r : ℕ) < D.m := row_lt (n := D.n + 1) (by omega) hr
  have e := h ⟨_, this⟩
  unfold blk
  rw [dif_pos this, ← e]
  congr 1
  simp only
  omega

theorem Flags.bit {k n : ℕ} {a : A 𝔼} {S : Finset (Fin n)} (F : Flags HI k a S) (j : Fin n) :
    (j ∈ S ∧ a.h (HI + k * n + j) = 1) ∨ (j ∉ S ∧ a.h (HI + k * n + j) = 0) := by
  have := F j
  by_cases h : j ∈ S
  · exact Or.inl ⟨h, by rw [this, if_pos h]⟩
  · exact Or.inr ⟨h, by rw [this, if_neg h]⟩

theorem mem_bad {O : Orc D hh} (j : Fin D.n) : j ∈ O.bad ↔ O.Cdep j = none := by
  classical
  simp [Orc.bad]

theorem bodyRaw_run {a : A 𝔼} (F : Fx HI FHI D O a) {p : ℕ} (hp : p ≤ D.n) (j : Fin D.n)
    {a1 : A 𝔼} (c1 : Cst a1) (k : KtF HI D.n a a1) (h50 : a1.v 50 = (j : ℕ))
    (rr : Rows FHI D p j a1) :
    RunA 𝔽 bodyRaw a1 20 (fun a2 => Cst a2 ∧ BodyF a1 a2 ∧
      KeyRow a2 ((O.kraw j).map (blk D p))) := by
  unfold bodyRaw
  have hj := j.isLt
  have h127 : a1.v 127 = hA (HI + 4 * D.n) := (k.v 127 (by omega)).trans F.b.krf
  refine seqA' (k1 := 4) (k2 := 1) (aget55 (BodyF.rfl' a1) c1 h127 (by omega) h50) ?_ (by omega)
  rintro q1 ⟨f1, e55, o1⟩
  refine (mov56 f1 c1 52).mono le_rfl ?_
  rintro q2 ⟨f2, e56, o2⟩
  refine ⟨f2.cst c1, f2, ?_⟩
  have g55 : q2.v 55 = a.h (HI + 4 * D.n + j) := by
    rw [o2 55 (by omega), e55, k.h _ (by omega)]
  rcases F.kr j with ⟨e, h0⟩ | ⟨x, e, h1, hv⟩
  · exact Or.inl ⟨by rw [e]; rfl, g55.trans h0⟩
  · refine Or.inr ⟨blk D p x, FHI + D.n * D.m + j * D.m + p * D.ℓ, by rw [e]; rfl,
      g55.trans h1, ?_, ?_⟩
    · rw [e56, o1 52 (by omega) (by omega)]; exact rr.r
    · rw [f2.fh, k.fh]
      exact blk_row hp x hv

theorem bodySearch_run {a : A 𝔼} (F : Fx HI FHI D O a) {s : Orc.PSt D} (T : St HI FHI D a s)
    {b : Fin D.n} (j : Fin D.n)
    {a1 : A 𝔼} (c1 : Cst a1) (k : KtF HI D.n a a1) (h50 : a1.v 50 = (j : ℕ))
    (rr : Rows FHI D (b + 1) j a1) :
    RunA 𝔽 bodySearch a1 20 (fun a2 => Cst a2 ∧ BodyF a1 a2 ∧
      KeyRow a2 (O.sKeys b s.2 j)) := by
  unfold bodySearch
  have hj := j.isLt
  have hb := b.isLt
  have h123 : a1.v 123 = hA (HI + 0 * D.n) := (k.v 123 (by omega)).trans F.b.cdf
  have h130 : a1.v 130 = hA (HI + 7 * D.n) := (k.v 130 (by omega)).trans F.b.cf
  refine seqA' (k1 := 4) (k2 := 8) (aget55 (BodyF.rfl' a1) c1 h123 (by omega) h50) ?_ (by omega)
  rintro q1 ⟨f1, e55, o1⟩
  have e55' : q1.v 55 = a.h (HI + 0 * D.n + j) := by rw [e55, k.h _ (by omega)]
  -- after the conditional
  refine seqA' (k1 := 6) (k2 := 1)
    (Q1 := fun q2 => BodyF a1 q2 ∧ q2.v 51 = a1.v 51 ∧
      ((j ∈ O.bad ∧ q2.v 55 = 0) ∨ (j ∉ O.bad ∧ q2.v 55 = a.h (HI + 7 * D.n + j)))) ?_ ?_ (by omega)
  · have z1 : q1.v 0 = 0 := (f1.cst c1).z
    rcases F.cd j with ⟨e, h0⟩ | ⟨x, y, e, h1, _⟩
    · refine ifA (k := 4) (fun h => ?_) (fun _ => ?_)
      · rw [z1, e55', h0] at h; omega
      · exact skipA ⟨f1.cst c1, f1, o1 51 (by omega) (by omega),
          Or.inl ⟨(mem_bad j).2 e, e55'.trans h0⟩⟩
    · refine ifA (k := 4) (fun _ => ?_) (fun h => ?_)
      · refine (aget55 f1 c1 h130 (by omega) h50).mono le_rfl ?_
        rintro q2 ⟨f2, g55, o2⟩
        refine ⟨f2, (o2 51 (by omega) (by omega)).trans (o1 51 (by omega) (by omega)),
          Or.inr ⟨fun hm => ?_, by rw [g55, k.h _ (by omega)]⟩⟩
        rw [mem_bad j, e] at hm
        exact absurd hm (by simp)
      · rw [z1, e55', h1] at h; omega
  rintro q2 ⟨f2, e51, hcase⟩
  refine (mov56 f2 c1 51).mono le_rfl ?_
  rintro q3 ⟨f3, e56, o3⟩
  refine ⟨f3.cst c1, f3, ?_⟩
  have g55 : q3.v 55 = q2.v 55 := o3 55 (by omega)
  unfold Orc.sKeys
  rcases hcase with ⟨hm, h0⟩ | ⟨hm, h1⟩
  · exact Or.inl ⟨by rw [if_pos hm], g55.trans h0⟩
  rw [if_neg hm]
  rcases T.c j with ⟨e, h0⟩ | ⟨x, e, h1', hv⟩
  · exact Or.inl ⟨by rw [e]; rfl, (g55.trans h1).trans h0⟩
  · refine Or.inr ⟨blk D (b + 1) x, FHI + j * D.m + (b + 1) * D.ℓ, by rw [e]; rfl,
      (g55.trans h1).trans h1', ?_, ?_⟩
    · rw [e56, e51]; exact rr.c
    · rw [f3.fh, k.fh]
      exact blk_row (by omega) x hv

/-- The result of `Search` stored in `KT`. -/
def KtRows (HI FHI : ℕ) (D : Data 𝔼) (a : A 𝔼) (kt : KeyT 𝔼 D.n D.ℓ) : Prop :=
  ∀ j : Fin D.n, OVec a (HI + 11 * D.n + j) (FHI + 2 * (D.n * D.m) + j * D.ℓ) (kt j)

theorem bodyRec_run {a : A 𝔼} (F : Fx HI FHI D O a) {s : Orc.PSt D} (T : St HI FHI D a s)
    {Z : Finset (Fin D.n)} (TZ : Flags HI 6 a Z) {kt : KeyT 𝔼 D.n D.ℓ}
    (TK : KtRows HI FHI D a kt) {b : Fin D.n} (j : Fin D.n)
    {a1 : A 𝔼} (c1 : Cst a1) (k : KtF HI D.n a a1) (h50 : a1.v 50 = (j : ℕ))
    (rr : Rows FHI D (b + 1) j a1) :
    RunA 𝔽 bodyRec a1 24 (fun a2 => Cst a2 ∧ BodyF a1 a2 ∧
      KeyRow a2 (O.rKeys b Z s.2 kt j)) := by
  unfold bodyRec
  have hj := j.isLt
  have hb := b.isLt
  have h123 : a1.v 123 = hA (HI + 0 * D.n) := (k.v 123 (by omega)).trans F.b.cdf
  have h129 : a1.v 129 = hA (HI + 6 * D.n) := (k.v 129 (by omega)).trans F.b.z
  have h130 : a1.v 130 = hA (HI + 7 * D.n) := (k.v 130 (by omega)).trans F.b.cf
  have h131 : a1.v 131 = hA (HI + 11 * D.n) := (k.v 131 (by omega)).trans F.b.ktf
  refine seqA' (k1 := 4) (k2 := 18) (aget55 (BodyF.rfl' a1) c1 h129 (by omega) h50) ?_ (by omega)
  rintro q1 ⟨f1, e55, o1⟩
  have e55' : q1.v 55 = a.h (HI + 6 * D.n + j) := by rw [e55, k.h _ (by omega)]
  have z1 : q1.v 0 = 0 := (f1.cst c1).z
  unfold Orc.rKeys
  rcases TZ.bit j with ⟨hm, h1⟩ | ⟨hm, h0⟩
  swap
  · refine (ifA (k := 16) (fun h => ?_) (fun _ => ?_)).mono (by omega) fun _ h => h
    · rw [z1, e55', h0] at h; omega
    rw [if_pos hm]
    refine seqA' (k1 := 4) (k2 := 1) (aget55 f1 c1 h130 (by omega) h50) ?_ (by omega)
    rintro q2 ⟨f2, g55, o2⟩
    refine (mov56 f2 c1 51).mono le_rfl ?_
    rintro q3 ⟨f3, e56, o3⟩
    refine ⟨f3.cst c1, f3.cst c1, f3, ?_⟩
    have g : q3.v 55 = a.h (HI + 7 * D.n + j) := by
      rw [o3 55 (by omega), g55, k.h _ (by omega)]
    rcases T.c j with ⟨e, h0'⟩ | ⟨x, e, h1', hv⟩
    · exact Or.inl ⟨by rw [e]; rfl, g.trans h0'⟩
    · refine Or.inr ⟨blk D (b + 1) x, FHI + j * D.m + (b + 1) * D.ℓ, by rw [e]; rfl,
        g.trans h1', ?_, ?_⟩
      · rw [e56, o2 51 (by omega) (by omega), o1 51 (by omega) (by omega)]; exact rr.c
      · rw [f3.fh, k.fh]
        exact blk_row (by omega) x hv
  refine (ifA (k := 16) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
  swap
  · rw [z1, e55', h1] at h; omega
  rw [if_neg (not_not_intro hm)]
  refine seqA' (k1 := 4) (k2 := 8) (aget55 f1 c1 h123 (by omega) h50) ?_ (by omega)
  rintro q2 ⟨f2, g55, o2⟩
  have g55' : q2.v 55 = a.h (HI + 0 * D.n + j) := by rw [g55, k.h _ (by omega)]
  have z2 : q2.v 0 = 0 := (f2.cst c1).z
  rcases F.cd j with ⟨e, h0⟩ | ⟨x, y, e, h1c, _⟩
  · refine (ifA (k := 6) (fun h => ?_) (fun _ => ?_)).mono (by omega) fun _ h => h
    · rw [z2, g55', h0] at h; omega
    refine skipA ⟨f2.cst c1, f2.cst c1, f2, Or.inl ⟨by rw [if_pos ((mem_bad j).2 e)],
      g55'.trans h0⟩⟩
  refine (ifA (k := 6) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
  swap
  · rw [z2, g55', h1c] at h; omega
  have nb : j ∉ O.bad := fun hm' => by
    rw [mem_bad j, e] at hm'; exact absurd hm' (by simp)
  rw [if_neg nb]
  refine seqA' (k1 := 4) (k2 := 1) (aget55 f2 c1 h131 (by omega) h50) ?_ (by omega)
  rintro q3 ⟨f3, g3, o3⟩
  refine (mov56 f3 c1 53).mono le_rfl ?_
  rintro q4 ⟨f4, e56, o4⟩
  refine ⟨f4.cst c1, f4, ?_⟩
  have g : q4.v 55 = a.h (HI + 11 * D.n + j) := by
    rw [o4 55 (by omega), g3, k.h _ (by omega)]
  rcases TK j with ⟨e', h0'⟩ | ⟨x', e', h1', hv⟩
  · exact Or.inl ⟨e', g.trans h0'⟩
  · refine Or.inr ⟨x', FHI + 2 * (D.n * D.m) + j * D.ℓ, e', g.trans h1', ?_, ?_⟩
    · rw [e56, o3 53 (by omega) (by omega), o2 53 (by omega) (by omega),
        o1 53 (by omega) (by omega)]
      exact rr.t
    · rw [f4.fh, k.fh]; exact hv

theorem bodyFinal_run {a : A 𝔼} (F : Fx HI FHI D O a) {s : Orc.PSt D} (T : St HI FHI D a s)
    (TZ : Flags HI 6 a (O.close s.2 s.1)) (j : Fin D.n)
    {a1 : A 𝔼} (c1 : Cst a1) (k : KtF HI D.n a a1) (h50 : a1.v 50 = (j : ℕ))
    (rr : Rows FHI D 0 j a1) :
    RunA 𝔽 bodyFinal a1 20 (fun a2 => Cst a2 ∧ BodyF a1 a2 ∧ KeyRow a2 (O.starK s j)) := by
  unfold bodyFinal
  have hj := j.isLt
  have h129 : a1.v 129 = hA (HI + 6 * D.n) := (k.v 129 (by omega)).trans F.b.z
  have h130 : a1.v 130 = hA (HI + 7 * D.n) := (k.v 130 (by omega)).trans F.b.cf
  refine seqA' (k1 := 4) (k2 := 10) (aget55 (BodyF.rfl' a1) c1 h129 (by omega) h50) ?_ (by omega)
  rintro q1 ⟨f1, e55, o1⟩
  have e55' : q1.v 55 = a.h (HI + 6 * D.n + j) := by rw [e55, k.h _ (by omega)]
  have z1 : q1.v 0 = 0 := (f1.cst c1).z
  unfold Orc.starK
  rcases TZ.bit j with ⟨hm, h1⟩ | ⟨hm, h0⟩
  · refine (ifA (k := 8) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
    swap
    · rw [z1, e55', h1] at h; omega
    refine (lastA (a' := q1.setv 55 0) rfl (e_vconst q1 55 0) ?_).mono (by omega) fun _ h => h
    refine ⟨(f1.setv (by omega) (by omega) _).cst c1, f1.setv (by omega) (by omega) _,
      Or.inl ⟨by rw [if_pos hm], by simp⟩⟩
  refine (ifA (k := 8) (fun h => ?_) (fun _ => ?_)).mono (by omega) fun _ h => h
  · rw [z1, e55', h0] at h; omega
  rw [if_neg hm]
  refine seqA' (k1 := 4) (k2 := 1) (aget55 f1 c1 h130 (by omega) h50) ?_ (by omega)
  rintro q2 ⟨f2, g55, o2⟩
  refine (mov56 f2 c1 51).mono le_rfl ?_
  rintro q3 ⟨f3, e56, o3⟩
  refine ⟨f3.cst c1, f3.cst c1, f3, ?_⟩
  have g : q3.v 55 = a.h (HI + 7 * D.n + j) := by
    rw [o3 55 (by omega), g55, k.h _ (by omega)]
  rcases T.c j with ⟨e, h0'⟩ | ⟨x, e, h1', hv⟩
  · exact Or.inl ⟨by rw [e]; rfl, g.trans h0'⟩
  · refine Or.inr ⟨blk D 0 x, FHI + j * D.m + 0 * D.ℓ, by rw [e]; rfl, g.trans h1', ?_, ?_⟩
    · rw [e56, o2 51 (by omega) (by omega), o1 51 (by omega) (by omega)]; exact rr.c
    · rw [f3.fh, k.fh]
      exact blk_row (by omega) x hv

end Bodies

/-! ## The indicator of `Z \ bad` and the copy of `U` into `Z` -/

def zbLoop : Blk :=
  forUp 50 107 (aget 55 129 50 ;; Blk.ifLt 0 55 (aget 55 123 50) Blk.skip ;; aset 122 50 55)

def copyU : Blk := forUp 50 107 (aget 55 128 50 ;; aset 129 50 55)

/-- A loop that fills one integer array of length `n`, entry `j` from the old memory. -/
theorem fill_run {n W : ℕ} {a : A 𝔼} {body : Blk} {dst kb : ℕ} (val : ℕ → ℤ) (hn : n ≤ W)
    (hc : Cst a) (n107 : a.v 107 = (n : ℤ))
    (hbody : ∀ j < n, ∀ q : A 𝔼, Cst q → (∀ i, i < 3 ∨ (31 ≤ i ∧ i < 50) ∨ 60 ≤ i →
        q.v i = a.v i) → (∀ x, ¬ (dst ≤ x ∧ x < dst + n) → q.h x = a.h x) → q.fh = a.fh →
        q.v 50 = (j : ℤ) → RunA 𝔽 body q kb (fun q' => Cst q' ∧
          (∀ i, i < 3 ∨ (31 ≤ i ∧ i < 55) ∨ 60 ≤ i → q'.v i = q.v i) ∧
          q'.h = Function.update q.h (dst + j) (val j) ∧ q'.fh = q.fh ∧ q'.s = q.s ∧
          q'.fs = q.fs ∧ q'.j = q.j)) :
    RunA 𝔽 (forUp 50 107 body) a (W * (kb + 3) + 3) (fun a' => Cst a' ∧
      (∀ i, i < 3 ∨ (31 ≤ i ∧ i < 50) ∨ 60 ≤ i → a'.v i = a.v i) ∧
      (∀ x, ¬ (dst ≤ x ∧ x < dst + n) → a'.h x = a.h x) ∧ (∀ j < n, a'.h (dst + j) = val j) ∧
      a'.fh = a.fh ∧ a'.s = a.s ∧ a'.fs = a.fs ∧ a'.j = a.j) := by
  set I : ℕ → A 𝔼 → Prop := fun t q => Cst q ∧ q.v 50 = (t : ℤ) ∧ q.v 107 = (n : ℤ) ∧
    (∀ i, i < 3 ∨ (31 ≤ i ∧ i < 50) ∨ 60 ≤ i → q.v i = a.v i) ∧
    (∀ x, ¬ (dst ≤ x ∧ x < dst + n) → q.h x = a.h x) ∧ (∀ j < t, j < n → q.h (dst + j) = val j) ∧
    q.fh = a.fh ∧ q.s = a.s ∧ q.fs = a.fs ∧ q.j = a.j with hI
  refine forUp_run (k := kb) n I (by omega) ?_ ?_ ?_ ?_ ?_
  · have e : ∀ i, i ≠ 50 → (a.setv 50 0).v i = a.v i := fun i h => Function.update_of_ne h _ _
    exact ⟨hc.setv (by omega) _, by simp, (e 107 (by omega)).trans n107,
      fun i h => e i (by omega), fun _ _ => rfl, fun j hj => by omega, rfl, rfl, rfl, rfl⟩
  · rintro t _ q ⟨c, h1, h2, _⟩
    exact ⟨c, h1, h2⟩
  · rintro t ht q ⟨cq, h50, h107, hv, hh', hval, hfh, hs, hfs, hj⟩
    refine (hbody t ht q cq hv hh' hfh h50).mono le_rfl ?_
    rintro q' ⟨cq', fv, fh', ffh, fs', ffs, fj⟩
    have e : ∀ i, i ≠ 50 → (q'.setv 50 ((t : ℤ) + 1)).v i = q'.v i :=
      fun i h => Function.update_of_ne h _ _
    refine ⟨cq', (fv 50 (by omega)).trans h50, cq'.setv (by omega) _, by simp,
      (e 107 (by omega)).trans ((fv 107 (by omega)).trans h107),
      fun i h => (e i (by omega)).trans ((fv i (by omega)).trans (hv i h)), ?_, ?_,
      ffh.trans hfh, fs'.trans hs, ffs.trans hfs, fj.trans hj⟩
    · intro x hx
      show q'.h x = a.h x
      rw [fh', Function.update_of_ne (by omega)]; exact hh' x hx
    · intro j hj1 hj2
      show q'.h (dst + j) = val j
      rw [fh']
      by_cases h : j = t
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hval j (by omega) hj2
  · rintro q ⟨cq, _, _, hv, hh', hval, hfh, hs, hfs, hj⟩
    exact ⟨cq, hv, hh', fun j hj' => hval j hj' hj', hfh, hs, hfs, hj⟩
  · have : n * (kb + 3) ≤ W * (kb + 3) := Nat.mul_le_mul_right _ hn
    omega

theorem zbLoop_run {HI FHI W : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh} {a : A 𝔼}
    (S : Sz D W) (F : Fx HI FHI D O a) {Z : Finset (Fin D.n)} (TZ : Flags HI 6 a Z) :
    RunA 𝔽 zbLoop a (W * 19 + 3) (fun a' => Cst a' ∧ KtF HI D.n a a' ∧
      ZTab HI a' (Z \ O.bad) ∧
      ∀ x, ¬ (HI + 10 * D.n ≤ x ∧ x < HI + 10 * D.n + D.n) → a'.h x = a.h x) := by
  classical
  unfold zbLoop
  refine (fill_run (𝔽 := 𝔽) (n := D.n) (W := W) (dst := HI + 10 * D.n) (kb := 16)
    (fun j => if h : j < D.n then if (⟨j, h⟩ : Fin D.n) ∈ Z \ O.bad then 1 else 0 else 0)
    S.n F.e.c F.e.g.n ?_).mono (by omega) ?_
  · intro j hj q cq hv hh' hfh h50
    have h129 : q.v 129 = hA (HI + 6 * D.n) := (hv 129 (by omega)).trans F.b.z
    have h123 : q.v 123 = hA (HI + 0 * D.n) := (hv 123 (by omega)).trans F.b.cdf
    refine seqA' (k1 := 4) (k2 := 10)
      (aget55 (𝔽 := 𝔽) (BodyF.rfl' q) cq h129 (by omega) h50) ?_ (by omega)
    rintro q1 ⟨f1, e55, o1⟩
    have e55' : q1.v 55 = a.h (HI + 6 * D.n + j) := by rw [e55, hh' _ (by omega)]
    have z1 : q1.v 0 = 0 := (f1.cst cq).z
    refine seqA' (k1 := 6) (k2 := 4)
      (Q1 := fun q2 => BodyF q q2 ∧
        q2.v 55 = if (⟨j, hj⟩ : Fin D.n) ∈ Z \ O.bad then 1 else 0) ?_ ?_ le_rfl
    · rcases TZ.bit ⟨j, hj⟩ with ⟨hm, h1⟩ | ⟨hm, h0⟩
      swap
      · refine ifA (k := 4) (fun h => ?_) (fun _ => ?_)
        · rw [z1, e55', h0] at h; omega
        refine skipA ⟨f1.cst cq, f1, ?_⟩
        rw [e55', h0, if_neg (fun h => hm (Finset.mem_sdiff.1 h).1)]
      refine ifA (k := 4) (fun _ => ?_) (fun h => ?_)
      swap
      · rw [z1, e55', h1] at h; omega
      refine (aget55 f1 cq h123 (by omega) h50).mono le_rfl ?_
      rintro q2 ⟨f2, g55, _⟩
      refine ⟨f2, ?_⟩
      rw [g55, hh' _ (by omega)]
      rcases F.cd ⟨j, hj⟩ with ⟨e, h0⟩ | ⟨x, y, e, h1c, _⟩
      · rw [h0, if_neg]
        intro h
        exact (Finset.mem_sdiff.1 h).2 ((mem_bad _).2 e)
      · rw [h1c, if_pos]
        refine Finset.mem_sdiff.2 ⟨hm, fun hb => ?_⟩
        rw [mem_bad, e] at hb
        exact absurd hb (by simp)
    rintro q2 ⟨f2, g55⟩
    have h122 : q2.v 122 = hA (HI + 10 * D.n) := by
      rw [f2.v 122 (by omega), hv 122 (by omega)]; exact F.b.zb
    refine (aset_run (f2.cst cq) (base := 122) (j := 50) (src := 55) (k := j) (by omega)
      (by omega) h122 ((f2.v 50 (by omega)).trans h50)).mono le_rfl ?_
    rintro q3 rfl
    have c2 := f2.cst cq
    refine ⟨⟨by simp [Function.update_apply, c2.z], by simp [Function.update_apply, c2.o],
      by simp [Function.update_apply, c2.f]⟩, fun i h => ?_, ?_, f2.fh, f2.s, f2.fs, f2.j⟩
    · show Function.update q2.v 57 _ i = q.v i
      rw [Function.update_of_ne (by omega)]; exact f2.v i (by omega)
    · show Function.update q2.h _ (q2.v 55) = _
      rw [f2.h, g55, dif_pos hj]
  · rintro a' ⟨c', hv, hh', hval, hfh, hs, hfs, hj⟩
    refine ⟨c', ⟨hv, fun x hx => hh' x (by omega), hfh, hs, hfs, hj⟩, ⟨HI + 10 * D.n,
      by omega, (hv 122 (by omega)).trans F.b.zb, fun j => ?_⟩, hh'⟩
    rw [hval j j.isLt, dif_pos j.isLt]

theorem copyU_run {HI FHI W : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh} {a : A 𝔼}
    (S : Sz D W) (F : Fx HI FHI D O a) {U : Finset (Fin D.n)} (TU : Flags HI 5 a U) :
    RunA 𝔽 copyU a (W * 11 + 3) (fun a' => Cst a' ∧
      (∀ i, i < 3 ∨ (31 ≤ i ∧ i < 50) ∨ 60 ≤ i → a'.v i = a.v i) ∧
      (∀ x, ¬ (HI + 6 * D.n ≤ x ∧ x < HI + 6 * D.n + D.n) → a'.h x = a.h x) ∧
      Flags HI 6 a' U ∧ a'.fh = a.fh ∧ a'.s = a.s ∧ a'.fs = a.fs) := by
  unfold copyU
  refine (fill_run (𝔽 := 𝔽) (n := D.n) (W := W) (dst := HI + 6 * D.n) (kb := 8)
    (fun j => if h : j < D.n then if (⟨j, h⟩ : Fin D.n) ∈ U then 1 else 0 else 0)
    S.n F.e.c F.e.g.n ?_).mono (by omega) ?_
  · intro j hj q cq hv hh' hfh h50
    have h128 : q.v 128 = hA (HI + 5 * D.n) := (hv 128 (by omega)).trans F.b.u
    refine seqA' (k1 := 4) (k2 := 4)
      (aget55 (𝔽 := 𝔽) (BodyF.rfl' q) cq h128 (by omega) h50) ?_ le_rfl
    rintro q1 ⟨f1, e55, _⟩
    have e55' : q1.v 55 = if (⟨j, hj⟩ : Fin D.n) ∈ U then 1 else 0 := by
      rw [e55, hh' _ (by omega)]
      exact TU ⟨j, hj⟩
    have h129 : q1.v 129 = hA (HI + 6 * D.n) := by
      rw [f1.v 129 (by omega), hv 129 (by omega)]; exact F.b.z
    refine (aset_run (f1.cst cq) (base := 129) (j := 50) (src := 55) (k := j) (by omega)
      (by omega) h129 ((f1.v 50 (by omega)).trans h50)).mono le_rfl ?_
    rintro q2 rfl
    have c1 := f1.cst cq
    refine ⟨⟨by simp [Function.update_apply, c1.z], by simp [Function.update_apply, c1.o],
      by simp [Function.update_apply, c1.f]⟩, fun i h => ?_, ?_, f1.fh, f1.s, f1.fs, f1.j⟩
    · show Function.update q1.v 57 _ i = q.v i
      rw [Function.update_of_ne (by omega)]; exact f1.v i (by omega)
    · show Function.update q1.h _ (q1.v 55) = _
      rw [f1.h, e55', dif_pos hj]
  · rintro a' ⟨c', hv, hh', hval, hfh, hs, hfs, _⟩
    refine ⟨c', hv, hh', fun j => ?_, hfh, hs, hfs⟩
    rw [hval j j.isLt, dif_pos j.isLt]

end RoundOptVSS.Supplement.DevLC
end

section
/-! Extraction blocks and the subroutine calls of Protocol 9. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## Output layouts -/

theorem layVec_eq {k : ℕ} (x : Fin k → 𝔼) : layVec x = flV (List.ofFn x) := by
  unfold layVec layFin flV
  rw [List.map_ofFn]
  rfl

theorem layOpt_eq {α : Type} (f : α → MVal 𝔼) (o : Option α) : layOpt f o = optV (o.map f) := by
  cases o <;> rfl

theorem layKt_eq (D : Data 𝔼) (kt : KeyT 𝔼 D.n D.ℓ) :
    layFin (layOpt layVec) kt = D.keyV kt := by
  unfold layFin Data.keyV
  congr 1
  refine congrArg List.ofFn (funext fun j => ?_)
  rw [layOpt_eq]
  congr 1
  cases kt j with
  | none => rfl
  | some v => exact congrArg some (layVec_eq v)

/-- The tag of an optional output. -/
def otag {α : Type} (o : Option α) : ℤ := if o.isSome then 3 else 0

theorem outp_tag {a : A 𝔼} {α : Type} {f : α → MVal 𝔼} {o : Option α}
    (h : Outp a (layOpt f o)) : a.s 2 = otag o := by
  have h2 := h.ints
  cases o with
  | none =>
    have := h2 0 (by simp [layOpt, MVal.ints])
    simpa [layOpt, MVal.ints, otag] using this
  | some x =>
    have := h2 0 (by simp [layOpt, MVal.ints])
    simpa [layOpt, MVal.ints, otag] using this

theorem outp_vec {a : A 𝔼} {k : ℕ} {r : Fin k → 𝔼} (h : Outp a (layOpt layVec (some r))) :
    ∀ i : Fin k, a.fs i = r i := by
  intro i
  have e : (layOpt layVec (some r) : MVal 𝔼).flds = List.ofFn r := by
    show ([] : List 𝔼) ++ (layVec r).flds = _
    rw [List.nil_append, layVec_eq, flV_flds]
  have hs : Seg a.fs 0 (List.ofFn r) := e ▸ h.flds
  have := hs i (by simp)
  simpa using this

/-! ## Frames -/

/-- The loop variables and the globals. -/
structure MF (a a' : A 𝔼) : Prop where
  v : ∀ i, i = 40 ∨ i = 42 ∨ i = 43 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 61 ∨ 100 ≤ i →
    a'.v i = a.v i

/-! ## The flag -/

def extFlag : Blk := vconst 6 (sA 2) ;; vload 41 6

theorem extFlag_run {a : A 𝔼} (hc : Cst a) :
    RunA 𝔽 extFlag a 2 (fun a' => a' = (a.setv 6 (sA 2)).setv 41 (a.s 2)) := by
  unfold extFlag
  refine seqA' (k1 := 1) (k2 := 1) (Q1 := fun q => q = a.setv 6 (sA 2))
    (lastA rfl (e_vconst a 6 _) rfl) ?_ le_rfl
  rintro q rfl
  refine lastA (a' := (a.setv 6 (sA 2)).setv 41 (a.s 2)) rfl ?_ rfl
  exact e_sload (a.setv 6 (sA 2)) 41 6 (k := 2) (by simp)

theorem ext_of {a a' : A 𝔼} (s : a'.s = a.s) (fs : a'.fs = a.fs) (j : a'.j = a.j)
    (v : ∀ i, i < 3 ∨ i = 8 ∨ i = 10 ∨ i = 16 ∨ i = 17 ∨ i = 18 → a'.v i = a.v i) : Ext a a' :=
  ⟨s, fs, j, v⟩

/-! ## Updating a row from a decoding result -/

def rowBody : Blk :=
  floadB 1 56 ;; floadB 2 104 ;; floadB 3 63 ;; fmulB 2 2 3 ;; fsubB 1 1 2 ;; fstoreB 60 1 ;;
    vadd 56 56 2 ;; vadd 63 63 2 ;; vadd 60 60 2

def copyRow : Blk :=
  aget 56 124 45 ;; mov 60 61 ;; vadd 62 61 136 ;; vconst 63 (sA 0) ;; Blk.whileLt 60 62 rowBody

def extUpd : Blk :=
  extFlag ;;
    Blk.ifLt 0 41
      (aset 128 45 0 ;; aget 55 123 45 ;; aset 130 45 55 ;; Blk.ifLt 0 55 copyRow Blk.skip)
      Blk.skip

/-- Only the temporaries of the row copy change among the variables; the field heap changes on
`[d, d + m)` only. -/
structure RowF (d m : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i ≠ 56 → i ≠ 60 → i ≠ 63 → a'.v i = a.v i
  h : a'.h = a.h
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j
  fh : ∀ y, ¬ (d ≤ y ∧ y < d + m) → a'.fh y = a.fh y

theorem rowLoop_run (m : ℕ) (ylam : ℕ) (lam : 𝔼) : ∀ (k : ℕ) (a : A 𝔼) (src dst o : ℕ),
    Cst a → a.v 56 = hA src → a.v 60 = hA dst → a.v 62 = hA (dst + k) → a.v 63 = sA o →
    a.v 104 = hA ylam → a.fh ylam = lam →
    (src + k ≤ dst) → (ylam < dst) →
    RunA 𝔽 (Blk.whileLt 60 62 rowBody) a (k * 11 + 2) (fun a' => Cst a' ∧
      RowF dst k a a' ∧ ∀ i < k, a'.fh (dst + i) = a.fh (src + i) - lam * a.fs (o + i)) := by
  intro k
  induction k with
  | zero =>
    intro a src dst o hc _ h60 h62 _ _ _ _ _
    refine whileA_exit ?_ hc ⟨hc, ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
      fun i hi => by omega⟩ (by omega)
    rw [h60, h62]; simp
  | succ k ih =>
    intro a src dst o hc h56 h60 h62 h63 h104 hlam hsd hld
    have hlt : a.v 60 < a.v 62 := by rw [h60, h62, hA_lt]; omega
    set val := a.fh src - lam * a.fs o with hval
    have hstep : RunA 𝔽 rowBody a 9 (fun q => Cst q ∧ q.v 56 = hA (src + 1) ∧
        q.v 60 = hA (dst + 1) ∧ q.v 63 = sA (o + 1) ∧ RowF dst 1 a q ∧ q.fh dst = val) := by
      unfold rowBody
      refine stepA (k := 8) (a' := a.setfv 1 (a.fh src)) rfl (e_fhload a 1 56 h56) ?_
      set a1 := a.setfv 1 (a.fh src) with ha1
      refine stepA (k := 7) (a' := a1.setfv 2 lam) rfl
        (by rw [e_fhload a1 2 104 (k := ylam) h104]; show (a1.setfv 2 (a.fh ylam)).enc = _
            rw [hlam]) ?_
      set a2 := a1.setfv 2 lam with ha2
      refine stepA (k := 6) (a' := a2.setfv 3 (a.fs o)) rfl (e_fsload a2 3 63 h63) ?_
      set a3 := a2.setfv 3 (a.fs o) with ha3
      refine stepA (k := 5) (a' := a3.setfv 2 (lam * a.fs o)) rfl
        (by rw [e_fmul]; simp [ha3, ha2, Function.update_apply]) ?_
      set a4 := a3.setfv 2 (lam * a.fs o) with ha4
      refine stepA (k := 4) (a' := a4.setfv 1 val) rfl
        (by rw [e_fsub]; simp [ha4, ha3, ha2, ha1, Function.update_apply, hval]) ?_
      set a5 := a4.setfv 1 val with ha5
      set a6 : A 𝔼 := { a5 with fh := Function.update a5.fh dst val } with ha6
      refine stepA (k := 3) (a' := a6) rfl
        (by rw [e_fhstore a5 60 1 (k := dst) h60]; simp [ha6, ha5]) ?_
      set a7 := a6.setv 56 (hA (src + 1)) with ha7
      refine stepA (k := 2) (a' := a7) rfl
        (by rw [e_vadd]; simp [ha7, ha6, ha5, ha4, ha3, ha2, ha1, h56, hc.f, hA_succ]) ?_
      set a8 := a7.setv 63 (sA (o + 1)) with ha8
      refine stepA (k := 1) (a' := a8) rfl
        (by rw [e_vadd]
            simp [ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, Function.update_apply, h63, hc.f,
              sA_succ]) ?_
      set a9 := a8.setv 60 (hA (dst + 1)) with ha9
      refine lastA (a' := a9) rfl
        (by rw [e_vadd]
            simp [ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, Function.update_apply, h60, hc.f,
              hA_succ]) ?_
      have hv : ∀ i, i ≠ 56 → i ≠ 60 → i ≠ 63 → a9.v i = a.v i := by
        intro i p q r
        simp [ha9, ha8, ha7, ha6, ha5, ha4, ha3, ha2, ha1, Function.update_apply, p, q, r]
      refine ⟨⟨(hv 0 (by omega) (by omega) (by omega)).trans hc.z,
        (hv 1 (by omega) (by omega) (by omega)).trans hc.o,
        (hv 2 (by omega) (by omega) (by omega)).trans hc.f⟩, ?_, ?_, ?_,
        ⟨hv, rfl, rfl, rfl, rfl, fun y hy => ?_⟩, ?_⟩
      · simp [ha9, ha8, ha7, Function.update_apply]
      · simp [ha9]
      · simp [ha9, ha8, Function.update_apply]
      · show Function.update a.fh dst val y = a.fh y
        rw [Function.update_of_ne (by omega)]
      · show Function.update a.fh dst val dst = val
        rw [Function.update_self]
    refine whileA_step (k1 := 9) (k2 := k * 11 + 2) hlt ?_ (by omega)
    refine hstep.mono le_rfl ?_
    rintro q ⟨cq, q56, q60, q63, qf, qval⟩
    refine ⟨cq, (ih q (src + 1) (dst + 1) (o + 1) cq q56 q60 ?_ q63 ?_ ?_ (by omega)
      (by omega)).mono le_rfl ?_⟩
    · rw [qf.v 62 (by omega) (by omega) (by omega), h62]; congr 1; omega
    · exact (qf.v 104 (by omega) (by omega) (by omega)).trans h104
    · rw [qf.fh ylam (by omega)]; exact hlam
    rintro q' ⟨cq', qf', hvals⟩
    refine ⟨cq', ⟨fun i p r s => (qf'.v i p r s).trans (qf.v i p r s), qf'.h.trans qf.h,
      qf'.s.trans qf.s, qf'.fs.trans qf.fs, qf'.j.trans qf.j, fun y hy => ?_⟩, fun i hi => ?_⟩
    · rw [qf'.fh y (by omega), qf.fh y (by omega)]
    · cases i with
      | zero =>
        rw [Nat.add_zero, qf'.fh dst (by omega), qval]
        rfl
      | succ i =>
        have := hvals i (by omega)
        rw [show dst + (i + 1) = dst + 1 + i by omega, this, qf.fs, qf.fh _ (by omega),
          show src + 1 + i = src + (i + 1) by omega, show o + 1 + i = o + (i + 1) by omega]

section Upd

variable {HI FHI W : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh}

/-- What `extUpd` changes besides the state. -/
structure UpF (HI : ℕ) (n : ℕ) (a a' : A 𝔼) : Prop where
  mf : MF a a'
  z : ∀ x, HI + 6 * n ≤ x → x < HI + 7 * n → a'.h x = a.h x
  low : ∀ x < HI + 5 * n, a'.h x = a.h x

/-- `extUpd` performs `upd`. -/
theorem extUpd_run {a : A 𝔼} (S : Sz D W) (F : Fx HI FHI D O a) {s : Orc.PSt D}
    (T : St HI FHI D a s) (b : Fin D.n) (h45 : a.v 45 = (b : ℕ))
    (h61 : a.v 61 = hA (FHI + b * D.m)) (res : Option (Fin D.m → 𝔼))
    (hs2 : a.s 2 = otag res) (hfs : ∀ r, res = some r → ∀ i : Fin D.m, a.fs i = r i) :
    RunA 𝔽 extUpd a (D.m * 11 + 30) (fun a' => Ext a a' ∧ Cst a' ∧ Fx HI FHI D O a' ∧
      St HI FHI D a' (O.upd s b res) ∧ UpF HI D.n a a') := by
  have hc := F.e.c
  have hb := b.isLt
  unfold extUpd
  refine seqA' (k1 := 2) (k2 := D.m * 11 + 26) (extFlag_run hc) ?_ (by omega)
  rintro a1 rfl
  set a1 := (a.setv 6 (sA 2)).setv 41 (a.s 2) with ha1
  have c1 : Cst a1 := (hc.setv (by omega) _).setv (by omega) _
  have v1 : ∀ i, i ≠ 6 → i ≠ 41 → a1.v i = a.v i := by
    intro i p q; simp [ha1, Function.update_apply, p, q]
  have e41 : a1.v 41 = otag res := by simp [ha1, hs2]
  cases res with
  | none =>
    refine (ifA (k := D.m * 11 + 24) (fun h => ?_) (fun _ => ?_)).mono (by omega) fun _ h => h
    · rw [c1.z, e41] at h; simp [otag] at h
    refine skipA ⟨c1, ext_of rfl rfl rfl (fun i hi => v1 i (by omega) (by omega)), c1, ?_, ?_,
      ⟨⟨fun i hi => v1 i (by omega) (by omega)⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
    · exact F.keep c1 (fun i hi => v1 i (by omega) (by omega)) (fun _ _ => rfl) (fun _ _ => rfl)
    · exact T.keep (fun _ _ => rfl) (fun _ _ _ => rfl)
  | some r =>
    refine (ifA (k := D.m * 11 + 24) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
    swap
    · rw [c1.z, e41] at h; simp [otag] at h
    have h128 : a1.v 128 = hA (HI + 5 * D.n) := (v1 128 (by omega) (by omega)).trans F.b.u
    have h45' : a1.v 45 = (b : ℕ) := (v1 45 (by omega) (by omega)).trans h45
    -- U[b] := 0
    refine seqA' (k1 := 4) (k2 := D.m * 11 + 20)
      (aset_run c1 (base := 128) (j := 45) (src := 0) (k := b) (by omega) (by omega) h128 h45')
      ?_ (by omega)
    rintro a2 rfl
    set a2 : A 𝔼 := { a1.setv 57 (hA (HI + 5 * D.n + b)) with
      h := Function.update a1.h (HI + 5 * D.n + b) (a1.v 0) } with ha2
    have v2 : ∀ i, i ≠ 57 → a2.v i = a1.v i := fun i h => Function.update_of_ne h _ _
    have c2 : Cst a2 := ⟨(v2 0 (by omega)).trans c1.z, (v2 1 (by omega)).trans c1.o,
      (v2 2 (by omega)).trans c1.f⟩
    have a2h : a2.h = Function.update a.h (HI + 5 * D.n + b) 0 := by
      show Function.update a.h _ (a1.v 0) = _
      rw [c1.z]
    have h123 : a2.v 123 = hA (HI + 0 * D.n) := by
      rw [v2 123 (by omega), v1 123 (by omega) (by omega)]; exact F.b.cdf
    -- v55 := CDf[b]
    set fl := a.h (HI + 0 * D.n + b) with hfl
    have efl : a2.h (HI + 0 * D.n + b) = fl := by
      rw [a2h, Function.update_of_ne (by omega)]
    refine seqA' (k1 := 4) (k2 := D.m * 11 + 16)
      (aget_run c2 (d := 55) (base := 123) (j := 45) (k := b) (by omega) (by omega) h123
        ((v2 45 (by omega)).trans h45')) ?_ (by omega)
    rintro a3 rfl
    rw [efl]
    set a3 := (a2.setv 57 (hA (HI + 0 * D.n + b))).setv 55 fl with ha3
    have v3 : ∀ i, i ≠ 55 → i ≠ 57 → a3.v i = a2.v i := by
      intro i p q; simp [ha3, Function.update_apply, p, q]
    have c3 : Cst a3 := (c2.setv (by omega) _).setv (by omega) _
    have e55 : a3.v 55 = fl := by simp [ha3]
    have h130 : a3.v 130 = hA (HI + 7 * D.n) := by
      rw [v3 130 (by omega) (by omega), v2 130 (by omega), v1 130 (by omega) (by omega)]
      exact F.b.cf
    -- Cf[b] := v55
    refine seqA' (k1 := 4) (k2 := D.m * 11 + 12)
      (aset_run c3 (base := 130) (j := 45) (src := 55) (k := b) (by omega) (by omega) h130
        (by rw [v3 45 (by omega) (by omega), v2 45 (by omega)]; exact h45')) ?_ (by omega)
    rintro a4 rfl
    set a4 : A 𝔼 := { a3.setv 57 (hA (HI + 7 * D.n + b)) with
      h := Function.update a3.h (HI + 7 * D.n + b) (a3.v 55) } with ha4
    have v4 : ∀ i, i ≠ 57 → a4.v i = a3.v i := fun i h => Function.update_of_ne h _ _
    have c4 : Cst a4 := ⟨(v4 0 (by omega)).trans c3.z, (v4 1 (by omega)).trans c3.o,
      (v4 2 (by omega)).trans c3.f⟩
    have a4h : a4.h = Function.update (Function.update a.h (HI + 5 * D.n + b) 0)
        (HI + 7 * D.n + b) fl := by
      show Function.update a2.h _ (a3.v 55) = _
      rw [e55, a2h]
    have v04 : ∀ i, i ≠ 6 → i ≠ 41 → i ≠ 55 → i ≠ 57 → a4.v i = a.v i := by
      intro i p q r t
      rw [v4 i t, v3 i r t, v2 i t, v1 i p q]
    have z4 : a4.v 0 = 0 := c4.z
    have e55' : a4.v 55 = fl := (v4 55 (by omega)).trans e55
    -- the facts about the heap after the two flag writes
    have lowh : ∀ x, x ≠ HI + 5 * D.n + b → x ≠ HI + 7 * D.n + b → a4.h x = a.h x := by
      intro x p q
      rw [a4h, Function.update_of_ne q, Function.update_of_ne p]
    have hU : ∀ j : Fin D.n, a4.h (HI + 5 * D.n + j) = if j ∈ s.1.erase b then 1 else 0 := by
      intro j
      have hj := j.isLt
      rw [a4h, Function.update_of_ne (by omega)]
      by_cases hjb : j = b
      · subst hjb
        rw [Function.update_self, if_neg (Finset.notMem_erase _ _)]
      · have : (j : ℕ) ≠ b := fun h => hjb (Fin.ext h)
        rw [Function.update_of_ne (by omega), T.u j]
        simp [Finset.mem_erase, hjb]
    have hCf : a4.h (HI + 7 * D.n + b) = fl := by rw [a4h, Function.update_self]
    -- the final state from a memory in which row `b` is right
    have finish : ∀ q : A 𝔼, Cst q → (∀ i, i ≠ 6 → i ≠ 41 → i ≠ 55 → i ≠ 56 → i ≠ 57 → i ≠ 60 →
        i ≠ 62 → i ≠ 63 → q.v i = a.v i) → q.h = a4.h → q.s = a.s → q.fs = a.fs → q.j = a.j →
        (∀ y, ¬ (FHI + b * D.m ≤ y ∧ y < FHI + b * D.m + D.m) → q.fh y = a.fh y) →
        OVec q (HI + 7 * D.n + b) (FHI + b * D.m) (keyOf D.lam (O.Cdep b) (some r)) →
        Ext a q ∧ Cst q ∧ Fx HI FHI D O q ∧ St HI FHI D q (O.upd s b (some r)) ∧
          UpF HI D.n a q := by
      intro q cq qv qh qs qfs qj qfh qrow
      have rowlt : ∀ y, y < FHI ∨ FHI + D.n * D.m ≤ y →
          ¬ (FHI + b * D.m ≤ y ∧ y < FHI + b * D.m + D.m) := by
        intro y hy h
        have h2 : b * D.m + D.m ≤ D.n * D.m := by
          have := Nat.mul_le_mul_right D.m (show (b : ℕ) + 1 ≤ D.n by omega)
          rw [Nat.succ_mul] at this; exact this
        omega
      refine ⟨ext_of qs qfs qj (fun i hi => qv i (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)), cq, ?_, ?_, ?_⟩
      · refine F.keep cq (fun i hi => qv i (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)) (fun x hx => ?_) (fun y hy => ?_)
        · rw [qh]; exact lowh x (by omega) (by omega)
        · refine qfh y (rowlt y ?_)
          omega
      · refine ⟨fun j => ?_, fun j => ?_⟩
        · rw [qh]; exact hU j
        · have hj := j.isLt
          show OVec q _ _ (Function.update s.2 b (keyOf D.lam (O.Cdep b) (some r)) j)
          by_cases hjb : j = b
          · subst hjb
            rw [Function.update_self]
            exact qrow
          rw [Function.update_of_ne hjb]
          have hne : (j : ℕ) ≠ b := fun h => hjb (Fin.ext h)
          have eh : q.h (HI + 7 * D.n + j) = a.h (HI + 7 * D.n + j) := by
            rw [qh]; exact lowh _ (by omega) (by omega)
          rcases T.c j with ⟨e, h0⟩ | ⟨x, e, h1, hv⟩
          · exact Or.inl ⟨e, eh.trans h0⟩
          · refine Or.inr ⟨x, e, eh.trans h1, fun i => ?_⟩
            rw [qfh _ ?_]
            · exact hv i
            intro h
            have := row_inj (m := D.m) (j := j) (j' := b) (r := i)
              (r' := FHI + j * D.m + i - (FHI + b * D.m)) i.isLt (by omega) (by omega)
            exact hne this.1
      · refine ⟨⟨fun i hi => qv i (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)⟩, fun x h1 h2 => ?_, fun x hx => ?_⟩
        · rw [qh]; exact lowh x (by omega) (by omega)
        · rw [qh]; exact lowh x (by omega) (by omega)
    rcases F.cd b with ⟨e, h0⟩ | ⟨x, y, e, h1c, hp, hyF, hvals⟩
    · have efl0 : fl = 0 := h0
      refine (ifA (k := D.m * 11 + 10) (fun h => ?_) (fun _ => ?_)).mono (by omega)
        fun _ h => h
      · rw [z4, e55', efl0] at h; omega
      refine skipA ⟨c4, finish a4 c4 (fun i p q r _ t _ _ _ => v04 i p q r t) rfl rfl rfl rfl
        (fun _ _ => rfl) (Or.inl ⟨by rw [e]; rfl, hCf.trans efl0⟩)⟩
    have efl1 : fl = 1 := h1c
    refine (ifA (k := D.m * 11 + 10) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
    swap
    · rw [z4, e55', efl1] at h; omega
    unfold copyRow
    have h124 : a4.v 124 = hA (HI + 1 * D.n) := by
      rw [v04 124 (by omega) (by omega) (by omega) (by omega)]; exact F.b.cdp
    have h45'' : a4.v 45 = (b : ℕ) := by
      rw [v04 45 (by omega) (by omega) (by omega) (by omega)]; exact h45
    have ep : a4.h (HI + 1 * D.n + b) = hA y := by
      rw [lowh _ (by omega) (by omega)]; exact hp
    refine seqA' (k1 := 4) (k2 := D.m * 11 + 5)
      (aget_run c4 (d := 56) (base := 124) (j := 45) (k := b) (by omega) (by omega) h124 h45'')
      ?_ (by omega)
    rintro a5 rfl
    rw [ep]
    set a5 := (a4.setv 57 (hA (HI + 1 * D.n + b))).setv 56 (hA y) with ha5
    have c5 : Cst a5 := (c4.setv (by omega) _).setv (by omega) _
    have h61' : a5.v 61 = hA (FHI + b * D.m) := by
      have : a5.v 61 = a4.v 61 := by simp [ha5, Function.update_apply]
      rw [this, v04 61 (by omega) (by omega) (by omega) (by omega)]; exact h61
    refine seqA' (k1 := 1) (k2 := D.m * 11 + 4) (mov_run c5 60 61) ?_ (by omega)
    rintro a6 rfl
    set a6 := a5.setv 60 (a5.v 61) with ha6
    have c6 : Cst a6 := c5.setv (by omega) _
    have h136 : a6.v 136 = 4 * (D.m : ℤ) := by
      have : a6.v 136 = a4.v 136 := by simp [ha6, ha5, Function.update_apply]
      rw [this, v04 136 (by omega) (by omega) (by omega) (by omega)]; exact F.b.m4
    refine stepA (k := D.m * 11 + 3) (a' := a6.setv 62 (hA (FHI + b * D.m + D.m))) rfl
      (by rw [e_vadd, h136, show a6.v 61 = hA (FHI + b * D.m) by
            simp [ha6, Function.update_apply, h61'], ← hA_add]) ?_ |>.mono (by omega)
        fun _ h => h
    set a7 := a6.setv 62 (hA (FHI + b * D.m + D.m)) with ha7
    refine stepA (k := D.m * 11 + 2) (a' := a7.setv 63 (sA 0)) rfl (e_vconst a7 63 _) ?_
    set a8 := a7.setv 63 (sA 0) with ha8
    have c8 : Cst a8 := (c6.setv (by omega) _).setv (by omega) _
    have v8 : ∀ i, i ≠ 56 → i ≠ 57 → i ≠ 60 → i ≠ 62 → i ≠ 63 → a8.v i = a4.v i := by
      intro i p q r t u
      simp [ha8, ha7, ha6, ha5, Function.update_apply, p, q, r, t, u]
    obtain ⟨ylam, hylam, p104, elam⟩ := F.e.g.lam
    have rowle : y + D.m ≤ FHI + b * D.m := by omega
    refine (rowLoop_run (𝔽 := 𝔽) D.m ylam D.lam D.m a8 y (FHI + b * D.m) 0 c8 ?_ ?_ ?_ ?_ ?_
      ?_ rowle (by omega)).mono le_rfl ?_
    · simp [ha8, ha7, ha6, ha5, Function.update_apply]
    · simp [ha8, ha7, ha6, Function.update_apply, h61']
    · simp [ha8, ha7, Function.update_apply]
    · simp [ha8]
    · rw [v8 104 (by omega) (by omega) (by omega) (by omega) (by omega),
        v04 104 (by omega) (by omega) (by omega) (by omega)]
      exact p104
    · exact elam
    rintro a9 ⟨c9, rf, hrow⟩
    refine finish a9 c9 (fun i p q r s t u w z => ?_) (rf.h.trans rfl)
      (rf.s.trans rfl) (rf.fs.trans rfl) (rf.j.trans rfl) (fun q hq => rf.fh q hq) ?_
    · rw [rf.v i s u z, v8 i s t u w z, v04 i p q r t]
    refine Or.inr ⟨x - D.lam • r, by rw [e]; rfl, ?_, fun i => ?_⟩
    · rw [rf.h]
      exact hCf.trans efl1
    · rw [hrow i i.isLt]
      have e1 : a8.fh (y + i) = x i := hvals i
      have e2 : a8.fs (0 + i) = r i := by
        rw [Nat.zero_add]
        exact hfs r rfl i
      rw [e1, e2]
      rfl

end Upd

end RoundOptVSS.Supplement.DevLC
end

section
/-! Extraction of the results of `Search` and of the final output. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## Copying field elements from the simulated machine -/

def copyS : Blk :=
  Blk.whileLt 60 55 (floadB 1 63 ;; fstoreB 60 1 ;; vadd 63 63 2 ;; vadd 60 60 2)

structure CpF (d k : ℕ) (a a' : A 𝔼) : Prop where
  v : ∀ i, i ≠ 60 → i ≠ 63 → a'.v i = a.v i
  h : a'.h = a.h
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j
  fh : ∀ y, ¬ (d ≤ y ∧ y < d + k) → a'.fh y = a.fh y

theorem copyS_run : ∀ (k : ℕ) (a : A 𝔼) (dst o : ℕ), Cst a → a.v 60 = hA dst →
    a.v 55 = hA (dst + k) → a.v 63 = sA o →
    RunA 𝔽 copyS a (k * 6 + 2) (fun a' => Cst a' ∧ a'.v 63 = sA (o + k) ∧ CpF dst k a a' ∧
      ∀ i < k, a'.fh (dst + i) = a.fs (o + i)) := by
  intro k
  induction k with
  | zero =>
    intro a dst o hc h60 h55 h63
    refine whileA_exit ?_ hc ⟨hc, h63, ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩,
      fun i hi => by omega⟩ (by omega)
    rw [h60, h55]; simp
  | succ k ih =>
    intro a dst o hc h60 h55 h63
    have hlt : a.v 60 < a.v 55 := by rw [h60, h55, hA_lt]; omega
    have hstep : RunA 𝔽 (floadB 1 63 ;; fstoreB 60 1 ;; vadd 63 63 2 ;; vadd 60 60 2) a 4
        (fun q => Cst q ∧ q.v 60 = hA (dst + 1) ∧ q.v 63 = sA (o + 1) ∧ CpF dst 1 a q ∧
          q.fh dst = a.fs o) := by
      refine stepA (k := 3) (a' := a.setfv 1 (a.fs o)) rfl (e_fsload a 1 63 h63) ?_
      set a1 := a.setfv 1 (a.fs o) with ha1
      set a2 : A 𝔼 := { a1 with fh := Function.update a1.fh dst (a.fs o) } with ha2
      refine stepA (k := 2) (a' := a2) rfl
        ((e_fhstore a1 60 1 (k := dst) h60).trans (by simp [ha2, ha1])) ?_
      set a3 := a2.setv 63 (sA (o + 1)) with ha3
      refine stepA (k := 1) (a' := a3) rfl
        (by rw [e_vadd]; simp [ha3, ha2, ha1, h63, hc.f, sA_succ]) ?_
      set a4 := a3.setv 60 (hA (dst + 1)) with ha4
      refine lastA (a' := a4) rfl
        (by rw [e_vadd]
            simp [ha4, ha3, ha2, ha1, Function.update_apply, h60, hc.f, hA_succ]) ?_
      have hv : ∀ i, i ≠ 60 → i ≠ 63 → a4.v i = a.v i := by
        intro i p q
        simp [ha4, ha3, ha2, ha1, Function.update_apply, p, q]
      refine ⟨⟨(hv 0 (by omega) (by omega)).trans hc.z, (hv 1 (by omega) (by omega)).trans hc.o,
        (hv 2 (by omega) (by omega)).trans hc.f⟩, by simp [ha4],
        by simp [ha4, ha3, Function.update_apply],
        ⟨hv, rfl, rfl, rfl, rfl, fun y hy => ?_⟩, ?_⟩
      · show Function.update a.fh dst (a.fs o) y = a.fh y
        rw [Function.update_of_ne (by omega)]
      · show Function.update a.fh dst (a.fs o) dst = a.fs o
        rw [Function.update_self]
    refine whileA_step (k1 := 4) (k2 := k * 6 + 2) hlt ?_ (by omega)
    refine hstep.mono le_rfl ?_
    rintro q ⟨cq, q60, q63, qf, qval⟩
    refine ⟨cq, (ih q (dst + 1) (o + 1) cq q60 ?_ q63).mono le_rfl ?_⟩
    · rw [qf.v 55 (by omega) (by omega), h55]; congr 1; omega
    rintro q' ⟨cq', q63', qf', hvals⟩
    refine ⟨cq', by rw [q63']; congr 1; omega,
      ⟨fun i p r => (qf'.v i p r).trans (qf.v i p r), qf'.h.trans qf.h, qf'.s.trans qf.s,
        qf'.fs.trans qf.fs, qf'.j.trans qf.j, fun y hy => ?_⟩, fun i hi => ?_⟩
    · rw [qf'.fh y (by omega), qf.fh y (by omega)]
    · cases i with
      | zero =>
        rw [Nat.add_zero, qf'.fh dst (by omega), qval, Nat.add_zero]
      | succ i =>
        rw [show dst + (i + 1) = dst + 1 + i by omega, hvals i (by omega), qf.fs,
          show o + 1 + i = o + (i + 1) by omega]

/-! ## Segments of concatenations -/

theorem seg_flatMap {α β : Type} {g : ℕ → β} {x : ℕ} {L : List α} {f : α → List β}
    (h : Seg g x (L.flatMap f)) (t : ℕ) (ht : t < L.length) :
    Seg g (x + ((L.take t).flatMap f).length) (f L[t]) := by
  have e : L.flatMap f = (L.take t).flatMap f ++ (f L[t] ++ (L.drop (t + 1)).flatMap f) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons ht, ← List.flatMap_append,
      List.take_append_drop]
  rw [e, seg_append, seg_append] at h
  exact h.2.1

theorem flatMap_take_succ {α β : Type} (L : List α) (f : α → List β) (t : ℕ) (ht : t < L.length) :
    ((L.take (t + 1)).flatMap f).length = ((L.take t).flatMap f).length + (f L[t]).length := by
  rw [List.take_succ_eq_append_getElem ht, List.flatMap_append, List.length_append]
  simp

/-! ## The layout of a key table -/

/-- The value of one entry. -/
def entV {ℓ : ℕ} (o : Option (Fin ℓ → 𝔼)) : MVal 𝔼 := optV (o.map fun v => flV (List.ofFn v))

def entL {ℓ : ℕ} (o : Option (Fin ℓ → 𝔼)) : List ℤ := 3 :: (entV o).ints

theorem consInts_fld (l : List 𝔼) : (consInts (l.map MVal.fld)).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have : consInts (𝔼 := 𝔼) ((x :: l).map MVal.fld) = 3 :: 1 :: consInts (l.map MVal.fld) := rfl
    rw [this]; simp [ih]; ring

theorem entL_length {ℓ : ℕ} (o : Option (Fin ℓ → 𝔼)) :
    (entL o).length = if o.isSome then 2 * ℓ + 5 else 3 := by
  cases o with
  | none => rfl
  | some v =>
    show (3 :: (3 :: ([0, 1] ++ (flV (List.ofFn v)).ints))).length = _
    rw [flV_ints, List.length_cons, List.length_cons, List.length_append, List.length_append,
      consInts_fld, List.length_ofFn]
    simp only [List.length_cons, List.length_nil, Option.isSome_some, if_true]
    omega

theorem entL_tag {ℓ : ℕ} {g : ℕ → ℤ} {x : ℕ} {o : Option (Fin ℓ → 𝔼)} (h : Seg g x (entL o)) :
    g (x + 1) = otag o := by
  cases o with
  | none =>
    have := h 1 (by simp [entL, entV, optV, MVal.ints])
    simpa [entL, entV, optV, MVal.ints, otag] using this
  | some v =>
    have := h 1 (by simp [entL, entV, optV, MVal.ints])
    simpa [entL, entV, optV, MVal.ints, otag] using this

def entF {ℓ : ℕ} (o : Option (Fin ℓ → 𝔼)) : List 𝔼 := (entV o).flds

theorem entF_eq {ℓ : ℕ} (o : Option (Fin ℓ → 𝔼)) :
    entF o = match o with
      | none => []
      | some v => List.ofFn v := by
  cases o with
  | none => rfl
  | some v =>
    show ([] : List 𝔼) ++ (flV (List.ofFn v)).flds = _
    rw [flV_flds, List.nil_append]

theorem entF_length {ℓ : ℕ} (o : Option (Fin ℓ → 𝔼)) :
    (entF o).length = if o.isSome then ℓ else 0 := by
  rw [entF_eq]
  cases o <;> simp

/-- Offsets of entry `t` among the integers and among the field elements. -/
def ioff {n ℓ : ℕ} (kt : KeyT 𝔼 n ℓ) (t : ℕ) : ℕ := (((List.ofFn kt).take t).flatMap entL).length
def foff {n ℓ : ℕ} (kt : KeyT 𝔼 n ℓ) (t : ℕ) : ℕ := (((List.ofFn kt).take t).flatMap entF).length

theorem ioff_succ {n ℓ : ℕ} (kt : KeyT 𝔼 n ℓ) (j : Fin n) :
    ioff kt (j + 1) = ioff kt j + if (kt j).isSome then 2 * ℓ + 5 else 3 := by
  unfold ioff
  rw [flatMap_take_succ _ _ _ (by simp)]
  simp [entL_length]

theorem foff_succ {n ℓ : ℕ} (kt : KeyT 𝔼 n ℓ) (j : Fin n) :
    foff kt (j + 1) = foff kt j + if (kt j).isSome then ℓ else 0 := by
  unfold foff
  rw [flatMap_take_succ _ _ _ (by simp)]
  simp [entF_length]

/-- What the parser needs to know about the output of `Search`. -/
theorem outp_kt (D : Data 𝔼) {a : A 𝔼} {kt : KeyT 𝔼 D.n D.ℓ}
    (h : Outp a (layOpt (layFin (layOpt layVec)) (some kt))) (j : Fin D.n) :
    a.s (6 + ioff kt j) = otag (kt j) ∧
      ∀ v, kt j = some v → ∀ r : Fin D.ℓ, a.fs (foff kt j + r) = v r := by
  have e : (layOpt (layFin (layOpt layVec)) (some kt) : MVal 𝔼)
      = .cons (.int 1) (D.keyV kt) := by
    show MVal.cons (.int 1) (layFin (layOpt layVec) kt) = _
    rw [layKt_eq]
  have ek : D.keyV kt = MVal.ofList ((List.ofFn kt).map entV) := by
    unfold Data.keyV
    rw [List.map_ofFn]
    rfl
  have ei : (layOpt (layFin (layOpt layVec)) (some kt) : MVal 𝔼).ints
      = [3, 0, 1] ++ ((List.ofFn kt).flatMap entL ++ [2]) := by
    rw [e, ek]
    show 3 :: ([0, 1] ++ (MVal.ofList ((List.ofFn kt).map entV)).ints) = _
    rw [ofList_ints]
    unfold consInts
    rw [List.flatMap_map]
    rfl
  have ef : (layOpt (layFin (layOpt layVec)) (some kt) : MVal 𝔼).flds
      = (List.ofFn kt).flatMap entF := by
    rw [e, ek]
    show ([] : List 𝔼) ++ (MVal.ofList ((List.ofFn kt).map entV)).flds = _
    rw [ofList_flds, List.nil_append]
    unfold fldsL
    rw [List.flatMap_map]
    rfl
  have hj : (j : ℕ) < (List.ofFn kt).length := by simp
  have hget : (List.ofFn kt)[(j : ℕ)] = kt j := by simp
  have hi := h.ints
  rw [ei, seg_append, seg_append] at hi
  have h1 := seg_flatMap hi.2.1 j hj
  rw [hget] at h1
  have hf := h.flds
  rw [ef] at hf
  have h2 := seg_flatMap hf j hj
  rw [hget] at h2
  refine ⟨?_, fun v hv r => ?_⟩
  · have := entL_tag h1
    rw [← this]
    congr 1
    simp only [ioff, List.length_cons, List.length_nil]
    omega
  · rw [entF_eq, hv] at h2
    have := h2 r (by simp)
    simp only [List.getElem_ofFn, Fin.eta, Nat.zero_add] at this
    exact this

/-! ## Parsing the result of `Search` -/

def parseRow : Blk :=
  vadd 62 62 2 ;; vload 59 62 ;;
    Blk.ifLt 0 59
      (aset 131 50 1 ;; mov 60 56 ;; vadd 55 56 137 ;; copyS ;; vadd 62 62 137 ;; vadd 62 62 137 ;;
        vadd 62 62 2 ;; vadd 62 62 2 ;; vadd 62 62 2 ;; vadd 62 62 2)
      (aset 131 50 0 ;; vadd 62 62 2 ;; vadd 62 62 2) ;;
    vadd 56 56 137

def extParse : Blk :=
  extFlag ;; Blk.ifLt 0 41 (vconst 62 (sA 5) ;; vconst 63 (sA 0) ;; mov 56 134 ;;
    forUp 50 107 parseRow) Blk.skip

section Parse

variable {HI FHI W : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh}

/-- What the parser changes. -/
structure PaF (HI FHI : ℕ) (D : Data 𝔼) (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ (8 ≤ i ∧ i < 41) ∨ (42 ≤ i ∧ i < 50) ∨ i = 61 ∨ 64 ≤ i → a'.v i = a.v i
  h : ∀ x, ¬ (HI + 11 * D.n ≤ x ∧ x < HI + 11 * D.n + D.n) → a'.h x = a.h x
  fh : ∀ y, ¬ (FHI + 2 * (D.n * D.m) ≤ y ∧ y < FHI + 2 * (D.n * D.m) + D.n * D.ℓ) →
    a'.fh y = a.fh y
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j

theorem ell_le_m (D : Data 𝔼) : D.ℓ ≤ D.m := by
  unfold Data.m
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

structure PInv (HI FHI : ℕ) (D : Data 𝔼) (kt : KeyT 𝔼 D.n D.ℓ) (a : A 𝔼) (t : ℕ) (q : A 𝔼) :
    Prop where
  c : Cst q
  c50 : q.v 50 = (t : ℤ)
  p62 : q.v 62 = sA (5 + ioff kt t)
  p63 : q.v 63 = sA (foff kt t)
  p56 : q.v 56 = hA (FHI + 2 * (D.n * D.m) + t * D.ℓ)
  p41 : q.v 41 = a.v 41
  f : PaF HI FHI D a q
  rows : ∀ j : Fin D.n, (j : ℕ) < t →
    OVec q (HI + 11 * D.n + j) (FHI + 2 * (D.n * D.m) + j * D.ℓ) (kt j)

theorem parseRow_run (S : Sz D W) {a : A 𝔼} (b : Bs HI FHI D a) {kt : KeyT 𝔼 D.n D.ℓ}
    (hout : ∀ j : Fin D.n, a.s (6 + ioff kt j) = otag (kt j) ∧
      ∀ v, kt j = some v → ∀ r : Fin D.ℓ, a.fs (foff kt j + r) = v r)
    (j : Fin D.n) {q : A 𝔼} (I : PInv HI FHI D kt a j q) :
    RunA 𝔽 parseRow q (W * 6 + 30) (fun q' => Cst q' ∧ q'.v 50 = (j : ℕ) ∧
      PInv HI FHI D kt a (j + 1) (q'.setv 50 (((j : ℕ) : ℤ) + 1))) := by
  have hj := j.isLt
  have hc := I.c
  have hlW : D.ℓ ≤ W := S.ell
  have hlm := ell_le_m D
  have rowle : (j : ℕ) * D.ℓ + D.ℓ ≤ D.n * D.ℓ := by
    have h2 := Nat.mul_le_mul_right D.ℓ (show (j : ℕ) + 1 ≤ D.n by omega)
    rw [Nat.succ_mul] at h2; exact h2
  have e131 : q.v 131 = hA (HI + 11 * D.n) := (I.f.v 131 (by omega)).trans b.ktf
  have e137 : q.v 137 = 4 * (D.ℓ : ℤ) := (I.f.v 137 (by omega)).trans b.l4
  unfold parseRow
  set a1 := q.setv 62 (sA (6 + ioff kt j)) with ha1
  refine stepA (k := W * 6 + 29) (a' := a1) rfl
    (by rw [e_vadd, I.p62, hc.f, sA_succ]; congr 2; congr 1; omega) ?_ |>.mono (by omega)
      fun _ h => h
  set a2 := a1.setv 59 (otag (kt j)) with ha2
  refine stepA (k := W * 6 + 28) (a' := a2) rfl ?_ ?_ |>.mono (by omega) fun _ h => h
  · refine (e_sload a1 59 62 (k := 6 + ioff kt j) (by simp [ha1])).trans ?_
    have : a1.s (6 + ioff kt j) = otag (kt j) := by
      show q.s _ = _
      rw [I.f.s]; exact (hout j).1
    rw [this]
  have c2 : Cst a2 := (hc.setv (by omega) _).setv (by omega) _
  have v2 : ∀ i, i ≠ 59 → i ≠ 62 → a2.v i = q.v i := by
    intro i p r; simp [ha2, ha1, Function.update_apply, p, r]
  have e59 : a2.v 59 = otag (kt j) := by simp [ha2]
  have e62 : a2.v 62 = sA (6 + ioff kt j) := by simp [ha2, ha1, Function.update_apply]
  -- after the branch
  refine seqA' (k1 := W * 6 + 24) (k2 := 1)
    (Q1 := fun r => Cst r ∧ r.v 50 = (j : ℕ) ∧ r.v 62 = sA (5 + ioff kt (j + 1)) ∧
      r.v 63 = sA (foff kt (j + 1)) ∧ r.v 56 = q.v 56 ∧ r.v 41 = q.v 41 ∧ PaF HI FHI D a r ∧
      ∀ i : Fin D.n, (i : ℕ) < j + 1 →
        OVec r (HI + 11 * D.n + i) (FHI + 2 * (D.n * D.m) + i * D.ℓ) (kt i)) ?_ ?_ (by omega)
  swap
  · rintro r ⟨cr, r50, r62, r63, r56, r41, rf, rrows⟩
    have r137 : r.v 137 = 4 * (D.ℓ : ℤ) := (rf.v 137 (by omega)).trans b.l4
    refine lastA (a' := r.setv 56 (hA (FHI + 2 * (D.n * D.m) + (j + 1) * D.ℓ))) rfl ?_ ?_
    · rw [e_vadd, r56, I.p56, r137, ← hA_add]
      rw [show FHI + 2 * (D.n * D.m) + (j : ℕ) * D.ℓ + D.ℓ
        = FHI + 2 * (D.n * D.m) + ((j : ℕ) + 1) * D.ℓ by ring]
    set r' := r.setv 56 (hA (FHI + 2 * (D.n * D.m) + (j + 1) * D.ℓ)) with hr'
    have cr' : Cst r' := cr.setv (by omega) _
    refine ⟨cr', by simp [hr', Function.update_apply, r50],
      ⟨cr'.setv (by omega) _, by simp, ?_, ?_, ?_, ?_,
        ⟨fun i hi => ?_, rf.h, rf.fh, rf.s, rf.fs, rf.j⟩, rrows⟩⟩
    · simp [hr', Function.update_apply, r62]
    · simp [hr', Function.update_apply, r63]
    · simp [hr', Function.update_apply]
    · simp [hr', Function.update_apply, r41, I.p41]
    · have p : i ≠ 50 := by omega
      have r2 : i ≠ 56 := by omega
      simp only [hr', A.setv, Function.update_apply, if_neg p, if_neg r2]
      exact rf.v i hi
  have z2 : a2.v 0 = 0 := c2.z
  have h50 : a2.v 50 = (j : ℕ) := (v2 50 (by omega) (by omega)).trans I.c50
  have h131 : a2.v 131 = hA (HI + 11 * D.n) := (v2 131 (by omega) (by omega)).trans e131
  -- rows before `j` survive
  have keep : ∀ r : A 𝔼, r.h = Function.update q.h (HI + 11 * D.n + j) (r.h (HI + 11 * D.n + j)) →
      (∀ y, y < FHI + 2 * (D.n * D.m) + j * D.ℓ → r.fh y = q.fh y) →
      ∀ i : Fin D.n, (i : ℕ) < j →
        OVec r (HI + 11 * D.n + i) (FHI + 2 * (D.n * D.m) + i * D.ℓ) (kt i) := by
    intro r rh rfh i hi
    have eh : r.h (HI + 11 * D.n + i) = q.h (HI + 11 * D.n + i) := by
      rw [rh, Function.update_of_ne (by omega)]
    rcases I.rows i hi with ⟨e, h0⟩ | ⟨x, e, h1, hv⟩
    · exact Or.inl ⟨e, eh.trans h0⟩
    · refine Or.inr ⟨x, e, eh.trans h1, fun s => ?_⟩
      have h2 := Nat.mul_le_mul_right D.ℓ (show (i : ℕ) + 1 ≤ j by omega)
      rw [Nat.succ_mul] at h2
      have := s.isLt
      rw [rfh _ (by omega)]; exact hv s
  have base : ∀ r : A 𝔼, (∀ i, i ≠ 55 → i ≠ 57 → i ≠ 59 → i ≠ 60 → i ≠ 62 → i ≠ 63 →
      r.v i = q.v i) → r.h = Function.update q.h (HI + 11 * D.n + j) (r.h (HI + 11 * D.n + j)) →
      (∀ y, ¬ (FHI + 2 * (D.n * D.m) + j * D.ℓ ≤ y ∧
        y < FHI + 2 * (D.n * D.m) + j * D.ℓ + D.ℓ) → r.fh y = q.fh y) →
      r.s = q.s → r.fs = q.fs → r.j = q.j → PaF HI FHI D a r := by
    intro r rv rh rfh rs rfs rj
    refine ⟨fun i hi => ?_, fun x hx => ?_, fun y hy => ?_, rs.trans I.f.s, rfs.trans I.f.fs,
      rj.trans I.f.j⟩
    · rw [rv i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact I.f.v i hi
    · rw [rh, Function.update_of_ne (by omega)]; exact I.f.h x hx
    · rw [rfh y (by omega)]; exact I.f.fh y hy
  rcases hk : kt j with _ | v
  · refine (ifA (k := W * 6 + 22) (fun h => ?_) (fun _ => ?_)).mono (by omega) fun _ h => h
    · rw [z2, e59, hk] at h; simp [otag] at h
    refine seqA' (k1 := 4) (k2 := 2) (aset_run c2 (base := 131) (j := 50) (src := 0) (k := j)
      (by omega) (by omega) h131 h50) ?_ (by omega)
    rintro a3 rfl
    set a3 : A 𝔼 := { a2.setv 57 (hA (HI + 11 * D.n + j)) with
      h := Function.update a2.h (HI + 11 * D.n + j) (a2.v 0) } with ha3
    have v3 : ∀ i, i ≠ 57 → a3.v i = a2.v i := fun i h => Function.update_of_ne h _ _
    have c3 : Cst a3 := ⟨(v3 0 (by omega)).trans c2.z, (v3 1 (by omega)).trans c2.o,
      (v3 2 (by omega)).trans c2.f⟩
    set a4 := a3.setv 62 (sA (7 + ioff kt j)) with ha4
    refine stepA (k := 1) (a' := a4) rfl
      (by rw [e_vadd, v3 62 (by omega), e62, c3.f, sA_succ]; congr 2; congr 1; omega) ?_
    refine lastA (a' := a4.setv 62 (sA (8 + ioff kt j))) rfl ?_ ?_
    · have : a4.v 62 = sA (7 + ioff kt j) := by simp [ha4]
      have f4 : a4.v 2 = 4 := by simp [ha4, Function.update_apply, c3.f]
      rw [e_vadd, this, f4, sA_succ]
      congr 2; congr 1; omega
    set a5 := a4.setv 62 (sA (8 + ioff kt j)) with ha5
    have c5 : Cst a5 := (c3.setv (by omega) _).setv (by omega) _
    have v5 : ∀ i, i ≠ 55 → i ≠ 57 → i ≠ 59 → i ≠ 60 → i ≠ 62 → i ≠ 63 → a5.v i = q.v i := by
      intro i _ p r _ s _
      have : a5.v i = a3.v i := by simp [ha5, ha4, Function.update_apply, s]
      rw [this, v3 i p, v2 i r s]
    have h5 : a5.h = Function.update q.h (HI + 11 * D.n + j) 0 := by
      show Function.update q.h _ (a2.v 0) = _
      rw [z2]
    have h5' : a5.h = Function.update q.h (HI + 11 * D.n + j) (a5.h (HI + 11 * D.n + j)) := by
      rw [h5, Function.update_self]
    have h62' : a5.v 62 = sA (5 + ioff kt (j + 1)) := by
      rw [ioff_succ, hk]
      have : a5.v 62 = sA (8 + ioff kt j) := by simp [ha5]
      rw [this]; congr 1; simp; omega
    have h63' : a5.v 63 = sA (foff kt (j + 1)) := by
      rw [foff_succ, hk]
      have : a5.v 63 = q.v 63 := by
        have : a5.v 63 = a3.v 63 := by simp [ha5, ha4, Function.update_apply]
        rw [this, v3 63 (by omega), v2 63 (by omega) (by omega)]
      rw [this, I.p63]; simp
    refine ⟨c5, c5, (v5 50 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans I.c50, h62', h63',
      v5 56 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      v5 41 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      base a5 v5 h5' (fun _ _ => rfl) rfl rfl rfl, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
    · exact keep a5 h5' (fun _ _ => rfl) i hi'
    · obtain rfl : i = j := Fin.ext hi'
      refine Or.inl ⟨hk, ?_⟩
      rw [h5, Function.update_self]
  · refine (ifA (k := W * 6 + 22) (fun _ => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
    swap
    · rw [z2, e59, hk] at h; simp [otag] at h
    refine seqA' (k1 := 4) (k2 := W * 6 + 18) (aset_run c2 (base := 131) (j := 50) (src := 1)
      (k := j) (by omega) (by omega) h131 h50) ?_ (by omega)
    rintro a3 rfl
    set a3 : A 𝔼 := { a2.setv 57 (hA (HI + 11 * D.n + j)) with
      h := Function.update a2.h (HI + 11 * D.n + j) (a2.v 1) } with ha3
    have v3 : ∀ i, i ≠ 57 → a3.v i = a2.v i := fun i h => Function.update_of_ne h _ _
    have c3 : Cst a3 := ⟨(v3 0 (by omega)).trans c2.z, (v3 1 (by omega)).trans c2.o,
      (v3 2 (by omega)).trans c2.f⟩
    refine seqA' (k1 := 1) (k2 := W * 6 + 17) (mov_run c3 60 56) ?_ (by omega)
    rintro a4 rfl
    set a4 := a3.setv 60 (a3.v 56) with ha4
    have h56 : a3.v 56 = hA (FHI + 2 * (D.n * D.m) + j * D.ℓ) := by
      rw [v3 56 (by omega), v2 56 (by omega) (by omega)]; exact I.p56
    have h137 : a4.v 137 = 4 * (D.ℓ : ℤ) := by
      have : a4.v 137 = a3.v 137 := by simp [ha4, Function.update_apply]
      rw [this, v3 137 (by omega), v2 137 (by omega) (by omega)]; exact e137
    set a5 := a4.setv 55 (hA (FHI + 2 * (D.n * D.m) + j * D.ℓ + D.ℓ)) with ha5
    refine stepA (k := W * 6 + 16) (a' := a5) rfl
      (by have : a4.v 56 = a3.v 56 := by simp [ha4, Function.update_apply]
          rw [e_vadd, this, h56, h137, ← hA_add]) ?_ |>.mono (by omega) fun _ h => h
    have c5 : Cst a5 := (c3.setv (by omega) _).setv (by omega) _
    have e5_63 : a5.v 63 = sA (foff kt j) := by
      have : a5.v 63 = a3.v 63 := by simp [ha5, ha4, Function.update_apply]
      rw [this, v3 63 (by omega), v2 63 (by omega) (by omega)]; exact I.p63
    refine seqA' (k1 := D.ℓ * 6 + 2) (k2 := W * 6 + 16 - (D.ℓ * 6 + 2))
      (copyS_run (𝔽 := 𝔽) D.ℓ a5 (FHI + 2 * (D.n * D.m) + j * D.ℓ) (foff kt j) c5
        (by simp [ha5, ha4, Function.update_apply, h56]) (by simp [ha5]) e5_63) ?_ (by omega)
    rintro a6 ⟨c6, e63, cp, hvals⟩
    have v6 : ∀ i, i ≠ 55 → i ≠ 57 → i ≠ 59 → i ≠ 60 → i ≠ 62 → i ≠ 63 → a6.v i = q.v i := by
      intro i p r s t u w
      rw [cp.v i t w]
      have : a5.v i = a3.v i := by simp [ha5, ha4, Function.update_apply, p, t]
      rw [this, v3 i r, v2 i s u]
    have e6_62 : a6.v 62 = sA (6 + ioff kt j) := by
      rw [cp.v 62 (by omega) (by omega)]
      have : a5.v 62 = a3.v 62 := by simp [ha5, ha4, Function.update_apply]
      rw [this, v3 62 (by omega)]; exact e62
    have e6_137 : a6.v 137 = 4 * (D.ℓ : ℤ) := by
      rw [v6 137 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e137
    set b1 := a6.setv 62 (sA (6 + ioff kt j + D.ℓ)) with hb1
    refine stepA (k := 5) (a' := b1) rfl (by rw [e_vadd, e6_62, e6_137, ← sA_add]) ?_
      |>.mono (by omega) fun _ h => h
    set b2 := b1.setv 62 (sA (6 + ioff kt j + D.ℓ + D.ℓ)) with hb2
    refine stepA (k := 4) (a' := b2) rfl
      (by have p1 : b1.v 62 = sA (6 + ioff kt j + D.ℓ) := by simp [hb1]
          have p2 : b1.v 137 = 4 * (D.ℓ : ℤ) := by simp [hb1, Function.update_apply, e6_137]
          rw [e_vadd, p1, p2, ← sA_add]) ?_
    have c_2 : Cst b2 := (c6.setv (by omega) _).setv (by omega) _
    have step4 : ∀ (r : A 𝔼) (x : ℕ), Cst r → r.v 62 = sA x →
        eff (.iadd (4 * 62) (4 * 62) (4 * 2)) r.enc = (r.setv 62 (sA (x + 1))).enc := by
      intro r x cr h
      rw [e_vadd, h, cr.f, sA_succ]
    set x := 6 + ioff kt j + D.ℓ + D.ℓ with hx
    have p2 : b2.v 62 = sA x := by simp [hb2]
    set b3 := b2.setv 62 (sA (x + 1)) with hb3
    refine stepA (k := 3) (a' := b3) rfl (step4 b2 x c_2 p2) ?_
    have c_3 : Cst b3 := c_2.setv (by omega) _
    set b4 := b3.setv 62 (sA (x + 2)) with hb4
    refine stepA (k := 2) (a' := b4) rfl (step4 b3 (x + 1) c_3 (by simp [hb3])) ?_
    have c_4 : Cst b4 := c_3.setv (by omega) _
    set b5 := b4.setv 62 (sA (x + 3)) with hb5
    refine stepA (k := 1) (a' := b5) rfl (step4 b4 (x + 2) c_4 (by simp [hb4])) ?_
    have c_5 : Cst b5 := c_4.setv (by omega) _
    set b6 := b5.setv 62 (sA (x + 4)) with hb6
    refine lastA (a' := b6) rfl (step4 b5 (x + 3) c_5 (by simp [hb5])) ?_
    have c_6 : Cst b6 := c_5.setv (by omega) _
    have v7 : ∀ i, i ≠ 62 → b6.v i = a6.v i := by
      intro i h; simp [hb6, hb5, hb4, hb3, hb2, hb1, Function.update_apply, h]
    have vq : ∀ i, i ≠ 55 → i ≠ 57 → i ≠ 59 → i ≠ 60 → i ≠ 62 → i ≠ 63 → b6.v i = q.v i :=
      fun i p r s t u w => (v7 i u).trans (v6 i p r s t u w)
    have h6 : b6.h = Function.update q.h (HI + 11 * D.n + j) 1 := by
      show a6.h = _
      rw [cp.h]
      show Function.update q.h _ (a2.v 1) = _
      rw [c2.o]
    have h6' : b6.h = Function.update q.h (HI + 11 * D.n + j) (b6.h (HI + 11 * D.n + j)) := by
      rw [h6, Function.update_self]
    have fh6 : ∀ y, ¬ (FHI + 2 * (D.n * D.m) + j * D.ℓ ≤ y ∧
        y < FHI + 2 * (D.n * D.m) + j * D.ℓ + D.ℓ) → b6.fh y = q.fh y := by
      intro y hy
      show a6.fh y = _
      rw [cp.fh y hy]
    have h62' : b6.v 62 = sA (5 + ioff kt (j + 1)) := by
      have : b6.v 62 = sA (x + 4) := by simp [hb6]
      rw [this, ioff_succ, hk]; congr 1; simp [hx]; omega
    have h63' : b6.v 63 = sA (foff kt (j + 1)) := by
      rw [v7 63 (by omega), e63, foff_succ, hk]; simp
    refine ⟨c_6, (vq 50 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans I.c50, h62', h63',
      vq 56 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      vq 41 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      base b6 vq h6' fh6 (cp.s.trans rfl) (cp.fs.trans rfl) (cp.j.trans rfl), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
    · exact keep b6 h6' (fun y hy => fh6 y (by omega)) i hi'
    · obtain rfl : i = j := Fin.ext hi'
      refine Or.inr ⟨v, hk, by rw [h6, Function.update_self], fun s => ?_⟩
      have := s.isLt
      show a6.fh _ = _
      rw [hvals s this]
      show q.fs (foff kt i + s) = v s
      rw [I.f.fs]
      exact (hout i).2 v hk s

theorem extParse_run (S : Sz D W) {a : A 𝔼} (F : Fx HI FHI D O a)
    (res : Option (KeyT 𝔼 D.n D.ℓ)) (hout : Outp a (layOpt (layFin (layOpt layVec)) res)) :
    RunA 𝔽 extParse a (W * (W * 6 + 33) + 20) (fun a' => Cst a' ∧ PaF HI FHI D a a' ∧
      a'.v 41 = otag res ∧ ∀ kt, res = some kt → KtRows HI FHI D a' kt) := by
  have hc := F.e.c
  unfold extParse
  refine seqA' (k1 := 2) (k2 := W * (W * 6 + 33) + 18) (extFlag_run hc) ?_ (by omega)
  rintro a1 rfl
  set a1 := (a.setv 6 (sA 2)).setv 41 (a.s 2) with ha1
  have c1 : Cst a1 := (hc.setv (by omega) _).setv (by omega) _
  have v1 : ∀ i, i ≠ 6 → i ≠ 41 → a1.v i = a.v i := by
    intro i p q; simp [ha1, Function.update_apply, p, q]
  have e41 : a1.v 41 = otag res := by
    have : a1.v 41 = a.s 2 := by simp [ha1]
    rw [this]; exact outp_tag hout
  cases res with
  | none =>
    refine (ifA (k := W * (W * 6 + 33) + 16) (fun h => ?_) (fun _ => ?_)).mono (by omega)
      fun _ h => h
    · rw [c1.z, e41] at h; simp [otag] at h
    exact skipA ⟨c1, c1, ⟨fun i hi => v1 i (by omega) (by omega), fun _ _ => rfl,
      fun _ _ => rfl, rfl, rfl, rfl⟩, e41, fun _ h => by simp at h⟩
  | some kt =>
    refine (ifA (k := W * (W * 6 + 33) + 16) (fun _ => ?_) (fun h => ?_)).mono (by omega)
      fun _ h => h
    swap
    · rw [c1.z, e41] at h; simp [otag] at h
    set a2 := a1.setv 62 (sA 5) with ha2
    refine stepA (k := W * (W * 6 + 33) + 15) (a' := a2) rfl (e_vconst a1 62 _) ?_
      |>.mono (by omega) fun _ h => h
    set a3 := a2.setv 63 (sA 0) with ha3
    refine stepA (k := W * (W * 6 + 33) + 14) (a' := a3) rfl (e_vconst a2 63 _) ?_
      |>.mono (by omega) fun _ h => h
    have c3 : Cst a3 := (c1.setv (by omega) _).setv (by omega) _
    refine seqA' (k1 := 1) (k2 := W * (W * 6 + 33) + 10) (mov_run c3 56 134) ?_ (by omega)
    rintro a4 rfl
    set a4 := a3.setv 56 (a3.v 134) with ha4
    have c4 : Cst a4 := c3.setv (by omega) _
    have v4 : ∀ i, i ≠ 6 → i ≠ 41 → i ≠ 56 → i ≠ 62 → i ≠ 63 → a4.v i = a.v i := by
      intro i p q r s t
      have : a4.v i = a1.v i := by simp [ha4, ha3, ha2, Function.update_apply, r, s, t]
      rw [this, v1 i p q]
    have n107 : a4.v 107 = (D.n : ℤ) :=
      (v4 107 (by omega) (by omega) (by omega) (by omega) (by omega)).trans F.e.g.n
    have h134 : a3.v 134 = hA (FHI + 2 * (D.n * D.m)) := by
      have : a3.v 134 = a.v 134 := by simp [ha3, ha2, ha1, Function.update_apply]
      rw [this]; exact F.b.kt
    have hio : ioff kt 0 = 0 := by simp [ioff]
    have hfo : foff kt 0 = 0 := by simp [foff]
    -- the loop, relative to the state after the flag was read
    have b4 : Bs HI FHI D a4 := by
      have p : ∀ i, 100 ≤ i → a4.v i = a.v i := fun i h =>
        v4 i (by omega) (by omega) (by omega) (by omega) (by omega)
      have b := F.b
      exact ⟨(p _ (by omega)).trans b.kf, (p _ (by omega)).trans b.kp,
        (p _ (by omega)).trans b.zb, (p _ (by omega)).trans b.cdf,
        (p _ (by omega)).trans b.cdp, (p _ (by omega)).trans b.rhf,
        (p _ (by omega)).trans b.rhp, (p _ (by omega)).trans b.krf,
        (p _ (by omega)).trans b.u, (p _ (by omega)).trans b.z,
        (p _ (by omega)).trans b.cf, (p _ (by omega)).trans b.ktf,
        (p _ (by omega)).trans b.c, (p _ (by omega)).trans b.kr,
        (p _ (by omega)).trans b.kt, (p _ (by omega)).trans b.out,
        (p _ (by omega)).trans b.m4, (p _ (by omega)).trans b.l4⟩
    have hout4 : ∀ j : Fin D.n, a4.s (6 + ioff kt j) = otag (kt j) ∧
        ∀ v, kt j = some v → ∀ r : Fin D.ℓ, a4.fs (foff kt j + r) = v r :=
      fun j => outp_kt D hout j
    refine forUp_run (k := W * 6 + 30) D.n (PInv HI FHI D kt a4) (by omega) ?_ ?_ ?_ ?_
      (K := W * (W * 6 + 33) + 10) ?_
    · refine ⟨c4.setv (by omega) _, by simp, ?_, ?_, ?_, rfl,
        ⟨fun i hi => ?_, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, fun j hj => by omega⟩
      · rw [hio]; simp [ha4, ha3, ha2, Function.update_apply]
      · rw [hfo]; simp [ha4, ha3, Function.update_apply]
      · simp [ha4, Function.update_apply, h134]
      · show Function.update a4.v 50 0 i = a4.v i
        rw [Function.update_of_ne (by omega)]
    · intro t _ q I
      exact ⟨I.c, I.c50, (I.f.v 107 (by omega)).trans n107⟩
    · intro t ht q I
      exact parseRow_run (𝔽 := 𝔽) S b4 hout4 ⟨t, ht⟩ I
    · intro q I
      have f := I.f
      have q41 : q.v 41 = otag (some kt) := by
        have : a4.v 41 = a1.v 41 := by simp [ha4, ha3, ha2, Function.update_apply]
        rw [I.p41, this, e41]
      refine ⟨I.c, ⟨fun i hi => ?_, f.h, f.fh, f.s, f.fs, f.j⟩, q41, fun kt' h j => ?_⟩
      · rw [f.v i hi, v4 i (by omega) (by omega) (by omega) (by omega) (by omega)]
      · obtain rfl : kt = kt' := Option.some.inj h
        exact I.rows j j.isLt
    · have := Nat.mul_le_mul S.n (show W * 6 + 30 + 3 ≤ W * 6 + 33 by omega)
      omega

end Parse

end RoundOptVSS.Supplement.DevLC
end

section
/-! The subroutine calls inside Protocol 9. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## The final output -/

def extFinal : Blk :=
  extFlag ;; vconst 6 (sA 1) ;; vload 80 6 ;; vconst 81 0 ;;
    Blk.ifLt 0 80 (mov 81 80 ;; mov 60 135 ;; vadd 55 60 80 ;; vadd 55 55 80 ;; vadd 55 55 80 ;;
      vadd 55 55 80 ;; vconst 63 (sA 0) ;; copyS) Blk.skip

section Calls

variable {HI FHI W : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh}

structure FiF (a a' : A 𝔼) : Prop where
  v : ∀ i, i < 3 ∨ i = 8 ∨ i = 10 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ 100 ≤ i → a'.v i = a.v i
  h : a'.h = a.h
  s : a'.s = a.s
  fs : a'.fs = a.fs
  j : a'.j = a.j

theorem extFinal_run {a : A 𝔼} (F : Fx HI FHI D O a) (hhW : hh ≤ W)
    (res : Option (Fin hh → 𝔼)) (hout : Outp a (layOpt layVec res)) :
    RunA 𝔽 extFinal a (W * 6 + 20) (fun a' => Cst a' ∧ FiF a a' ∧ a'.v 41 = otag res ∧
      ∀ r, res = some r → a'.v 81 = (hh : ℤ) ∧
        ∀ i : Fin hh, a'.fh (FHI + 3 * (D.n * D.m) + i) = r i) := by
  have hc := F.e.c
  unfold extFinal
  refine seqA' (k1 := 2) (k2 := W * 6 + 18) (extFlag_run hc) ?_ (by omega)
  rintro a1 rfl
  set a1 := (a.setv 6 (sA 2)).setv 41 (a.s 2) with ha1
  have c1 : Cst a1 := (hc.setv (by omega) _).setv (by omega) _
  refine stepA (k := W * 6 + 17) (a' := a1.setv 6 (sA 1)) rfl (e_vconst a1 6 _) ?_
    |>.mono (by omega) fun _ h => h
  set a2 := a1.setv 6 (sA 1) with ha2
  refine stepA (k := W * 6 + 16) (a' := a2.setv 80 (a.s 1)) rfl
    (e_sload a2 80 6 (k := 1) (by simp [ha2])) ?_ |>.mono (by omega) fun _ h => h
  set a3 := a2.setv 80 (a.s 1) with ha3
  refine stepA (k := W * 6 + 15) (a' := a3.setv 81 0) rfl (e_vconst a3 81 _) ?_
    |>.mono (by omega) fun _ h => h
  set a4 := a3.setv 81 0 with ha4
  have c4 : Cst a4 := ((c1.setv (by omega) _).setv (by omega) _).setv (by omega) _
  have v4 : ∀ i, i ≠ 6 → i ≠ 41 → i ≠ 80 → i ≠ 81 → a4.v i = a.v i := by
    intro i p q r s
    simp [ha4, ha3, ha2, ha1, Function.update_apply, p, q, r, s]
  have e41 : a4.v 41 = otag res := by
    have : a4.v 41 = a.s 2 := by simp [ha4, ha3, ha2, ha1, Function.update_apply]
    rw [this]; exact outp_tag hout
  have e80 : a4.v 80 = a.s 1 := by simp [ha4, ha3, Function.update_apply]
  have e81 : a4.v 81 = 0 := by simp [ha4]
  -- the number of field elements
  have hn1 : (a.s 1).toNat = (layOpt layVec res : MVal 𝔼).flds.length := hout.n1
  have hlen : ∀ r, res = some r → (layOpt layVec res : MVal 𝔼).flds = List.ofFn r := by
    rintro r rfl
    show ([] : List 𝔼) ++ (layVec r).flds = _
    rw [List.nil_append, layVec_eq, flV_flds]
  refine (ifA (k := W * 6 + 13) (fun h => ?_) (fun h => ?_)).mono (by omega) fun _ h => h
  swap
  · rw [c4.z, e80] at h
    refine skipA ⟨c4, c4, ⟨fun i hi => v4 i (by omega) (by omega) (by omega) (by omega),
      rfl, rfl, rfl, rfl⟩, e41, fun r hr => ?_⟩
    have : hh = 0 := by
      rw [hlen r hr] at hn1
      simp at hn1
      omega
    subst this
    exact ⟨e81, fun i => i.elim0⟩
  rw [c4.z, e80] at h
  rcases res with _ | r
  · exfalso
    have : (layOpt layVec (none : Option (Fin hh → 𝔼)) : MVal 𝔼).flds = [] := rfl
    rw [this] at hn1
    simp at hn1
    omega
  have es : a.s 1 = (hh : ℤ) := by
    rw [hlen r rfl] at hn1
    simp at hn1
    omega
  refine seqA' (k1 := 1) (k2 := W * 6 + 10) (mov_run c4 81 80) ?_ (by omega)
  rintro q1 rfl
  set q1 := a4.setv 81 (a4.v 80) with hq1
  have d1 : Cst q1 := c4.setv (by omega) _
  refine seqA' (k1 := 1) (k2 := W * 6 + 9) (mov_run d1 60 135) ?_ (by omega)
  rintro q2 rfl
  set q2 := q1.setv 60 (q1.v 135) with hq2
  have d2 : Cst q2 := d1.setv (by omega) _
  have e135 : q1.v 135 = hA (FHI + 3 * (D.n * D.m)) := by
    have : q1.v 135 = a4.v 135 := by simp [hq1, Function.update_apply]
    rw [this, v4 135 (by omega) (by omega) (by omega) (by omega)]; exact F.b.out
  set d := FHI + 3 * (D.n * D.m) with hd
  have e60 : q2.v 60 = hA d := by simp [hq2, e135]
  have q2_80 : q2.v 80 = (hh : ℤ) := by
    have : q2.v 80 = a4.v 80 := by simp [hq2, hq1, Function.update_apply]
    rw [this, e80, es]
  set q3 := q2.setv 55 (hA d + hh) with hq3
  refine stepA (k := W * 6 + 8) (a' := q3) rfl (by rw [e_vadd, e60, q2_80]) ?_
    |>.mono (by omega) fun _ h => h
  have step : ∀ (q : A 𝔼) (x : ℤ), q.v 55 = x → q.v 80 = (hh : ℤ) →
      eff (.iadd (4 * 55) (4 * 55) (4 * 80)) q.enc = (q.setv 55 (x + hh)).enc := by
    intro q x p r
    rw [e_vadd, p, r]
  have k80 : ∀ (q : A 𝔼) (x : ℤ), (q.setv 55 x).v 80 = q.v 80 := fun q x => by
    simp [Function.update_apply]
  have s55 : ∀ (q : A 𝔼) (x : ℤ), (q.setv 55 x).v 55 = x := fun q x => by simp
  set q4 := q3.setv 55 (hA d + hh + hh) with hq4
  refine stepA (k := W * 6 + 7) (a' := q4) rfl
    (step q3 _ (s55 _ _) ((k80 _ _).trans q2_80)) ?_ |>.mono (by omega) fun _ h => h
  set q5 := q4.setv 55 (hA d + hh + hh + hh) with hq5
  have q3_80 : q3.v 80 = (hh : ℤ) := (k80 _ _).trans q2_80
  have q4_80 : q4.v 80 = (hh : ℤ) := (k80 _ _).trans q3_80
  refine stepA (k := W * 6 + 6) (a' := q5) rfl (step q4 _ (s55 _ _) q4_80) ?_
    |>.mono (by omega) fun _ h => h
  have q5_80 : q5.v 80 = (hh : ℤ) := (k80 _ _).trans q4_80
  set q6 := q5.setv 55 (hA d + hh + hh + hh + hh) with hq6
  refine stepA (k := W * 6 + 5) (a' := q6) rfl (step q5 _ (s55 _ _) q5_80) ?_
    |>.mono (by omega) fun _ h => h
  set q7 := q6.setv 63 (sA 0) with hq7
  refine stepA (k := W * 6 + 4) (a' := q7) rfl (e_vconst q6 63 _) ?_
    |>.mono (by omega) fun _ h => h
  have d7 : Cst q7 :=
    ((((d2.setv (by omega) _).setv (by omega) _).setv (by omega) _).setv (by omega) _).setv
      (by omega) _
  have v7 : ∀ i, i ≠ 55 → i ≠ 60 → i ≠ 63 → i ≠ 81 → q7.v i = a4.v i := by
    intro i p r s t
    simp [hq7, hq6, hq5, hq4, hq3, hq2, hq1, Function.update_apply, p, r, s, t]
  refine (copyS_run (𝔽 := 𝔽) hh q7 d 0 d7 ?_ ?_ ?_).mono (by omega) ?_
  · have : q7.v 60 = q2.v 60 := by
      simp [hq7, hq6, hq5, hq4, hq3, Function.update_apply]
    rw [this, e60]
  · have : q7.v 55 = hA d + hh + hh + hh + hh := by
      simp [hq7, hq6, Function.update_apply]
    rw [this, hA_add]
    unfold hA
    simp only [hd]
    push_cast
    ring
  · simp [hq7]
  rintro q8 ⟨d8, _, cp, hvals⟩
  have v8 : ∀ i, i ≠ 55 → i ≠ 60 → i ≠ 63 → i ≠ 81 → q8.v i = a4.v i := by
    intro i p r s t
    rw [cp.v i r s]; exact v7 i p r s t
  refine ⟨d8, ⟨fun i hi => ?_, cp.h.trans rfl, cp.s.trans rfl, cp.fs.trans rfl,
    cp.j.trans rfl⟩, ?_, fun r' hr' => ?_⟩
  · rw [v8 i (by omega) (by omega) (by omega) (by omega),
      v4 i (by omega) (by omega) (by omega) (by omega)]
  · rw [v8 41 (by omega) (by omega) (by omega) (by omega)]; exact e41
  obtain rfl : r = r' := Option.some.inj hr'
  refine ⟨?_, fun i => ?_⟩
  · rw [cp.v 81 (by omega) (by omega)]
    have : q7.v 81 = a4.v 80 := by
      simp [hq7, hq6, hq5, hq4, hq3, hq2, hq1, Function.update_apply]
    rw [this, e80, es]
  · rw [hvals i i.isLt, Nat.zero_add]
    show q7.fs _ = _
    exact outp_vec hout i

/-! ## The calls -/

/-- The cost of one call. -/
abbrev callK (W B : ℕ) : ℕ := 100 * W ^ 3 + 22 * B

theorem m_le (S : Sz D W) : D.m ≤ (W + 1) * W := by
  unfold Data.m
  exact Nat.mul_le_mul (Nat.succ_le_succ S.n) S.ell

theorem callK_ge {W B ke Lv kx : ℕ} (hw : 20 ≤ W) (h1 : ke ≤ 60 * W ^ 3 + 200 * W ^ 2)
    (h2 : Lv ≤ 7 * W ^ 2) (h3 : kx ≤ 30 * W ^ 2) :
    ke + 22 * B + 9 * Lv + kx + 18 ≤ callK W B := by
  unfold callK
  have e : 20 * W ^ 2 ≤ W ^ 3 := by
    have : W ^ 3 = W * W ^ 2 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hw
  have e2 : 400 ≤ W ^ 2 := by
    have := Nat.pow_le_pow_left hw 2
    omega
  omega

theorem keep_env {a a1 : A 𝔼} (E : Env HI FHI D a) (c : Cst a1) (k : Keep 20 a a1) :
    Env HI FHI D a1 :=
  ⟨c, E.g.agr ⟨fun x _ => by rw [k.h], fun y _ => by rw [k.fh],
    fun g h _ => k.v g (Or.inr (by omega))⟩⟩

theorem keep_kt {a a1 : A 𝔼} {K : KeyT 𝔼 D.n D.ℓ} (T : KeyTab HI a K) (k : Keep 20 a a1) :
    KeyTab HI a1 K :=
  T.congr (k.v 120 (Or.inr (by omega))) (k.v 121 (Or.inr (by omega))) k.h k.fh

theorem outEm (S : Sz D W) {a : A 𝔼} (E : Env HI FHI D a) {i : ℕ} (h40 : a.v 40 = (i : ℤ))
    (hi : i ≤ D.n) {K : KeyT 𝔼 D.n D.ℓ} (TK : KeyTab HI a K) :
    ∀ a1, Cst a1 → Keep 20 a a1 →
      EmV 𝔽 31 (emOutIn 40) a1 (D.outInV i K) (60 * W ^ 3 + 200 * W ^ 2) := fun a1 c k =>
  emOutIn_em (keep_env E c k) S (by omega) (by omega)
    ((k.v 40 (Or.inr (by omega))).trans h40) hi (keep_kt TK k)

theorem searchEm (S : Sz D W) {a : A 𝔼} (E : Env HI FHI D a) {i : ℕ} (h40 : a.v 40 = (i : ℤ))
    (hi : i ≤ D.n) {K : KeyT 𝔼 D.n D.ℓ} (TK : KeyTab HI a K) {Z : Finset (Fin D.n)}
    (TZ : ZTab HI a Z) {b : ℤ} (h43 : a.v 43 = b) :
    ∀ a1, Cst a1 → Keep 20 a a1 →
      EmV 𝔽 31 (emSearchIn 40 43) a1 (D.searchInV i Z K b) (60 * W ^ 3 + 200 * W ^ 2) := by
  intro a1 c k
  refine emSearchIn_em (keep_env E c k) S (by omega) (by omega) (by omega)
    ((k.v 40 (Or.inr (by omega))).trans h40) hi (keep_kt TK k) ?_
    ((k.v 43 (Or.inr (by omega))).trans h43)
  unfold ZTab at *
  rw [k.v 122 (Or.inr (by omega)), k.h]
  exact TZ

/-- `Out` followed by the update of row `b`. -/
theorem callOut_run (S : Sz D W) {a : A 𝔼} (F : Fx HI FHI D O a) (hz : Zs a) {s : Orc.PSt D}
    (T : St HI FHI D a s) (b : Fin D.n) (h40 : a.v 40 = (((b : ℕ) + 1 : ℕ) : ℤ))
    (h45 : a.v 45 = (b : ℕ)) (h61 : a.v 61 = hA (FHI + b * D.m)) {K : KeyT 𝔼 D.n D.ℓ}
    (TK : KeyTab HI a K) {B : ℕ} {cOut : Program} {res : Option (Fin D.m → 𝔼)}
    (hrun : RunsWithin 𝔽 cOut (D.outInV ((b : ℕ) + 1) K) (layOpt layVec res) B) :
    RunA 𝔽 (callX (emOutIn 40) cOut extUpd) a (callK W B) (fun a' => Cst a' ∧ Zs a' ∧
      Fx HI FHI D O a' ∧ St HI FHI D a' (O.upd s b res) ∧ UpF HI D.n a a') := by
  have hb := b.isLt
  refine (callX_run (kx := D.m * 11 + 30) F.e.c hz (lz_outInV S _ K)
    (outEm S F.e h40 (by omega) TK) hrun ?_).mono
    (callK_ge S.w le_rfl le_rfl ?_) fun _ h => h
  swap
  · have := m_le S
    have := S.w
    nlinarith
  intro a1 c1 ho h1 fh1 v1
  have F1 : Fx HI FHI D O a1 := F.keep c1 (fun i hi => v1 i (Or.inr (by omega)))
    (fun _ _ => by rw [h1]) (fun _ _ => by rw [fh1])
  have T1 : St HI FHI D a1 s := T.keep (fun _ _ => by rw [h1]) (fun _ _ _ => by rw [fh1])
  refine (extUpd_run S F1 T1 b ((v1 45 (by omega)).trans h45) ((v1 61 (by omega)).trans h61)
    res (outp_tag ho) (fun r hr => ?_)).mono le_rfl ?_
  · subst hr; exact outp_vec ho
  rintro a2 ⟨e2, c2, F2, T2, u2⟩
  refine ⟨e2, fun a3 c3 z3 cl => ⟨c3, z3, ?_, ?_, ?_⟩⟩
  · exact F2.keep c3 (fun i hi => cl.v i (by omega) (by omega)) (fun _ _ => by rw [cl.h])
      (fun _ _ => by rw [cl.fh])
  · exact T2.keep (fun _ _ => by rw [cl.h]) (fun _ _ _ => by rw [cl.fh])
  · refine ⟨⟨fun i hi => ?_⟩, fun x p q => ?_, fun x hx => ?_⟩
    · rw [cl.v i (by omega) (by omega), u2.mf.v i hi, v1 i (Or.inr (by omega))]
    · rw [cl.h, u2.z x p q, h1]
    · rw [cl.h, u2.low x hx, h1]

/-- The result of `Search` as a flag. -/
theorem callFlag_run (S : Sz D W) {a : A 𝔼} (F : Fx HI FHI D O a) (hz : Zs a) {s : Orc.PSt D}
    (T : St HI FHI D a s) {i : ℕ} (hi : i ≤ D.n) (h40 : a.v 40 = (i : ℤ))
    {K : KeyT 𝔼 D.n D.ℓ} (TK : KeyTab HI a K) {Z : Finset (Fin D.n)} (TZ : ZTab HI a Z)
    {b : ℤ} (h43 : a.v 43 = b) {B : ℕ} {cS : Program} {res : Option (KeyT 𝔼 D.n D.ℓ)}
    (hrun : RunsWithin 𝔽 cS (D.searchInV i Z K b) (layOpt (layFin (layOpt layVec)) res) B) :
    RunA 𝔽 (callX (emSearchIn 40 43) cS extFlag) a (callK W B) (fun a' => Cst a' ∧ Zs a' ∧
      Fx HI FHI D O a' ∧ St HI FHI D a' s ∧ a'.v 41 = otag res ∧
      (∀ i, i = 40 ∨ i = 42 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 61 ∨ 100 ≤ i → a'.v i = a.v i) ∧
      a'.h = a.h ∧ a'.fh = a.fh) := by
  refine (callX_run (kx := 2) F.e.c hz (lz_searchInV S _ Z K b)
    (searchEm S F.e h40 hi TK TZ h43) hrun ?_).mono
    (callK_ge S.w le_rfl le_rfl ?_) fun _ h => h
  swap
  · have := Nat.pow_le_pow_left S.w 2
    omega
  intro a1 c1 ho h1 fh1 v1
  refine (extFlag_run c1).mono le_rfl ?_
  rintro a2 rfl
  have v2 : ∀ i, i ≠ 6 → i ≠ 41 → ((a1.setv 6 (sA 2)).setv 41 (a1.s 2)).v i = a1.v i := by
    intro i p q; simp [Function.update_apply, p, q]
  refine ⟨ext_of rfl rfl rfl (fun i hi => v2 i (by omega) (by omega)), fun a3 c3 z3 cl => ?_⟩
  have v3 : ∀ i, i ≠ 6 → i ≠ 19 → i ≠ 41 → i < 3 ∨ 31 ≤ i → a3.v i = a.v i := by
    intro i p q r t
    rw [cl.v i p q, v2 i p r, v1 i t]
  have h3 : a3.h = a.h := cl.h.trans h1
  have fh3 : a3.fh = a.fh := cl.fh.trans fh1
  refine ⟨c3, z3, ?_, ?_, ?_, fun i hi => v3 i (by omega) (by omega) (by omega) (by omega),
    h3, fh3⟩
  · exact F.keep c3 (fun i hi => v3 i (by omega) (by omega) (by omega) (by omega))
      (fun _ _ => by rw [h3]) (fun _ _ => by rw [fh3])
  · exact T.keep (fun _ _ => by rw [h3]) (fun _ _ _ => by rw [fh3])
  · rw [cl.v 41 (by omega) (by omega)]
    have : ((a1.setv 6 (sA 2)).setv 41 (a1.s 2)).v 41 = a1.s 2 := by simp
    rw [this]; exact outp_tag ho

/-- The result of `Search` parsed into `KT`. -/
theorem callParse_run (S : Sz D W) {a : A 𝔼} (F : Fx HI FHI D O a) (hz : Zs a) {s : Orc.PSt D}
    (T : St HI FHI D a s) {i : ℕ} (hi : i ≤ D.n) (h40 : a.v 40 = (i : ℤ))
    {K : KeyT 𝔼 D.n D.ℓ} (TK : KeyTab HI a K) {Z Z' : Finset (Fin D.n)} (TZ : ZTab HI a Z)
    (TZ' : Flags HI 6 a Z') {b : ℤ} (h43 : a.v 43 = b) {B : ℕ} {cS : Program}
    {res : Option (KeyT 𝔼 D.n D.ℓ)}
    (hrun : RunsWithin 𝔽 cS (D.searchInV i Z K b) (layOpt (layFin (layOpt layVec)) res) B) :
    RunA 𝔽 (callX (emSearchIn 40 43) cS extParse) a (callK W B) (fun a' => Cst a' ∧ Zs a' ∧
      Fx HI FHI D O a' ∧ St HI FHI D a' s ∧ a'.v 41 = otag res ∧
      (∀ i, i = 40 ∨ i = 42 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 61 ∨ 100 ≤ i → a'.v i = a.v i) ∧
      Flags HI 6 a' Z' ∧ ∀ kt, res = some kt → KtRows HI FHI D a' kt) := by
  refine (callX_run (kx := W * (W * 6 + 33) + 20) F.e.c hz (lz_searchInV S _ Z K b)
    (searchEm S F.e h40 hi TK TZ h43) hrun ?_).mono
    (callK_ge S.w le_rfl le_rfl ?_) fun _ h => h
  swap
  · have := S.w
    nlinarith
  intro a1 c1 ho h1 fh1 v1
  have F1 : Fx HI FHI D O a1 := F.keep c1 (fun i hi => v1 i (Or.inr (by omega)))
    (fun _ _ => by rw [h1]) (fun _ _ => by rw [fh1])
  refine (extParse_run S F1 res ho).mono le_rfl ?_
  rintro a2 ⟨c2, pf, e41, kr⟩
  refine ⟨ext_of pf.s pf.fs pf.j (fun i hi => pf.v i (by omega)), fun a3 c3 z3 cl => ?_⟩
  have v3 : ∀ i, i = 40 ∨ i = 42 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 61 ∨ 100 ≤ i →
      a3.v i = a.v i := by
    intro i hi
    rw [cl.v i (by omega) (by omega), pf.v i (by omega), v1 i (by omega)]
  have h3 : ∀ x, ¬ (HI + 11 * D.n ≤ x ∧ x < HI + 11 * D.n + D.n) → a3.h x = a.h x := by
    intro x hx
    rw [cl.h, pf.h x hx, h1]
  have fh3 : ∀ y, ¬ (FHI + 2 * (D.n * D.m) ≤ y ∧ y < FHI + 2 * (D.n * D.m) + D.n * D.ℓ) →
      a3.fh y = a.fh y := by
    intro y hy
    rw [cl.fh, pf.fh y hy, fh1]
  refine ⟨c3, z3, ?_, ?_, ?_, v3, fun j => ?_, fun kt hkt j => ?_⟩
  · exact F.keep c3 (fun i hi => v3 i (by omega)) (fun x hx => h3 x (by omega))
      (fun y hy => fh3 y (by omega))
  · exact T.keep (fun x hx => h3 x (by omega)) (fun y p q => fh3 y (by omega))
  · rw [cl.v 41 (by omega) (by omega)]; exact e41
  · have := j.isLt
    rw [h3 _ (by omega)]; exact TZ' j
  · rcases kr kt hkt j with ⟨e, h0⟩ | ⟨x, e, h1', hv⟩
    · exact Or.inl ⟨e, by rw [cl.h]; exact h0⟩
    · exact Or.inr ⟨x, e, by rw [cl.h]; exact h1', fun r => by rw [cl.fh]; exact hv r⟩

/-- `Out` at instance `0`, extracting the final output. -/
theorem callFinal_run (S : Sz D W) {a : A 𝔼} (F : Fx HI FHI D O a) (hz : Zs a) (hhW : hh ≤ W)
    (h40 : a.v 40 = ((0 : ℕ) : ℤ)) {K : KeyT 𝔼 D.n D.ℓ} (TK : KeyTab HI a K) {B : ℕ}
    {cOut : Program} {res : Option (Fin hh → 𝔼)}
    (hrun : RunsWithin 𝔽 cOut (D.outInV 0 K) (layOpt layVec res) B) :
    RunA 𝔽 (callX (emOutIn 40) cOut extFinal) a (callK W B) (fun a' => Cst a' ∧ Zs a' ∧
      (∀ i, 100 ≤ i → a'.v i = a.v i) ∧ a'.v 41 = otag res ∧
      ∀ r, res = some r → a'.v 81 = (hh : ℤ) ∧
        ∀ i : Fin hh, a'.fh (FHI + 3 * (D.n * D.m) + i) = r i) := by
  refine (callX_run (kx := W * 6 + 20) F.e.c hz (lz_outInV S _ K)
    (outEm S F.e h40 (by omega) TK) hrun ?_).mono
    (callK_ge S.w le_rfl le_rfl ?_) fun _ h => h
  swap
  · have := S.w
    nlinarith
  intro a1 c1 ho h1 fh1 v1
  have F1 : Fx HI FHI D O a1 := F.keep c1 (fun i hi => v1 i (Or.inr (by omega)))
    (fun _ _ => by rw [h1]) (fun _ _ => by rw [fh1])
  refine (extFinal_run F1 hhW res ho).mono le_rfl ?_
  rintro a2 ⟨c2, ff, e41, hr⟩
  refine ⟨ext_of ff.s ff.fs ff.j (fun i hi => ff.v i (by omega)), fun a3 c3 z3 cl => ?_⟩
  refine ⟨c3, z3, fun i hi => ?_, ?_, fun r h => ?_⟩
  · rw [cl.v i (by omega) (by omega), ff.v i (by omega), v1 i (by omega)]
  · rw [cl.v 41 (by omega) (by omega)]; exact e41
  · obtain ⟨p, q⟩ := hr r h
    exact ⟨by rw [cl.v 81 (by omega) (by omega)]; exact p,
      fun i => by rw [cl.fh]; exact q i⟩

end Calls

end RoundOptVSS.Supplement.DevLC
end

section
/-! The loops of Protocol 9. -/

namespace RoundOptVSS.Supplement.DevLC

open RoundOptVSS RoundOptVSS.Supplement

variable {𝔽 𝔼 : Type} [Field 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

/-! ## The program -/

section Prog
variable (cOut cS : Program)

def initIter : Blk :=
  vadd 40 45 1 ;; keyLoop bodyRaw ;; aset 128 45 1 ;; aset 130 45 0 ;;
    callX (emOutIn 40) cOut extUpd ;; vadd 61 61 136

def initLoop : Blk := mov 61 132 ;; forUp 45 107 (initIter cOut)

def searchOne : Blk :=
  Blk.ifLt 42 107 Blk.skip
    (aget 55 129 45 ;;
      Blk.ifLt 0 55 Blk.skip
        (vadd 40 45 1 ;; keyLoop bodySearch ;; zbLoop ;; vconst 43 1 ;;
          callX (emSearchIn 40 43) cS extFlag ;; Blk.ifLt 0 41 (mov 42 45) Blk.skip))

def closeStep : Blk :=
  mov 42 107 ;; forUp 45 107 (searchOne cS) ;; Blk.ifLt 42 107 (aset 129 42 1) Blk.skip

def closeZ : Blk := copyU ;; forUp 46 109 (closeStep cS)

def recOne : Blk :=
  aget 55 128 45 ;;
    Blk.ifLt 0 55
      (vadd 40 45 1 ;; keyLoop bodySearch ;; zbLoop ;; vconst 43 0 ;;
        callX (emSearchIn 40 43) cS extParse ;;
        Blk.ifLt 0 41 (keyLoop bodyRec ;; callX (emOutIn 40) cOut extUpd) Blk.skip)
      Blk.skip

def recover : Blk := mov 61 132 ;; forUp 45 107 (recOne cOut cS ;; vadd 61 61 136)

def mainLoop : Blk := forUp 47 109 (closeZ cS ;; recover cOut cS)

def finalPhase : Blk :=
  closeZ cS ;; vconst 40 0 ;; keyLoop bodyFinal ;; callX (emOutIn 40) cOut extFinal

def protoBlk : Blk := initLoop cOut ;; mainLoop cOut cS ;; finalPhase cOut cS

end Prog

/-! ## The invariant -/

section Loops

variable {HI FHI W B : ℕ} {D : Data 𝔼} {hh : ℕ} {O : Orc D hh} {cOut cS : Program}

structure Inv (HI FHI : ℕ) (D : Data 𝔼) {hh : ℕ} (O : Orc D hh) (s : Orc.PSt D) (a : A 𝔼) :
    Prop where
  c : Cst a
  z : Zs a
  f : Fx HI FHI D O a
  t : St HI FHI D a s

theorem Inv.keep {a a' : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a) (c : Cst a')
    (es : a'.s = a.s) (efs : a'.fs = a.fs) (hv : ∀ i, 100 ≤ i → a'.v i = a.v i)
    (hh' : ∀ x, x < HI + 6 * D.n ∨ (HI + 7 * D.n ≤ x ∧ x < HI + 8 * D.n) → a'.h x = a.h x)
    (hf : ∀ y, y < FHI + 2 * (D.n * D.m) → a'.fh y = a.fh y) : Inv HI FHI D O s a' := by
  refine ⟨c, ⟨es.trans I.z.1, efs.trans I.z.2⟩, I.f.keep c hv (fun x hx => hh' x (by omega))
    (fun y hy => hf y (by omega)), I.t.keep (fun x hx => hh' x (by omega))
    (fun y _ q => hf y (by omega))⟩

/-- The two tables built for a call. -/
theorem KeyTab.keepB {a a' : A 𝔼} {K : KeyT 𝔼 D.n D.ℓ} (T : KeyTab HI a K) (b : Bs HI FHI D a)
    (h120 : a'.v 120 = a.v 120) (h121 : a'.v 121 = a.v 121)
    (hh' : ∀ x, HI + 8 * D.n ≤ x → x < HI + 10 * D.n → a'.h x = a.h x) (hf : a'.fh = a.fh) :
    KeyTab HI a' K := by
  obtain ⟨kf, kp, g1, g2, e1, e2, rows⟩ := T
  have k1 : kf = HI + 8 * D.n := by
    have := e1.symm.trans b.kf
    unfold hA at this; omega
  have k2 : kp = HI + 9 * D.n := by
    have := e2.symm.trans b.kp
    unfold hA at this; omega
  refine ⟨kf, kp, g1, g2, h120.trans e1, h121.trans e2, fun j => ?_⟩
  have := j.isLt
  rcases rows j with ⟨p, q⟩ | ⟨v, y, p, q, r, t⟩
  · exact Or.inl ⟨p, (hh' _ (by omega) (by omega)).trans q⟩
  · exact Or.inr ⟨v, y, p, (hh' _ (by omega) (by omega)).trans q,
      (hh' _ (by omega) (by omega)).trans r, fun i => by rw [hf]; exact t i⟩

/-- `keyLoop` keeps the invariant. -/
theorem Inv.kt {a a' : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a) (c : Cst a')
    (k : KtF HI D.n a a') : Inv HI FHI D O s a' :=
  I.keep c k.s k.fs (fun i h => k.v i (by omega)) (fun x hx => k.h x (by omega))
    (fun _ _ => by rw [k.fh])

theorem flags_kt {a a' : A 𝔼} {Z : Finset (Fin D.n)} (F : Flags HI 6 a Z) (k : KtF HI D.n a a') :
    Flags HI 6 a' Z := fun j => by
  have := j.isLt
  rw [k.h _ (by omega)]; exact F j

section Oracles

variable (S : Sz D W)
  (hM : ∀ (b : Fin D.n) (K : KeyT 𝔼 D.n D.ℓ),
    RunsWithin 𝔽 cOut (D.outInV ((b : ℕ) + 1) K) (layOpt layVec (O.outM b K)) B)
  (hS : ∀ (b : Fin D.n) (Z : Finset (Fin D.n)) (K : KeyT 𝔼 D.n D.ℓ) (mode : Bool),
    RunsWithin 𝔽 cS (D.searchInV ((b : ℕ) + 1) Z K (if mode then 1 else 0))
      (layOpt (layFin (layOpt layVec)) (O.srchM b Z K mode)) B)

theorem callK_big (S : Sz D W) : 1000 * W ≤ callK W B := by
  have h := S.w
  have : 400 ≤ W ^ 2 := by
    have := Nat.pow_le_pow_left h 2
    omega
  have e : W ^ 3 = W ^ 2 * W := by ring
  have : 400 * W ≤ W ^ 3 := by rw [e]; exact Nat.mul_le_mul_right _ this
  unfold callK
  omega

/-! ## Initialisation -/

noncomputable def sInit (O : Orc D hh) (t : ℕ) : Orc.PSt D :=
  ((List.finRange D.n).take t).foldl O.init1 (∅, fun _ => none)

theorem take_finRange_succ (n : ℕ) (t : ℕ) (ht : t < n) :
    (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using ht)]
  simp

/-- What every phase of Protocol 9 leaves alone. -/
def LF (a a' : A 𝔼) : Prop := ∀ i, i = 46 ∨ i = 47 ∨ 100 ≤ i → a'.v i = a.v i

theorem LF.trans {a b c : A 𝔼} (x : LF a b) (y : LF b c) : LF a c :=
  fun i h => (y i h).trans (x i h)

include S hM in
theorem initIter_run (b : Fin D.n) {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a)
    (h45 : a.v 45 = (b : ℕ)) (h61 : a.v 61 = hA (FHI + b * D.m)) :
    RunA 𝔽 (initIter cOut) a (callK W B + 50 * W) (fun a' =>
      Inv HI FHI D O (O.init1 s b) a' ∧ a'.v 45 = (b : ℕ) ∧
      a'.v 61 = hA (FHI + ((b : ℕ) + 1) * D.m) ∧ LF a a') := by
  have hb := b.isLt
  have hc := I.c
  have hW := S.w
  have hbig := callK_big (B := B) S
  unfold initIter
  set a1 := a.setv 40 (((b : ℕ) + 1 : ℕ) : ℤ) with ha1
  refine stepA (k := callK W B + 50 * W - 1) (a' := a1) rfl
    (by rw [e_vadd, h45, hc.o]; push_cast; rfl) ?_ |>.mono (by omega) fun _ h => h
  have I1 : Inv HI FHI D O s a1 := I.keep (hc.setv (by omega) _) rfl rfl
    (fun i h => Function.update_of_ne (by omega) _ _) (fun _ _ => rfl) (fun _ _ => rfl)
  have v1 : ∀ i, i ≠ 40 → a1.v i = a.v i := fun i h => Function.update_of_ne h _ _
  refine seqA' (k1 := W * (20 + 14) + 4 * W + 20) (k2 := callK W B + 10)
    (keyLoop_run (𝔽 := 𝔽) (p := (b : ℕ) + 1) (kb := 20) (body := bodyRaw) S I1.c I1.f.b
      I1.f.e.g.n (by simp [ha1]) (by omega) (fun j => (O.kraw j).map (blk D ((b : ℕ) + 1)))
      (fun j a2 c k h50 rr => bodyRaw_run I1.f (by omega) j c k h50 rr)) ?_ (by omega)
  rintro a2 ⟨c2, k2, T2⟩
  have I2 := I1.kt c2 k2
  have h45_2 : a2.v 45 = (b : ℕ) := by rw [k2.v 45 (by omega), v1 45 (by omega)]; exact h45
  refine seqA' (k1 := 4) (k2 := callK W B + 6)
    (aset_run (𝔽 := 𝔽) c2 (base := 128) (j := 45) (src := 1) (k := b) (by omega) (by omega)
      I2.f.b.u h45_2) ?_ (by omega)
  rintro a3 rfl
  set a3 : A 𝔼 := { a2.setv 57 (hA (HI + 5 * D.n + b)) with
    h := Function.update a2.h (HI + 5 * D.n + b) (a2.v 1) } with ha3
  have v3 : ∀ i, i ≠ 57 → a3.v i = a2.v i := fun i h => Function.update_of_ne h _ _
  have c3 : Cst a3 := ⟨(v3 0 (by omega)).trans c2.z, (v3 1 (by omega)).trans c2.o,
    (v3 2 (by omega)).trans c2.f⟩
  refine seqA' (k1 := 4) (k2 := callK W B + 2)
    (aset_run (𝔽 := 𝔽) c3 (base := 130) (j := 45) (src := 0) (x := HI + 7 * D.n) (k := b)
      (by omega) (by omega) ((v3 130 (by omega)).trans I2.f.b.cf)
      ((v3 45 (by omega)).trans h45_2)) ?_ (by omega)
  rintro a4 rfl
  set a4 : A 𝔼 := { a3.setv 57 (hA (HI + 7 * D.n + b)) with
    h := Function.update a3.h (HI + 7 * D.n + b) (a3.v 0) } with ha4
  have v4 : ∀ i, i ≠ 57 → a4.v i = a2.v i := fun i h => by
    rw [show a4.v i = a3.v i from Function.update_of_ne h _ _, v3 i h]
  have c4 : Cst a4 := ⟨(v4 0 (by omega)).trans c2.z, (v4 1 (by omega)).trans c2.o,
    (v4 2 (by omega)).trans c2.f⟩
  have h4 : a4.h = Function.update (Function.update a2.h (HI + 5 * D.n + b) 1)
      (HI + 7 * D.n + b) 0 := by
    show Function.update (Function.update a2.h _ (a2.v 1)) _ (a3.v 0) = _
    rw [c2.o, c3.z]
  have lowh : ∀ x, x ≠ HI + 5 * D.n + b → x ≠ HI + 7 * D.n + b → a4.h x = a2.h x := by
    intro x p q
    rw [h4, Function.update_of_ne q, Function.update_of_ne p]
  have F4 : Fx HI FHI D O a4 := I2.f.keep c4 (fun i h => v4 i (by omega))
    (fun x hx => lowh x (by omega) (by omega)) (fun _ _ => rfl)
  set s' : Orc.PSt D := (insert b s.1, Function.update s.2 b none) with hs'
  have T4 : St HI FHI D a4 s' := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have hj := j.isLt
      rw [h4, Function.update_of_ne (by omega)]
      by_cases hjb : j = b
      · subst hjb
        rw [Function.update_self, if_pos]
        exact Finset.mem_insert_self _ _
      · have : (j : ℕ) ≠ b := fun h => hjb (Fin.ext h)
        rw [Function.update_of_ne (by omega), I2.t.u j]
        simp [hs', Finset.mem_insert, hjb]
    · have hj := j.isLt
      show OVec a4 _ _ (Function.update s.2 b none j)
      by_cases hjb : j = b
      · subst hjb
        rw [Function.update_self]
        refine Or.inl ⟨rfl, ?_⟩
        rw [h4, Function.update_self]
      rw [Function.update_of_ne hjb]
      have : (j : ℕ) ≠ b := fun h => hjb (Fin.ext h)
      have eh := lowh (HI + 7 * D.n + j) (by omega) (by omega)
      rcases I2.t.c j with ⟨e, h0⟩ | ⟨x, e, h1, hv⟩
      · exact Or.inl ⟨e, eh.trans h0⟩
      · exact Or.inr ⟨x, e, eh.trans h1, hv⟩
  have TK4 : KeyTab HI a4 (fun j => (O.kraw j).map (blk D ((b : ℕ) + 1))) :=
    T2.keepB I2.f.b (v4 120 (by omega)) (v4 121 (by omega))
      (fun x p q => lowh x (by omega) (by omega)) rfl
  refine seqA' (k1 := callK W B) (k2 := 1)
    (callOut_run (𝔽 := 𝔽) S F4 ⟨I2.z.1, I2.z.2⟩ T4 b
      (by rw [v4 40 (by omega), k2.v 40 (by omega)]; simp [ha1])
      ((v4 45 (by omega)).trans h45_2)
      (by rw [v4 61 (by omega), k2.v 61 (by omega), v1 61 (by omega)]; exact h61)
      TK4 (hM b _)) ?_ (by omega)
  rintro a5 ⟨c5, z5, F5, T5, u5⟩
  have h61_5 : a5.v 61 = hA (FHI + b * D.m) := by
    rw [u5.mf.v 61 (by omega), v4 61 (by omega), k2.v 61 (by omega), v1 61 (by omega)]; exact h61
  refine lastA (a' := a5.setv 61 (hA (FHI + ((b : ℕ) + 1) * D.m))) rfl ?_ ?_
  · rw [e_vadd, h61_5, F5.b.m4, ← hA_add]
    congr 2
    rw [show FHI + (b : ℕ) * D.m + D.m = FHI + ((b : ℕ) + 1) * D.m by ring]
  set a6 := a5.setv 61 (hA (FHI + ((b : ℕ) + 1) * D.m)) with ha6
  have v6 : ∀ i, i ≠ 61 → a6.v i = a5.v i := fun i h => Function.update_of_ne h _ _
  have c6 : Cst a6 := c5.setv (by omega) _
  refine ⟨⟨c6, z5, F5.keep c6 (fun i h => v6 i (by omega)) (fun _ _ => rfl) (fun _ _ => rfl),
    T5.keep (fun _ _ => rfl) (fun _ _ _ => rfl)⟩, ?_, by simp [ha6], fun i hi => ?_⟩
  · rw [v6 45 (by omega), u5.mf.v 45 (by omega), v4 45 (by omega)]; exact h45_2
  · rw [v6 i (by omega), u5.mf.v i (by omega), v4 i (by omega), k2.v i (by omega),
      v1 i (by omega)]

include S hM in
theorem initLoop_run {a : A 𝔼} (I : Inv HI FHI D O (∅, fun _ => none) a) :
    RunA 𝔽 (initLoop cOut) a (2 * W * callK W B + 10) (fun a' =>
      Inv HI FHI D O O.s0 a' ∧ LF a a') := by
  have hc := I.c
  have hW := S.w
  have hbig := callK_big (B := B) S
  unfold initLoop
  refine seqA' (k1 := 1) (k2 := 2 * W * callK W B + 8) (mov_run hc 61 132) ?_ (by omega)
  rintro a1 rfl
  set a1 := a.setv 61 (a.v 132) with ha1
  have c1 : Cst a1 := hc.setv (by omega) _
  have v1 : ∀ i, i ≠ 61 → a1.v i = a.v i := fun i h => Function.update_of_ne h _ _
  set J : ℕ → A 𝔼 → Prop := fun t q => Inv HI FHI D O (sInit O t) q ∧ q.v 45 = (t : ℤ) ∧
    q.v 61 = hA (FHI + t * D.m) ∧ LF a q with hJ
  refine forUp_run (k := callK W B + 50 * W) D.n J (by omega) ?_ ?_ ?_ ?_
    (K := 2 * W * callK W B + 8) ?_
  · have I2 : Inv HI FHI D O (∅, fun _ => none) (a1.setv 45 0) :=
      I.keep (c1.setv (by omega) _) rfl rfl
        (fun i h => by
          rw [show (a1.setv 45 0).v i = a1.v i from Function.update_of_ne (by omega) _ _,
            v1 i (by omega)])
        (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨I2, by simp, ?_, fun i hi => ?_⟩
    · rw [show (a1.setv 45 0).v 61 = a1.v 61 by simp [Function.update_apply]]
      have : a1.v 61 = a.v 132 := by simp [ha1]
      rw [this, I.f.b.c, Nat.zero_mul, Nat.add_zero]
    · rw [show (a1.setv 45 0).v i = a1.v i from Function.update_of_ne (by omega) _ _,
        v1 i (by omega)]
  · rintro t _ q ⟨Iq, h45, _, _⟩
    exact ⟨Iq.c, h45, Iq.f.e.g.n⟩
  · rintro t ht q ⟨Iq, h45, h61, lf⟩
    refine (initIter_run (𝔽 := 𝔽) S hM ⟨t, ht⟩ Iq h45 h61).mono le_rfl ?_
    rintro q1 ⟨I1, e45, e61, lf1⟩
    refine ⟨I1.c, e45, ?_, by simp, ?_, ?_⟩
    · have : sInit O (t + 1) = O.init1 (sInit O t) ⟨t, ht⟩ := by
        unfold sInit
        rw [take_finRange_succ D.n t ht, List.foldl_append]
        rfl
      rw [this]
      exact I1.keep (I1.c.setv (by omega) _) rfl rfl
        (fun i h => Function.update_of_ne (by omega) _ _) (fun _ _ => rfl) (fun _ _ => rfl)
    · rw [show (q1.setv 45 ((t : ℤ) + 1)).v 61 = q1.v 61 by simp [Function.update_apply]]
      exact e61
    · intro i hi
      rw [show (q1.setv 45 ((t : ℤ) + 1)).v i = q1.v i from Function.update_of_ne (by omega) _ _]
      exact (lf.trans lf1) i hi
  · rintro q ⟨Iq, _, _, lf⟩
    have : sInit O D.n = O.s0 := by
      unfold sInit Orc.s0
      rw [List.take_of_length_le (by simp)]
    exact ⟨this ▸ Iq, lf⟩
  · have h1 : D.n * (callK W B + 50 * W + 3) ≤ W * (2 * callK W B) :=
      Nat.mul_le_mul S.n (by omega)
    have : W * (2 * callK W B) = 2 * W * callK W B := by ring
    omega

/-! ## The closure -/

/-- The first instance among the first `t` at which the search succeeds. -/
noncomputable def firstF (O : Orc D hh) (c : Fin D.n → Option (Fin D.m → 𝔼))
    (Z : Finset (Fin D.n)) (t : ℕ) : Option (Fin D.n) :=
  ((List.finRange D.n).take t).find? (O.found c Z)

noncomputable def vOf (n : ℕ) (o : Option (Fin n)) : ℤ :=
  match o with
  | some a => (a : ℕ)
  | none => (n : ℤ)

theorem firstF_succ (c : Fin D.n → Option (Fin D.m → 𝔼)) (Z : Finset (Fin D.n)) (t : ℕ)
    (ht : t < D.n) : firstF O c Z (t + 1)
      = (firstF O c Z t).or (if O.found c Z ⟨t, ht⟩ then some ⟨t, ht⟩ else none) := by
  unfold firstF
  rw [take_finRange_succ D.n t ht, List.find?_append, List.find?_singleton]

structure SF (a a' : A 𝔼) : Prop where
  lf : LF a a'
  v45 : a'.v 45 = a.v 45

include S hS in
theorem searchOne_run (b : Fin D.n) {a : A 𝔼} {s : Orc.PSt D} (I : Inv HI FHI D O s a)
    {Z : Finset (Fin D.n)} (TZ : Flags HI 6 a Z) (h45 : a.v 45 = (b : ℕ))
    (o : Option (Fin D.n)) (ho : ∀ x, o = some x → (x : ℕ) < b) (h42 : a.v 42 = vOf D.n o) :
    RunA 𝔽 (searchOne cS) a (callK W B + 100 * W) (fun a' => Cst a' ∧
      Inv HI FHI D O s a' ∧ Flags HI 6 a' Z ∧ SF a a' ∧
      a'.v 42 = vOf D.n (o.or (if O.found s.2 Z b then some b else none))) := by
  have hb := b.isLt
  have hc := I.c
  have hW := S.w
  have hbig := callK_big (B := B) S
  have n107 : a.v 107 = (D.n : ℤ) := I.f.e.g.n
  unfold searchOne
  refine (ifA (k := callK W B + 100 * W - 2) (fun h => ?_) (fun h => ?_)).mono (by omega)
    fun _ h => h
  · -- already found
    rw [h42, n107] at h
    obtain ⟨x, rfl⟩ : ∃ x, o = some x := by
      cases o with
      | none => simp [vOf] at h
      | some x => exact ⟨x, rfl⟩
    exact skipA ⟨hc, I, TZ, ⟨fun _ _ => rfl, rfl⟩, h42⟩
  rw [h42, n107] at h
  have hon : o = none := by
    cases o with
    | none => rfl
    | some x =>
      have := x.isLt
      simp [vOf] at h
  subst hon
  rw [Option.none_or]
  refine seqA' (k1 := 4) (k2 := callK W B + 100 * W - 6)
    (aget_run (𝔽 := 𝔽) hc (d := 55) (base := 129) (j := 45) (by omega) (by omega) I.f.b.z h45)
    ?_ (by omega)
  rintro a1 ha1
  have f1 : BodyF a a1 := by
    subst ha1
    exact ((BodyF.rfl' a).setv (by omega) (by omega) _).setv (by omega) (by omega) _
  have e55 : a1.v 55 = a.h (HI + 6 * D.n + b) := by subst ha1; simp
  have c1 := f1.cst hc
  have I1 : Inv HI FHI D O s a1 := I.keep c1 f1.s f1.fs (fun i h => f1.v i (by omega))
    (fun _ _ => by rw [f1.h]) (fun _ _ => by rw [f1.fh])
  have TZ1 : Flags HI 6 a1 Z := fun j => by rw [f1.h]; exact TZ j
  have h45_1 : a1.v 45 = (b : ℕ) := (f1.v 45 (by omega)).trans h45
  have h42_1 : a1.v 42 = (D.n : ℤ) := by rw [f1.v 42 (by omega)]; exact h42
  have lf1 : SF a a1 := ⟨fun i hi => f1.v i (by omega), f1.v 45 (by omega)⟩
  refine (ifA (k := callK W B + 100 * W - 8) (fun h => ?_) (fun h => ?_)).mono (by omega)
    fun _ h => h
  · -- `b ∈ Z`
    rw [c1.z, e55] at h
    have hm : b ∈ Z := by
      by_contra hm
      rw [TZ b, if_neg hm] at h
      omega
    have : O.found s.2 Z b = false := by simp [Orc.found, hm]
    rw [this]
    exact skipA ⟨c1, c1, I1, TZ1, lf1, h42_1⟩
  rw [c1.z, e55] at h
  have hm : b ∉ Z := by
    intro hm
    rw [TZ b, if_pos hm] at h
    omega
  set a2 := a1.setv 40 (((b : ℕ) + 1 : ℕ) : ℤ) with ha2
  refine stepA (k := callK W B + 100 * W - 9) (a' := a2) rfl
    (by rw [e_vadd, h45_1, c1.o]; push_cast; rfl) ?_ |>.mono (by omega)
      fun _ h => ⟨h.1, h⟩
  have I2 : Inv HI FHI D O s a2 := I1.keep (c1.setv (by omega) _) rfl rfl
    (fun i h => Function.update_of_ne (by omega) _ _) (fun _ _ => rfl) (fun _ _ => rfl)
  have v2 : ∀ i, i ≠ 40 → a2.v i = a1.v i := fun i h => Function.update_of_ne h _ _
  refine seqA' (k1 := W * (20 + 14) + 4 * W + 20) (k2 := callK W B + 40 * W - 20)
    (keyLoop_run (𝔽 := 𝔽) (p := (b : ℕ) + 1) (kb := 20) (body := bodySearch) S I2.c I2.f.b
      I2.f.e.g.n (by simp [ha2]) (by omega) (O.sKeys b s.2)
      (fun j a3 c k h50 rr => bodySearch_run I2.f I2.t j c k h50 rr)) ?_ (by omega)
  rintro a3 ⟨c3, k3, TK3⟩
  have I3 := I2.kt c3 k3
  have TZ3 : Flags HI 6 a3 Z := flags_kt (a := a2) TZ1 k3
  refine seqA' (k1 := W * 19 + 3) (k2 := callK W B + 5)
    (zbLoop_run (𝔽 := 𝔽) S I3.f TZ3) ?_ (by omega)
  rintro a4 ⟨c4, k4, ZT4, h4⟩
  have I4 := I3.kt c4 k4
  have TZ4 : Flags HI 6 a4 Z := flags_kt TZ3 k4
  have TK4 : KeyTab HI a4 (O.sKeys b s.2) :=
    TK3.keepB I3.f.b (k4.v 120 (by omega)) (k4.v 121 (by omega))
      (fun x p q => h4 x (by omega)) k4.fh
  set a5 := a4.setv 43 1 with ha5
  refine stepA (k := callK W B + 4) (a' := a5) rfl (e_vconst a4 43 1) ?_
  have I5 : Inv HI FHI D O s a5 := I4.keep (c4.setv (by omega) _) rfl rfl
    (fun i h => Function.update_of_ne (by omega) _ _) (fun _ _ => rfl) (fun _ _ => rfl)
  have v5 : ∀ i, i ≠ 43 → a5.v i = a4.v i := fun i h => Function.update_of_ne h _ _
  have ZT5 : ZTab HI a5 (Z \ O.bad) := by
    unfold ZTab at *
    rw [v5 122 (by omega)]; exact ZT4
  have TK5 : KeyTab HI a5 (O.sKeys b s.2) :=
    TK4.keepB I4.f.b (v5 120 (by omega)) (v5 121 (by omega)) (fun _ _ _ => rfl) rfl
  have h40_5 : a5.v 40 = (((b : ℕ) + 1 : ℕ) : ℤ) := by
    rw [v5 40 (by omega), k4.v 40 (by omega), k3.v 40 (by omega)]; simp [ha2]
  have chain : ∀ i, i = 42 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ 100 ≤ i → a5.v i = a1.v i := by
    intro i hi
    rw [v5 i (by omega), k4.v i (by omega), k3.v i (by omega), v2 i (by omega)]
  refine seqA' (k1 := callK W B) (k2 := 4)
    (callFlag_run (𝔽 := 𝔽) S I5.f I5.z I5.t (i := (b : ℕ) + 1) (by omega) h40_5 TK5 ZT5
      (b := 1) (by simp [ha5]) (res := O.srchM b (Z \ O.bad) (O.sKeys b s.2) true)
      (by simpa using hS b (Z \ O.bad) (O.sKeys b s.2) true)) ?_ le_rfl
  rintro a6 ⟨c6, z6, F6, T6, e41, v6, h6, fh6⟩
  have I6 : Inv HI FHI D O s a6 := ⟨c6, z6, F6, T6⟩
  have TZ6 : Flags HI 6 a6 Z := fun j => by
    rw [h6]
    exact TZ4 j
  have lf6 : SF a a6 := by
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [v6 i (by omega), chain i (by omega)]; exact lf1.lf i hi
    · rw [v6 45 (by omega), chain 45 (by omega)]; exact lf1.v45
  have hfound : O.found s.2 Z b = (O.srchM b (Z \ O.bad) (O.sKeys b s.2) true).isSome := by
    simp [Orc.found, hm]
  rw [hfound]
  refine ifA (k := 2) (fun h => ?_) (fun h => ?_)
  · rw [c6.z, e41] at h
    have hsome : (O.srchM b (Z \ O.bad) (O.sKeys b s.2) true).isSome = true := by
      by_contra hn
      simp [otag, hn] at h
    refine (mov_run c6 42 45).mono (by omega) ?_
    rintro a7 rfl
    have c7 : Cst (a6.setv 42 (a6.v 45)) := c6.setv (by omega) _
    have v7 : ∀ i, i ≠ 42 → (a6.setv 42 (a6.v 45)).v i = a6.v i :=
      fun i h => Function.update_of_ne h _ _
    refine ⟨c7, c7, I6.keep c7 rfl rfl (fun i h => v7 i (by omega)) (fun _ _ => rfl)
      (fun _ _ => rfl), TZ6, ⟨fun i hi => by rw [v7 i (by omega)]; exact lf6.lf i hi,
      by rw [v7 45 (by omega)]; exact lf6.v45⟩, ?_⟩
    rw [if_pos hsome]
    have : (a6.setv 42 (a6.v 45)).v 42 = a6.v 45 := by simp
    rw [this, lf6.v45, h45]
    rfl
  · rw [c6.z, e41] at h
    have hsome : (O.srchM b (Z \ O.bad) (O.sKeys b s.2) true).isSome = false := by
      by_contra hn
      simp [otag, Bool.not_eq_false _ ▸ hn] at h
    refine skipA ⟨c6, c6, c6, I6, TZ6, lf6, ?_⟩
    rw [hsome]
    show a6.v 42 = (D.n : ℤ)
    rw [v6 42 (by omega), chain 42 (by omega)]; exact h42_1

end Oracles

end Loops

end RoundOptVSS.Supplement.DevLC
end


