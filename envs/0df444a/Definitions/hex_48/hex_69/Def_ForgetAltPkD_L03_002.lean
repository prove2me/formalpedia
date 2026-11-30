-- Prove2me | Definitions.hex_48.hex_69.Def_ForgetAltPkD_L03_002
-- name    : ForgetAltPkD_L03_002
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:45:08.631209+00:00
-- url     : https://prove2.me/theorems/4869ca83-4ddc-58f9-bcb5-6a03aa3d65b6
-- title:
--   Forgetting Alternation packaged proof, part 03_002
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkD_L03_002` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_70.hex_5c.Def_ForgetAltPkD_L02_001
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length) (hER : M_extRep) (hx : x.Valid)
  (hp22 : P[22]? = some findB) (hp23 : P[23]? = some pushB) (hp24 : P[24]? = some notifyB)
  (hp27 : P[27]? = some mergeB) (hp28 : P[28]? = some handleB) (μ0 : ℕ → ℤ)
theorem cv_one {s : St x} {v : ℕ} (hA : s.A (ev x v) ≠ ⊤)
    (hD : s.D (ACD.ubeta s (ev x v)) (ev x v) = ⊤) : cv x s v = 1 := by
  unfold cv; simp [hA, hD]
include hm hER hx hp22 hp23 hp24 hp27 hp28 in
theorem walkR_step {d : ℕ} (hd : d + 3 ≤ c.lim.depth) (σ : State) (s : St x)
    (hinv : Inv x c μ0 σ s) (h22 : σ.mem 22 = 1) {a b xi yi w : ℕ}
    (hwalk : s.walk = some (ev x a, ev x b, w)) (hab : ev x a ≠ ev x b)
    (hx1 : (ACD.ord s (ev x a) (ev x b)).1 = ev x xi) (hy1 : (ACD.ord s (ev x a) (ev x b)).2 = ev x yi)
    (hxiN : xi < NN x) (hyiN : yi < NN x) (hxy : xi ≠ yi) (htx : s.top (ev x xi) = ev x xi)
    (hty : s.top (ev x yi) = ev x yi) (hwM : w ≤ mpv x) (hcM : s.cur ≤ mpv x) (h25 : σ.mem 25 = w)
    (h3 : σ.loc 3 = w) (h4 : σ.loc 4 = xi) (h5 : σ.loc 5 = yi) (hnb : ¬ ACD.bad s (ev x xi) w) :
    Ends c.lim P d walkR σ (1400 + 60 * UU x + 2000 * dg c.m μ0 xi)
      (IPost c μ0 s (6000 + 6000 * dg c.m μ0 xi)) := by
  have hU : UU x = Nat.log 2 (NN x) + 1 := rfl
  have hN := bnd_NN (c := c) hm
  have hMp := bnd_mp (c := c) hm
  have hNN : (NN x : ℤ) = 2 * (n0 x : ℤ) + 1 := by simp [NN]
  obtain ⟨hσ, hrep, hw, hci⟩ := hinv
  have hst1 := hrep.st1
  obtain ⟨rt0, dp0, hu0⟩ := hrep.uf
  refine walkR_gen c P hm hp22 μ0 (by omega) σ s hσ hrep hxiN hwM h3 h4 (by omega)
    (fun hb => absurd hb hnb) (fun σ' hσ' hmem h3' h4' h5' h7 h8 h9 h10 hA hD hpx hkw => ?_)
  rcases σ' with ⟨l', m'⟩
  simp only at hmem h3' h4' h5' h7 h8 h9 h10
  subst hmem
  have hl9 := h9 rt0 dp0 hu0
  set k := (s.A (ev x xi)).toNat with hk
  set ub := ACD.ubeta s (ev x xi) with hub
  set pi := extIdx (s.par (ev x xi)) with hpi
  set pt := extIdx (s.top (s.par (ev x xi))) with hpt
  have hptN : pt < NN x := extIdx_lt _
  have hevpt : ev x pt = s.top (s.par (ev x xi)) := eV_extIdx _
  have hxpt : xi ≠ pt := by
    intro h; apply hpx; rw [← hevpt, ← h]
  have hpc := pc_le ub
  have hwk : ((w - k : ℕ) : ℤ) = (w : ℤ) - k := Nat.cast_sub hkw
  obtain ⟨t0, ht0, hcap⟩ := CI_cap hER hx hst1 hci
  have hcv := CV_single (x := x) s (dg c.m μ0) hxiN
  rw [cv_one hA hD] at hcv
  unfold walkRest
  refine X_wrD (pc ub) xi (((w - k : ℕ) : ℤ) + 1) hpc hσ' rfl (by decide) (by decide)
    (by simp [h8]) (by simp [h4']) (by omega) (by simp [h3', h7, hwk]) (by positivity) (by omega)
    (by omega) (fun hσ1 => ?_)
  have hrepD := hrep.setD ub hxiN (d := w - k) (by omega)
  obtain ⟨rt, dp, hu⟩ := hrepD.uf
  set μ1 := Function.update σ.mem (cell c.m (16 + pc ub) xi) (((w - k : ℕ) : ℤ) + 1) with hμ1
  have hμ1a : ∀ j, ar c.m μ1 20 j = ar c.m σ.mem 20 j ∧ ar c.m μ1 21 j = ar c.m σ.mem 21 j ∧
      ar c.m μ1 22 j = ar c.m σ.mem 22 j := fun j =>
    ⟨ar_upd_ne' (by omega) (by norm_num) (by omega) _ _ _,
     ar_upd_ne' (by omega) (by norm_num) (by omega) _ _ _,
     ar_upd_ne' (by omega) (by norm_num) (by omega) _ _ _⟩
  refine X_seq (30 * Nat.log 2 (NN x) + 40) (by omega) ?_
  refine SpecP.call (find_ok c P hm (u := xi) hxiN s.top) hp22 (by omega) (by omega)
    (safeL hσ1 _ rfl) (by simp [h4']) (by intro z hz; simp at hz; subst hz; constructor <;> omega)
    hσ1.std ⟨rt, dp, hu⟩ (fun μ' r hstd' hr0 hrB hpost => ?_) (by simp [Expr.cost, V, C] <;> omega)
  obtain ⟨rfl, hr⟩ := hpost
  have hσ2 := hσ1.upd 11 hr0 hrB hstd'
  have hrx := hr rt dp hu
  have hroots : ∀ rt' dp', UFI x c.m μ1 s.top rt' dp' → rt' xi = rt xi ∧ rt' pt = rt0 pi := by
    intro rt' dp' hu'
    refine ⟨by have := hr rt' dp' hu'; omega, ?_⟩
    have hu'' := hu'.congr (μ' := σ.mem) (fun j => (hμ1a j).1.symm) (fun j => (hμ1a j).2.1.symm)
      (fun j => (hμ1a j).2.2.symm)
    have h1 := h9 rt' dp' hu''
    have h2 := hu'.ctop_rt pi (extIdx_lt _)
    have e : ev x pi = s.par (ev x xi) := eV_extIdx _
    rw [e] at h2
    rw [h2]; omega
  have hpt' : s.top (ev x pt) = ev x pt := by rw [hevpt]; exact hu.top_top _
  refine X_seq 420 (by omega) ?_
  refine SpecP.call (merge_ok c P hm μ0
      { s with D := fun θ' u => if θ' = ub ∧ u = ev x xi then ((w - k : ℕ) : ℕ∞) else s.D θ' u } (xi := xi) (p := pt) (rx := rt xi) (rp := rt0 pi) hxiN hptN
      htx hpt' hxpt) hp27 (by omega) (by omega) (safeL hσ2 _ rfl) (by simp [hrx, hl9, h10])
    (by
      intro z hz; simp at hz
      have := hu.rt_lt xi hxiN; have := hu0.rt_lt pi (extIdx_lt _)
      rcases hz with h' | h' | h' <;> rw [h'] <;> constructor <;> push_cast <;> omega)
    hσ2.std ⟨hrepD, hroots⟩ (fun μ' r' hstd'' hr0' hrB' hpost => ?_) (by simp [Expr.cost, V, C])
  obtain ⟨hrep3, hh3⟩ := hpost
  have hσ3 := hσ2.upd 12 hr0' hrB' hstd''
  have hrepC : Rep x c μ0 μ' (ACD.contract s (ev x xi) (ev x yi) w) := by
    refine hrep3.congrSt rfl rfl rfl ?_ rfl rfl rfl
    funext u
    simp only [ACD.contract]
    rw [hevpt]
  refine X_sth (pt : ℤ) (by norm_num) (by norm_num) hσ3 rfl (by decide) (by simp [h10])
    (by positivity) (by omega) (by omega) (fun hσ4 => ?_)
  refine X_sth (yi : ℤ) (by norm_num) (by norm_num) hσ4 rfl (by decide) (by simp [h5', h5])
    (by positivity) (by omega) (by omega) (fun hσ5 => ?_)
  have hrep5 := (hrepC.hdr (a := 23) (by norm_num) (by norm_num) (pt : ℤ)).hdr (a := 24)
    (by norm_num) (by norm_num) (yi : ℤ)
  have hhdr : ∀ a' < 200, a' ≠ 23 → a' ≠ 24 →
      Function.update (Function.update μ' 23 (pt : ℤ)) 24 (yi : ℤ) a' = σ.mem a' := by
    intro a' ha' h23 h24
    rw [Function.update_of_ne h24, Function.update_of_ne h23, hh3 a' ha']; exact hdr_cell ha' _ _
  have hdv : (ACD.contract s (ev x xi) (ev x yi) w).D ub (ev x xi) = ((w - k : ℕ) : ℕ∞) := by
    simp [ACD.contract, hub, hk]
  have hcall := notify_ok c P hm hER hx hp23 hp28 μ0 (ACD.contract s (ev x xi) (ev x yi) w) hxiN hdv
    (by omega) hcM
  refine SpecP.call hcall hp24 (by omega) (by omega) (safeL hσ5 _ rfl)
    (by simp [h4', h8, h3', h7, hwk]) ?_ hσ5.std
    ⟨hrep5, t0, (hhdr 20 (by norm_num) (by norm_num) (by norm_num)).trans ht0, by omega⟩
    (fun μ'' r'' hstd3 hr0'' hrB'' hpost => ?_) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, V, C, subE]; omega)
  · intro z hz; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
    rcases hz with h' | h' | h' <;> rw [h'] <;> constructor <;> push_cast <;> omega
  obtain ⟨hrep6, hc6, hh6⟩ := hpost
  simp only at hc6
  rw [hhdr 20 (by norm_num) (by norm_num) (by norm_num)] at hc6
  have hm6 : ∀ a' < 200, a' ≠ 20 → μ'' a' = Function.update (Function.update μ' 23 (pt : ℤ)) 24 (yi : ℤ) a' :=
    fun a' ha' h20 => hh6 a' ha' h20
  have hst := ACD.Step.walkStep (G := G0 x) (M := M0 x) (mp := mpv x) s _ _ w hwalk hab
    (by rw [hx1]; exact hnb)
  rw [hx1, hy1] at hst
  have hnew := inner_walk hER hx hst1 s (ev x yi) w hxiN hA hD (by rw [hwalk]; simp)
  refine ⟨_, hst, ⟨hσ5.upd 12 hr0'' hrB'' hstd3, hrep6, Or.inr ⟨?_, hcM, pt, yi, w, hptN, hyiN, hwM,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, hnew.1⟩
  · show μ'' 22 = 1
    rw [hm6 22 (by norm_num) (by norm_num), hhdr 22 (by norm_num) (by norm_num) (by norm_num), h22]
  · show some (s.top (s.par (ev x xi)), ev x yi, w) = some (ev x pt, ev x yi, w)
    rw [hevpt]
  · show μ'' 23 = pt
    rw [hm6 23 (by norm_num) (by norm_num)]; simp
  · show μ'' 24 = yi
    rw [hm6 24 (by norm_num) (by norm_num)]; simp
  · show μ'' 25 = w
    rw [hm6 25 (by norm_num) (by norm_num), hhdr 25 (by norm_num) (by norm_num) (by norm_num), h25]
  · show (if s.top (ev x pt) = ev x xi then s.top (s.par (ev x xi)) else s.top (ev x pt)) = ev x pt
    rw [hpt', if_neg (by rw [hevpt]; exact hpx)]
  · show (if s.top (ev x yi) = ev x xi then s.top (s.par (ev x xi)) else s.top (ev x yi)) = ev x yi
    rw [hty, if_neg (fun h => hxy (eV_inj hxiN hyiN h.symm))]
  · refine CI_of hci (hstd3.1 20).1 ?_
    have := hnew.2
    push_cast; omega
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem code_lt {d d' : ℕ∞} (h : d ≠ ⊤) (h' : d' ≠ ⊤) : enatCode d < enatCode d' ↔ d < d' := by
  obtain ⟨p, rfl⟩ := ENat.ne_top_iff_exists.mp h
  obtain ⟨q, rfl⟩ := ENat.ne_top_iff_exists.mp h'
  rw [enatCode_nat, enatCode_nat, Nat.cast_lt]; omega
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length) (μ0 : ℕ → ℤ)
include hm in
theorem walkB_end {d : ℕ} (σ : State) (s : St x) (hinv : Inv x c μ0 σ s) {a w : ℕ}
    (haN : a < NN x) (hwalk : s.walk = some (ev x a, ev x a, w)) (h23 : σ.mem 23 = a)
    (h24 : σ.mem 24 = a) (h25 : σ.mem 25 = w) (hwM : w ≤ mpv x) :
    Ends c.lim P d walkB σ 300 (IPost c μ0 s 2000) := by
  obtain ⟨hσ, hrep, hw, hci⟩ := hinv
  have hN := bnd_NN (c := c) hm
  have hMp := bnd_mp (c := c) hm
  unfold walkB
  refine X_set (a : ℤ) hσ rfl (by decide) (by simp [h23]) (by positivity) (by omega) (by norm_num)
    (fun hσ1 => ?_)
  refine X_set (a : ℤ) hσ1 rfl (by decide) (by simp [h24]) (by positivity) (by omega) (by norm_num)
    (fun hσ2 => ?_)
  refine X_set (w : ℤ) hσ2 rfl (by decide) (by simp [h25]) (by positivity) (by omega) (by norm_num)
    (fun hσ3 => ?_)
  refine X_ite hσ3 rfl (by decide) (by norm_num) (fun _ => ?_)
    (fun hc => absurd (show (V 1).val _ = (V 2).val _ by simp) hc)
  refine X_sth1 0 (by norm_num) (by norm_num) hσ3 rfl (by simp [C, Expr.cost]) (by simp) le_rfl
    c.B_nonneg (fun hσ' => ?_)
  refine ⟨_, ACD.Step.walkEnd s _ w hwalk, ⟨hσ',
    (hrep.hdr (a := 22) (by norm_num) (by norm_num) 0).congrSt rfl rfl rfl rfl rfl rfl rfl,
    Or.inl ⟨by simp, rfl⟩, CI_of hci (hσ'.mem 20).1 (by simp; exact le_rfl)⟩,
    inner_end _ s (by rw [hwalk]; simp)⟩
include hm in
theorem walkB_gen {d : ℕ} (σ : State) (s : St x) (hσ : Ok c σ) (hrep : Rep x c μ0 σ.mem s)
    {a b w : ℕ} (haN : a < NN x) (hbN : b < NN x) (h23 : σ.mem 23 = a) (h24 : σ.mem 24 = b)
    (h25 : σ.mem 25 = w) (hwM : w ≤ mpv x) (hab : a ≠ b) {T : ℕ} (hT : 600 ≤ T)
    {Q : State → Prop}
    (K : ∀ (σ' : State) (xi yi : ℕ), Ok c σ' → σ'.mem = σ.mem → σ'.loc 3 = w → σ'.loc 4 = xi →
      σ'.loc 5 = yi → (ACD.ord s (ev x a) (ev x b)).1 = ev x xi →
      (ACD.ord s (ev x a) (ev x b)).2 = ev x yi → (xi = a ∧ yi = b ∨ xi = b ∧ yi = a) →
      Ends c.lim P d walkR σ' (T - 550) Q) :
    Ends c.lim P d walkB σ T Q := by
  have hN := bnd_NN (c := c) hm
  have hMp := bnd_mp (c := c) hm
  have hca := hrep.aa a haN
  have hcb := hrep.aa b hbN
  have hc0a := enatCode_nonneg (s.A (ev x a))
  have hc0b := enatCode_nonneg (s.A (ev x b))
  unfold walkB
  refine X_set (a : ℤ) hσ rfl (by decide) (by simp [h23]) (by positivity) (by omega) (by omega)
    (fun hσ1 => ?_)
  refine X_set (b : ℤ) hσ1 rfl (by decide) (by simp [h24]) (by positivity) (by omega) (by omega)
    (fun hσ2 => ?_)
  refine X_set (w : ℤ) hσ2 rfl (by decide) (by simp [h25]) (by positivity) (by omega) (by omega)
    (fun hσ3 => ?_)
  refine X_ite hσ3 rfl (by decide) (by omega)
    (fun hc => by exfalso; have h' : (V 1).val _ = (V 2).val _ := hc; simp at h'; omega)
    (fun _ => ?_)
  refine X_set (enatCode (s.A (ev x a))) hσ3 rfl (by decide)
    (by rw [vrd hσ3.2 19 (i := a) (by simp)]; exact hca.1) hc0a (by omega) (by omega)
    (fun hσ4 => ?_)
  refine X_set (enatCode (s.A (ev x b))) hσ4 rfl (by decide)
    (by rw [vrd hσ4.2 19 (i := b) (by simp)]; exact hcb.1) hc0b (by omega) (by omega)
    (fun hσ5 => ?_)
  have hXY : ¬ s.A (ev x a) < s.A (ev x b) →
      Ends c.lim P d walkXY ⟨Function.update (Function.update (Function.update (Function.update
        (Function.update σ.loc 1 a) 2 b) 3 w) 6 (enatCode (s.A (ev x a)))) 7
        (enatCode (s.A (ev x b))), σ.mem⟩ (T - 450) Q := by
    intro hlt
    have hord : ACD.ord s (ev x a) (ev x b) = (ev x a, ev x b) := by
      unfold ACD.ord; rw [if_neg hlt]
    unfold walkXY
    refine X_set (a : ℤ) hσ5 rfl (by decide) (by simp) (by positivity) (by omega) (by omega)
      (fun hσ6 => ?_)
    refine X_set (b : ℤ) hσ6 rfl (by decide) (by simp) (by positivity) (by omega) (by omega)
      (fun hσ7 => ?_)
    exact Ends.mono' (K _ a b hσ7 rfl (by simp) (by simp) (by simp) (by rw [hord]) (by rw [hord])
      (Or.inl ⟨rfl, rfl⟩)) (by omega) (fun _ h => h)
  have hYX : s.A (ev x a) < s.A (ev x b) →
      Ends c.lim P d walkYX ⟨Function.update (Function.update (Function.update (Function.update
        (Function.update σ.loc 1 a) 2 b) 3 w) 6 (enatCode (s.A (ev x a)))) 7
        (enatCode (s.A (ev x b))), σ.mem⟩ (T - 450) Q := by
    intro hlt
    have hord : ACD.ord s (ev x a) (ev x b) = (ev x b, ev x a) := by
      unfold ACD.ord; rw [if_pos hlt]
    unfold walkYX
    refine X_set (b : ℤ) hσ5 rfl (by decide) (by simp) (by positivity) (by omega) (by omega)
      (fun hσ6 => ?_)
    refine X_set (a : ℤ) hσ6 rfl (by decide) (by simp) (by positivity) (by omega) (by omega)
      (fun hσ7 => ?_)
    exact Ends.mono' (K _ b a hσ7 rfl (by simp) (by simp) (by simp) (by rw [hord]) (by rw [hord])
      (Or.inr ⟨rfl, rfl⟩)) (by omega) (fun _ h => h)
  refine X_ite hσ5 rfl (by decide) (by omega) (fun hc => ?_) (fun hc => ?_)
  · have hA : s.A (ev x a) = ⊤ := enatCode_eq_zero.mp
      (by have h' : (V 6).val _ = (C 0).val _ := hc; simpa using h')
    exact Ends.mono' (hXY (by rw [hA]; exact not_top_lt)) (by omega) (fun _ h => h)
  have hA : s.A (ev x a) ≠ ⊤ := fun h => hc (by
    show (V 6).val _ = (C 0).val _; simp [enatCode_eq_zero.mpr h])
  refine X_ite hσ5 rfl (by decide) (by omega) (fun hc' => ?_) (fun hc' => ?_)
  · have hB : s.A (ev x b) = ⊤ := enatCode_eq_zero.mp
      (by have h' : (V 7).val _ = (C 0).val _ := hc'; simpa using h')
    exact Ends.mono' (hYX (by rw [hB]; exact lt_top_iff_ne_top.mpr hA)) (by omega) (fun _ h => h)
  have hB : s.A (ev x b) ≠ ⊤ := fun h => hc' (by
    show (V 7).val _ = (C 0).val _; simp [enatCode_eq_zero.mpr h])
  refine X_ite hσ5 rfl (by decide) (by omega) (fun hc'' => ?_) (fun hc'' => ?_)
  · have : enatCode (s.A (ev x a)) < enatCode (s.A (ev x b)) := by
      have h' : (V 6).val _ < (V 7).val _ := hc''; simpa using h'
    exact Ends.mono' (hYX ((code_lt hA hB).mp this)) (by omega) (fun _ h => h)
  · have : ¬ enatCode (s.A (ev x a)) < enatCode (s.A (ev x b)) := by
      intro h; apply hc''; show (V 6).val _ < (V 7).val _; simpa using h
    exact Ends.mono' (hXY (fun h => this ((code_lt hA hB).mpr h))) (by omega) (fun _ h => h)
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length) (hER : M_extRep) (hx : x.Valid)
  (hp22 : P[22]? = some findB) (hp23 : P[23]? = some pushB) (hp24 : P[24]? = some notifyB)
  (hp27 : P[27]? = some mergeB) (hp28 : P[28]? = some handleB) (μ0 : ℕ → ℤ)
theorem Inv.mem {σ σ' : State} {s : St x} (h : Inv x c μ0 σ s) (hσ' : Ok c σ')
    (hm : σ'.mem = σ.mem) : Inv x c μ0 σ' s := by
  obtain ⟨-, h2, h3, h4⟩ := h
  exact ⟨hσ', hm ▸ h2, hm ▸ h3, hm ▸ h4⟩
include hm hER hx hp22 hp23 hp24 hp27 hp28 in
theorem iter_ok {d : ℕ} (hd : d + 3 ≤ c.lim.depth) (σ : State) (s : St x) (hinv : Inv x c μ0 σ s)
    (hcond : σ.mem 21 < (mpv x : ℤ) + 1 + σ.mem 22) :
    ∃ t D, Ends c.lim P d iterB σ t (IPost c μ0 s D) ∧ t + 100 ≤ UU x * D := by
  have hinv' := hinv
  obtain ⟨hσ, hrep, hw, hci⟩ := hinv
  have hcur := hrep.cur
  have hU1 : 1 ≤ UU x := by simp [UU]
  rcases hw with ⟨h22, hwn⟩ | ⟨h22, hcM, a, b, w, haN, hbN, hwM, hwalk, h23, h24, h25, hta, htb⟩
  · have hc : s.cur ≤ mpv x := by omega
    have key : ∀ T D, Ends c.lim P d popB σ T (IPost c μ0 s D) →
        Ends c.lim P d iterB σ (T + 50) (IPost c μ0 s D) := by
      intro T D h; unfold iterB
      exact X_ite hσ rfl (by decide) (by omega) (fun _ => by rw [Nat.add_sub_cancel]; exact h)
        (fun hc => absurd (show (hdE 22).val σ = (C 0).val σ by simp [h22]) hc)
    by_cases h0 : ar c.m σ.mem 23 s.cur = 0
    · exact ⟨350, 2000, key _ _ (pop_adv c P hm μ0 σ s hinv' h22 hc h0), by omega⟩
    obtain ⟨t, ht⟩ : ∃ t : ℕ, ar c.m σ.mem 23 s.cur = (t : ℤ) + 1 := by
      have h0' := (hσ.mem (cell c.m 23 s.cur)).1
      change 0 ≤ ar c.m σ.mem 23 s.cur at h0'
      exact ⟨(ar c.m σ.mem 23 s.cur).toNat - 1, by omega⟩
    by_cases hk : ar c.m σ.mem 24 t = 0
    · by_cases hA : ar c.m σ.mem 19 (ar c.m σ.mem 25 t).toNat = 0
      · refine ⟨_, _, key _ _ (pop_new c P hm hER hx hp23 hp24 hp28 μ0 (by omega) σ s hinv' h22 hc ht
          hk hA), ?_⟩
        nlinarith [Nat.zero_le (dg c.m μ0 (ar c.m σ.mem 25 t).toNat)]
      · exact ⟨_, _, key _ _ (pop_old c P hm μ0 σ s hinv' h22 hc ht hk hA), by omega⟩
    · exact ⟨_, _, key _ _ (pop_edge c P hm μ0 hp22 (by omega) σ s hinv' h22 hc ht hk), by omega⟩
  · have keyW : ∀ T D, Ends c.lim P d walkB σ T (IPost c μ0 s D) →
        Ends c.lim P d iterB σ (T + 50) (IPost c μ0 s D) := by
      intro T D h; unfold iterB
      exact X_ite hσ rfl (by decide) (by omega)
        (fun hc => by exfalso; have h' : (hdE 22).val σ = (C 0).val σ := hc; simp [h22] at h')
        (fun _ => by rw [Nat.add_sub_cancel]; exact h)
    by_cases hab : a = b
    · subst hab
      exact ⟨350, 2000, keyW _ _ (walkB_end c P hm μ0 σ s hinv' haN hwalk h23 h24 h25 hwM), by omega⟩
    have hab' : ev x a ≠ ev x b := fun h => hab (eV_inj haN hbN h)
    by_cases hb : ACD.bad s (ACD.ord s (ev x a) (ev x b)).1 w
    · refine ⟨_, 2000, keyW (1150 + 30 * UU x) _ (walkB_gen c P hm μ0 σ s hσ hrep haN hbN h23 h24 h25 hwM hab
        (by omega) (fun σ' xi yi hσ' hmem h3 h4 h5 hx1 hy1 hxy => ?_)), by omega⟩
      have hxiN : xi < NN x := by rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
      exact Ends.mono' (walkR_abort c P hm hp22 μ0 (by omega) σ' s (hinv'.mem c μ0 hσ' hmem) hwalk
        hab' hx1 hxiN hwM h3 h4 (by rw [← hx1]; exact hb)) (by omega) (fun _ h => h)
    · refine ⟨_, _, keyW (1950 + 60 * UU x + 2000 * dg c.m μ0 (extIdx (ACD.ord s (ev x a) (ev x b)).1))
        (6000 + 6000 * dg c.m μ0 (extIdx (ACD.ord s (ev x a) (ev x b)).1))
        (walkB_gen c P hm μ0 σ s hσ hrep haN hbN h23 h24 h25 hwM hab
        (by omega) (fun σ' xi yi hσ' hmem h3 h4 h5 hx1 hy1 hxy => ?_)), ?_⟩
      · have hxiN : xi < NN x := by rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
        have hyiN : yi < NN x := by rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
        have hxe : extIdx (ACD.ord s (ev x a) (ev x b)).1 = xi := by
          rw [hx1]; exact extIdx_eV hxiN
        have htx : s.top (ev x xi) = ev x xi := by
          rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
        have hty : s.top (ev x yi) = ev x yi := by
          rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
        have hxy' : xi ≠ yi := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        rw [hxe]
        exact Ends.mono' (walkR_step c P hm hER hx hp22 hp23 hp24 hp27 hp28 μ0 (by omega) σ' s
          (hinv'.mem c μ0 hσ' hmem) (by rw [hmem]; exact h22) hwalk hab' hx1 hy1 hxiN hyiN hxy' htx
          hty hwM hcM (by rw [hmem]; exact h25) h3 h4 h5 (by rw [← hx1]; exact hb))
          (by omega) (fun _ h => h)
      · nlinarith [Nat.zero_le (dg c.m μ0 (extIdx (ACD.ord s (ev x a) (ev x b)).1))]
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem ar_upd_c {m r r' i j : ℕ} (h : r < 64 ∧ r' < 64) (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ (cell m r i) v) r' j = if r' = r ∧ j = i then v else ar m μ r' j :=
  ar_upd h.1 h.2 μ v
def F1 (m : ℕ) (μ : ℕ → ℤ) (j : ℕ) : Prop :=
  ∀ i < j, ar m μ 19 i = 0 ∧ ar m μ 16 i = 0 ∧ ar m μ 17 i = 0 ∧ ar m μ 18 i = i ∧
    ar m μ 20 i = 0 ∧ ar m μ 21 i = 1 ∧ ar m μ 22 i = i
def F2 (m : ℕ) (μ : ℕ → ℤ) (j : ℕ) : Prop := ∀ b < j, ar m μ 23 b = 0
def F3 (m : ℕ) (μ : ℕ → ℤ) (j : ℕ) : Prop := ∀ e < j, ar m μ 29 e = 0
def F4 (m : ℕ) (μ : ℕ → ℤ) (j : ℕ) : Prop := ∀ k ≤ j, ar m μ 30 k = pc (parityOf k)
theorem F1_upd {m : ℕ} {μ : ℕ → ℤ} {j r i : ℕ} {v : ℤ} (hr : r < 64) (h16 : r < 16 ∨ 22 < r)
    (h : F1 m μ j) : F1 m (Function.update μ (cell m r i) v) j := by
  have e : ∀ r', 16 ≤ r' → r' ≤ 22 → ar m (Function.update μ (cell m r i) v) r' = ar m μ r' :=
    fun r' h1 h2 => arf_ne hr (by omega) (by omega) μ v
  intro i' hi'
  rw [e 19 (by norm_num) (by norm_num), e 16 (by norm_num) (by norm_num), e 17 (by norm_num) (by norm_num),
    e 18 (by norm_num) (by norm_num), e 20 (by norm_num) (by norm_num), e 21 (by norm_num) (by norm_num),
    e 22 (by norm_num) (by norm_num)]
  exact h i' hi'
theorem F2_upd {m : ℕ} {μ : ℕ → ℤ} {j r i : ℕ} {v : ℤ} (hr : r < 64) (hne : r ≠ 23)
    (h : F2 m μ j) : F2 m (Function.update μ (cell m r i) v) j := by
  intro b hb; rw [arf_ne hr (by norm_num) hne]; exact h b hb
theorem F3_upd {m : ℕ} {μ : ℕ → ℤ} {j r i : ℕ} {v : ℤ} (hr : r < 64) (hne : r ≠ 29)
    (h : F3 m μ j) : F3 m (Function.update μ (cell m r i) v) j := by
  intro b hb; rw [arf_ne hr (by norm_num) hne]; exact h b hb
theorem F4_upd {m : ℕ} {μ : ℕ → ℤ} {j r i : ℕ} {v : ℤ} (hr : r < 64) (hne : r ≠ 30)
    (h : F4 m μ j) : F4 m (Function.update μ (cell m r i) v) j := by
  intro b hb; rw [arf_ne hr (by norm_num) hne]; exact h b hb
theorem hdr_upd {μ μ0 : ℕ → ℤ} {m r i : ℕ} {v : ℤ} (h : ∀ a < 200, μ a = μ0 a) :
    ∀ a < 200, Function.update μ (cell m r i) v a = μ0 a := by
  intro a ha; rw [hdr_cell ha]; exact h a ha
def ib1 : Stmt :=
  .seq (wr 19 (V 1) (C 0)) (.seq (wr 16 (V 1) (C 0))
    (.seq (wr 17 (V 1) (C 0)) (.seq (wr 18 (V 1) (V 1)) (.seq (wr 20 (V 1) (C 0))
    (.seq (wr 21 (V 1) (C 1)) (wr 22 (V 1) (V 1)))))))
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length) (μ0 : ℕ → ℤ)
def IM (μ : ℕ → ℤ) : Prop :=
  Same c hsCD rsCD (fun _ => False) μ0 μ ∧ ∀ a < 200, μ a = μ0 a
theorem IM.upd {μ : ℕ → ℤ} (h : IM c μ0 μ) {r : ℕ} (h1 : 16 ≤ r) (h2 : r < 32) (i : ℕ) (v : ℤ) :
    IM c μ0 (Function.update μ (cell c.m r i) v) :=
  ⟨Same.updA h.1 (mem_rsCD h1 h2) i v, hdr_upd h.2⟩
include hm in
theorem loop1 {d : ℕ} (σ : State) (hσ : Ok c σ) (hI : IM c μ0 σ.mem) (h1 : St1 c x μ0) :
    Ends c.lim P d (forL 1 (C 0) (hdE 6) ib1) σ (360 * NN x + 10)
      (fun σ' => Ok c σ' ∧ IM c μ0 σ'.mem ∧ F1 c.m σ'.mem (NN x)) := by
  have hN := bnd_NN (c := c) hm
  refine Ends.forL' 0 (NN x) (Nat.zero_le _)
    (fun j σ' => Ok c σ' ∧ σ'.loc 1 = j ∧ IM c μ0 σ'.mem ∧ F1 c.m σ'.mem j)
    (fun _ => 350) (safeE hσ.1 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨hσ.setl 1 le_rfl c.B_nonneg, by simp, hI, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rintro j σ' _ _ ⟨hσ', hl, hI', -⟩
    refine ⟨hl, safeE hσ'.1 rfl, ?_⟩
    simp only [val_hdE]; rw [hI'.2 6 (by norm_num), St1.h6 h1]; push_cast; ring
  · intro j σ _ hj _; push_cast; have := c.B4; have := c.B_ge; omega
  · rintro j σ' _ hj ⟨hσ', hl, hI', hF⟩
    have hjB : (j : ℤ) ≤ c.B := by omega
    unfold ib1
    refine X_wr j 0 (by norm_num) hσ' rfl rfl (by decide) (by simp [hl]) hjB (by simp) le_rfl
      c.B_nonneg (by norm_num) (fun hσ1 => ?_)
    refine X_wr j 0 (by norm_num) hσ1 rfl rfl (by decide) (by simp [hl]) hjB (by simp) le_rfl
      c.B_nonneg (by norm_num) (fun hσ2 => ?_)
    refine X_wr j 0 (by norm_num) hσ2 rfl rfl (by decide) (by simp [hl]) hjB (by simp) le_rfl
      c.B_nonneg (by norm_num) (fun hσ3 => ?_)
    refine X_wr j (j : ℤ) (by norm_num) hσ3 rfl rfl (by decide) (by simp [hl]) hjB (by simp [hl])
      (by positivity) hjB (by norm_num) (fun hσ4 => ?_)
    refine X_wr j 0 (by norm_num) hσ4 rfl rfl (by decide) (by simp [hl]) hjB (by simp) le_rfl
      c.B_nonneg (by norm_num) (fun hσ5 => ?_)
    refine X_wr j 1 (by norm_num) hσ5 rfl rfl (by decide) (by simp [hl]) hjB (by simp) (by norm_num)
      (by have := c.B_ge; omega) (by norm_num) (fun hσ6 => ?_)
    refine X_wr1 j (j : ℤ) (by norm_num) hσ6 rfl rfl (by decide) (by simp [hl]) hjB (by simp [hl])
      (by positivity) hjB (fun hσ7 => ⟨by simp [hl], hσ7.setl 1 (by positivity) (by omega), by simp, ?_, ?_⟩)
    · exact ((((((hI'.upd c μ0 (by norm_num) (by norm_num) j 0).upd c μ0 (by norm_num) (by norm_num) j 0).upd
        c μ0 (by norm_num) (by norm_num) j 0).upd c μ0 (by norm_num) (by norm_num) j _).upd c μ0
        (by norm_num) (by norm_num) j 0).upd c μ0 (by norm_num) (by norm_num) j 1).upd c μ0
        (by norm_num) (by norm_num) j _
    · intro i hi
      simp (disch := norm_num) only [ar_upd_c]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, and_false, if_false]; exact hF i (by omega)
  · rintro σ' ⟨hσ', -, hI', hF⟩; exact ⟨hσ', hI', hF⟩
  · simp only [C, hdE, Expr.cost, Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem pc_par_succ (j : ℕ) : (pc (parityOf (j + 1)) : ℤ) = 1 - pc (parityOf j) := by
  unfold parityOf; split_ifs <;> simp [pc] <;> omega
theorem pc_par_zero : pc (parityOf 0) = 0 := rfl
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length) (μ0 : ℕ → ℤ)
include hm in
theorem loop2 {d : ℕ} (σ : State) (hσ : Ok c σ) (hI : IM c μ0 σ.mem) (h1 : St1 c x μ0)
    (hF1 : F1 c.m σ.mem (NN x)) :
    Ends c.lim P d (forL 1 (C 0) MP1E (wr 23 (V 1) (C 0))) σ (63 * (mpv x + 1) + 20)
      (fun σ' => Ok c σ' ∧ IM c μ0 σ'.mem ∧ F1 c.m σ'.mem (NN x) ∧ F2 c.m σ'.mem (mpv x + 1)) := by
  have hM := bnd_mp (c := c) hm
  refine Ends.forL' 0 (mpv x + 1) (Nat.zero_le _)
    (fun j σ' => Ok c σ' ∧ σ'.loc 1 = j ∧ IM c μ0 σ'.mem ∧ F1 c.m σ'.mem (NN x) ∧ F2 c.m σ'.mem j)
    (fun _ => 50) (safeE hσ.1 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨hσ.setl 1 le_rfl c.B_nonneg, by simp, hI, hF1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rintro j σ' _ _ ⟨hσ', hl, hI', -⟩
    refine ⟨hl, safeE hσ'.1 rfl, ?_⟩
    rw [val_MP1E (by rw [hI'.2 6 (by norm_num), St1.h6 h1])]; push_cast; ring
  · intro j σ _ hj _; push_cast; have := c.B4; have := c.B_ge; omega
  · rintro j σ' _ hj ⟨hσ', hl, hI', hF, hF2⟩
    refine X_wr1 j 0 (by norm_num) hσ' rfl rfl (by decide) (by simp [hl]) (by omega) (by simp) le_rfl
      c.B_nonneg (fun hσ1 => ⟨by simp [hl], hσ1.setl 1 (by positivity) (by omega), by simp,
        hI'.upd c μ0 (by norm_num) (by norm_num) j 0, F1_upd (by norm_num) (by norm_num) hF, ?_⟩)
    intro i hi
    simp (disch := norm_num) only [ar_upd_c]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, and_false, if_false]; exact hF2 i (by omega)
  · rintro σ' ⟨hσ', -, hI', hF, hF2⟩; exact ⟨hσ', hI', hF, hF2⟩
  · simp only [MP1E, C, hdE, addE, mulE, Expr.cost, Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega
include hm in
theorem loop3 {d : ℕ} (σ : State) (hσ : Ok c σ) (hI : IM c μ0 σ.mem) (h1 : St1 c x μ0)
    (hF1 : F1 c.m σ.mem (NN x)) (hF2 : F2 c.m σ.mem (mpv x + 1)) :
    Ends c.lim P d (forL 1 (C 0) (hdE 7) (wr 29 (V 1) (C 0))) σ (59 * mE x + 10)
      (fun σ' => Ok c σ' ∧ IM c μ0 σ'.mem ∧ F1 c.m σ'.mem (NN x) ∧ F2 c.m σ'.mem (mpv x + 1) ∧
        F3 c.m σ'.mem (mE x)) := by
  have hM := bnd_mE (c := c) hm
  refine Ends.forL' 0 (mE x) (Nat.zero_le _)
    (fun j σ' => Ok c σ' ∧ σ'.loc 1 = j ∧ IM c μ0 σ'.mem ∧ F1 c.m σ'.mem (NN x) ∧
      F2 c.m σ'.mem (mpv x + 1) ∧ F3 c.m σ'.mem j)
    (fun _ => 50) (safeE hσ.1 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨hσ.setl 1 le_rfl c.B_nonneg, by simp, hI, hF1, hF2, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rintro j σ' _ _ ⟨hσ', hl, hI', -⟩
    refine ⟨hl, safeE hσ'.1 rfl, ?_⟩
    simp only [val_hdE]; rw [hI'.2 7 (by norm_num), St1.h7 h1]
  · intro j σ _ hj _; push_cast; have := c.B4; have := c.B_ge; omega
  · rintro j σ' _ hj ⟨hσ', hl, hI', hF, hF2', hF3⟩
    refine X_wr1 j 0 (by norm_num) hσ' rfl rfl (by decide) (by simp [hl]) (by omega) (by simp) le_rfl
      c.B_nonneg (fun hσ1 => ⟨by simp [hl], hσ1.setl 1 (by positivity) (by omega), by simp,
        hI'.upd c μ0 (by norm_num) (by norm_num) j 0, F1_upd (by norm_num) (by norm_num) hF,
        F2_upd (by norm_num) (by norm_num) hF2', ?_⟩)
    intro i hi
    simp (disch := norm_num) only [ar_upd_c]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, and_false, if_false]; exact hF3 i (by omega)
  · rintro σ' ⟨hσ', -, hI', hF, hF2', hF3⟩; exact ⟨hσ', hI', hF, hF2', hF3⟩
  · simp only [C, hdE, Expr.cost, Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega
include hm in
theorem loop4 {d : ℕ} (σ : State) (hσ : Ok c σ) (hI : IM c μ0 σ.mem) (h1 : St1 c x μ0)
    (hF1 : F1 c.m σ.mem (NN x)) (hF2 : F2 c.m σ.mem (mpv x + 1)) (hF3 : F3 c.m σ.mem (mE x))
    (hF4 : F4 c.m σ.mem 0) :
    Ends c.lim P d (forL 1 (C 0) MP1E (wr 30 (addE (V 1) (C 1)) (subE (C 1) (rdE 30 (V 1))))) σ
      (63 * (mpv x + 1) + 20)
      (fun σ' => Ok c σ' ∧ IM c μ0 σ'.mem ∧ F1 c.m σ'.mem (NN x) ∧ F2 c.m σ'.mem (mpv x + 1) ∧
        F3 c.m σ'.mem (mE x) ∧ F4 c.m σ'.mem (mpv x + 1)) := by
  have hM := bnd_mp (c := c) hm
  refine Ends.forL' 0 (mpv x + 1) (Nat.zero_le _)
    (fun j σ' => Ok c σ' ∧ σ'.loc 1 = j ∧ IM c μ0 σ'.mem ∧ F1 c.m σ'.mem (NN x) ∧
      F2 c.m σ'.mem (mpv x + 1) ∧ F3 c.m σ'.mem (mE x) ∧ F4 c.m σ'.mem j)
    (fun _ => 50) (safeE hσ.1 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨hσ.setl 1 le_rfl c.B_nonneg, by simp, hI, hF1, hF2, hF3, hF4⟩
  · rintro j σ' _ _ ⟨hσ', hl, hI', -⟩
    refine ⟨hl, safeE hσ'.1 rfl, ?_⟩
    rw [val_MP1E (by rw [hI'.2 6 (by norm_num), St1.h6 h1])]; push_cast; ring
  · intro j σ _ hj _; push_cast; have := c.B4; have := c.B_ge; omega
  · rintro j σ' _ hj ⟨hσ', hl, hI', hF, hF2', hF3', hF4'⟩
    have hpj := hF4' j le_rfl
    have hps := pc_par_succ j
    have hpl := pc_le (parityOf (j + 1))
    refine X_wr1 (j + 1) (pc (parityOf (j + 1)) : ℤ) (by norm_num) hσ' rfl rfl (by decide)
      (by simp [hl]) (by push_cast; omega)
      (by rw [val_sub, vrd hσ'.2 30 (i := j) (by simp [hl]), hpj, hps]; simp) (by positivity)
      (by have := c.B_ge; omega)
      (fun hσ1 => ⟨by simp [hl], hσ1.setl 1 (by positivity) (by omega), by simp,
        hI'.upd c μ0 (by norm_num) (by norm_num) _ _, F1_upd (by norm_num) (by norm_num) hF,
        F2_upd (by norm_num) (by norm_num) hF2', F3_upd (by norm_num) (by norm_num) hF3', ?_⟩)
    intro i hi
    simp (disch := norm_num) only [ar_upd_c]
    by_cases hij : i = j + 1
    · subst hij; simp
    · simp only [hij, and_false, if_false]; exact hF4' i (by omega)
  · rintro σ' ⟨hσ', -, hI', hF, hF2', hF3', hF4'⟩; exact ⟨hσ', hI', hF, hF2', hF3', hF4'⟩
  · simp only [MP1E, C, hdE, addE, mulE, Expr.cost, Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega
theorem cls_id {i : ℕ} (hi : i < NN x) : cls x id i = 1 := by
  unfold cls
  rw [show ((Finset.range (NN x)).filter (fun j => id j = id i)) = {i} by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, id, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro rfl; exact ⟨hi, rfl⟩]
  simp
theorem ev_f : ev x (2 * n0 x) = .f := eV_extIdx (N := n0 x) .f
theorem rep_init (h1 : St1 c x μ0) {μ : ℕ → ℤ} (hS : Same c hsCD rsCD (fun _ => False) μ0 μ)
    (hF1 : F1 c.m μ (NN x)) (hB : ∀ b ≤ mpv x, b ≠ 0 → ar c.m μ 23 b = 0)
    (hB0 : ar c.m μ 23 0 = 1) (hF3 : F3 c.m μ (mE x)) (hF4 : F4 c.m μ (mpv x + 1))
    (h24 : ar c.m μ 24 0 = 0) (h25 : ar c.m μ 25 0 = 2 * n0 x) (h26 : ar c.m μ 26 0 = 2 * n0 x)
    (h27 : ar c.m μ 27 0 = 0) (h28 : ar c.m μ 28 0 = 0) (h20 : μ 20 = 1) (h21 : μ 21 = 0) :
    Rep x c μ0 μ ACD.init := by
  refine ⟨h1, hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF4⟩
  · intro i hi; rw [(hF1 i hi).1]; simp [ACD.init, enatCode]; positivity
  · intro θ i hi
    have := hF1 i hi
    cases θ <;> simp [pc, this.2.1, this.2.2.1, ACD.init, enatCode] <;> positivity
  · intro i hi; rw [(hF1 i hi).2.2.2.1]; simp only [ACD.init, id]; exact_mod_cast (extIdx_eV hi).symm
  · refine ⟨id, fun _ => 0, ⟨fun i hi => hi, fun i _ => rfl, fun i hi => ?_, fun i hi hne => ?_,
      fun i _ _ => rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
    · simp [(hF1 i hi).2.2.2.2.1]
    · exact absurd (hF1 i hi).2.2.2.2.1 hne
    · simp only [pow_zero]; exact cls_pos x id hi
    · simp only [id]; rw [(hF1 i hi).2.2.2.2.2.1, cls_id hi]; simp
    · simp only [id, ACD.init]; rw [(hF1 i hi).2.2.2.2.2.2]; exact_mod_cast (extIdx_eV hi).symm
    · simp only [id, ACD.init]; exact extIdx_eV hi
  · simp [ACD.init, h21]
  · simp [ACD.init]
  · refine ⟨1, h20, by unfold capC; omega, fun b hb => ?_, fun e he => ?_⟩
    · by_cases h0 : b = 0
      · subst h0; rw [hB0]; simp
      · rw [hB b hb h0]; simp only [Nat.cast_one]; norm_num
    · have : e = 0 := by omega
      subst this
      refine ⟨by rw [h28]; simp, Or.inl h24, by rw [h25]; push_cast; omega, by rw [h26]; push_cast; omega,
        by rw [h27]; positivity⟩
  · show {((0 : ℕ), ACD.Ent.disc .f .f 0)} = Qof x c.m μ
    unfold Qof
    rw [Finset.sum_eq_single 0]
    · unfold bq
      rw [hB0]
      have hl : lst (nxOf c.m μ) ((1 : ℤ).toNat) = [0] := by
        show lst (nxOf c.m μ) (0 + 1) = [0]
        rw [lst_succ _ 0 (by simp [nxOf, h28]), show nxOf c.m μ 0 = 0 by simp [nxOf, h28], lst_zero]
      rw [hl]
      have hd : decE x c.m μ 0 = .disc .f .f 0 := by
        rw [decE_disc h24, h25, h26, h27, show (2 * (n0 x : ℤ)).toNat = 2 * n0 x by omega, ev_f]; rfl
      simp [hd]
    · intro b hb h0
      unfold bq
      rw [hB b (by simpa [Nat.lt_succ_iff] using hb) h0]
      simp [lst_zero]
    · intro h; simp at h
  · intro e he; exact Or.inl (hF3 e he)
  · ext z
    simp only [ACD.init, Set.mem_empty_iff_false, insOf, Set.mem_setOf_eq, false_iff]
    rintro ⟨e, he, -, h29, -⟩
    rw [hF3 e he] at h29; norm_num at h29
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
section
variable {n : ℕ} {x : AugInstance n} (c : Ctx) (P : Program)
variable (hm : c.m = x.edges.length)
def Tinit (x : AugInstance n) : ℕ := 400 * NN x + 200 * mpv x + 100 * mE x + 1000
include hm in
theorem init_ok :
    SpecP c P 0 initB [] (St1 c x) (fun _ => Tinit x)
      (fun μ μ' _ => Rep x c μ μ' ACD.init ∧ μ' 22 = 0 ∧ μ' 20 = 1) := by
  intro hargs d μ _ hstd h1
  have hσ : Ok c ⟨frame (0 :: []), μ⟩ := Ok.frame0 hargs hstd
  have hI : IM c μ μ := ⟨Same.refl _ _ _ _ _, fun _ _ => rfl⟩
  have hN := bnd_NN (c := c) hm
  have hM := bnd_mp (c := c) hm
  beta_reduce
  unfold initB Tinit
  refine X_seq (360 * NN x + 10) (by omega) (Ends.mono' (loop1 c P hm μ _ hσ hI h1) le_rfl ?_)
  rintro σ1 ⟨hσ1, hI1, hF1⟩
  refine X_seq (63 * (mpv x + 1) + 20) (by omega)
    (Ends.mono' (loop2 c P hm μ σ1 hσ1 hI1 h1 hF1) le_rfl ?_)
  rintro σ2 ⟨hσ2, hI2, hF1, hF2⟩
  refine X_seq (59 * mE x + 10) (by omega)
    (Ends.mono' (loop3 c P hm μ σ2 hσ2 hI2 h1 hF1 hF2) le_rfl ?_)
  rintro σ3 ⟨hσ3, hI3, hF1, hF2, hF3⟩
  refine X_wr 0 0 (by norm_num) hσ3 rfl rfl (by decide) (by simp) (by simp [c.B_nonneg]) (by simp)
    le_rfl c.B_nonneg (by omega) (fun hσ4 => ?_)
  have hF4 : F4 c.m (Function.update σ3.mem (cell c.m 30 0) 0) 0 := by
    intro k hk
    have : k = 0 := by omega
    subst this
    simp (disch := norm_num) only [ar_upd_c]; simp [pc_par_zero]
  refine X_seq (63 * (mpv x + 1) + 20) (by omega)
    (Ends.mono' (loop4 c P hm μ _ hσ4 (hI3.upd c μ (by norm_num) (by norm_num) 0 0) h1
      (F1_upd (by norm_num) (by norm_num) hF1) (F2_upd (by norm_num) (by norm_num) hF2)
      (F3_upd (by norm_num) (by norm_num) hF3) hF4) le_rfl ?_)
  rintro σ5 ⟨hσ5, hI5, hF1, hF2, hF3, hF4⟩
  have h5 : σ5.mem 5 = n0 x := by rw [hI5.2 5 (by norm_num), St1.h5 h1]
  have hNN : (NN x : ℤ) = 2 * (n0 x : ℤ) + 1 := by simp [NN]
  have h2n : (2 * (n0 x : ℤ)) ≤ c.B := by omega
  refine X_wr 0 0 (by norm_num) hσ5 rfl rfl (by decide) (by simp) (by simp [c.B_nonneg]) (by simp)
    le_rfl c.B_nonneg (by omega) (fun hσ6 => ?_)
  refine X_wr 0 (2 * (n0 x : ℤ)) (by norm_num) hσ6 rfl rfl (by decide) (by simp)
    (by simp [c.B_nonneg]) (by simp only [val_mul, val_C, val_hdE]; rw [hdr_cell (by norm_num), h5]; simp)
    (by positivity) h2n (by omega) (fun hσ7 => ?_)
  refine X_wr 0 (2 * (n0 x : ℤ)) (by norm_num) hσ7 rfl rfl (by decide) (by simp)
    (by simp [c.B_nonneg])
    (by simp only [val_mul, val_C, val_hdE]; rw [hdr_cell (by norm_num), hdr_cell (by norm_num), h5]; simp)
    (by positivity) h2n (by omega) (fun hσ8 => ?_)
  refine X_wr 0 0 (by norm_num) hσ8 rfl rfl (by decide) (by simp) (by simp [c.B_nonneg]) (by simp)
    le_rfl c.B_nonneg (by omega) (fun hσ9 => ?_)
  refine X_wr 0 0 (by norm_num) hσ9 rfl rfl (by decide) (by simp) (by simp [c.B_nonneg]) (by simp)
    le_rfl c.B_nonneg (by omega) (fun hσ10 => ?_)
  refine X_wr 0 1 (by norm_num) hσ10 rfl rfl (by decide) (by simp) (by simp [c.B_nonneg]) (by simp)
    (by norm_num) (by have := c.B_ge; omega) (by omega) (fun hσ11 => ?_)
  refine X_sth 1 (by norm_num) (by norm_num) hσ11 rfl (by decide) (by simp) (by norm_num)
    (by have := c.B_ge; omega) (by omega) (fun hσ12 => ?_)
  refine X_sth 0 (by norm_num) (by norm_num) hσ12 rfl (by decide) (by simp) le_rfl c.B_nonneg
    (by omega) (fun hσ13 => ?_)
  refine X_sth1 0 (by norm_num) (by norm_num) hσ13 rfl (by simp [C, Expr.cost]; omega) (by simp) le_rfl
    c.B_nonneg (fun hσ14 => ⟨hσ14.std, (hσ14.loc 0).1, (hσ14.loc 0).2, ?_, by simp, by simp⟩)
  set μF := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update σ5.mem (cell c.m 24 0) 0)
    (cell c.m 25 0) (2 * (n0 x : ℤ))) (cell c.m 26 0) (2 * (n0 x : ℤ))) (cell c.m 27 0) 0)
    (cell c.m 28 0) 0) (cell c.m 23 0) 1) 20 1) 21 0) 22 0 with hμF
  have hfr : ∀ r, r < 64 → (r < 23 ∨ 28 < r) → ar c.m μF r = ar c.m σ5.mem r := by
    intro r hr h
    funext j
    rw [hμF]
    simp (disch := omega) only [ar_upd_c, ar_hupd]
    split_ifs <;> first | rfl | omega
  have hval : ∀ r j, r < 64 → ar c.m μF r j = if r = 23 ∧ j = 0 then 1 else if r = 28 ∧ j = 0 then 0
      else if r = 27 ∧ j = 0 then 0 else if r = 26 ∧ j = 0 then 2 * (n0 x : ℤ)
      else if r = 25 ∧ j = 0 then 2 * (n0 x : ℤ) else if r = 24 ∧ j = 0 then 0 else ar c.m σ5.mem r j := by
    intro r j hr
    rw [hμF]
    simp (disch := omega) only [ar_upd_c, ar_hupd]
  have hS : Same c hsCD rsCD (fun _ => False) μ μF := by
    rw [hμF]
    refine Same.updH (Same.updH (Same.updH ?_ (by simp [hsCD]) _) (by simp [hsCD]) _) (by simp [hsCD]) _
    exact ((((((hI5.upd c μ (by norm_num) (by norm_num) 0 0).upd c μ (by norm_num) (by norm_num) 0 _).upd
      c μ (by norm_num) (by norm_num) 0 _).upd c μ (by norm_num) (by norm_num) 0 0).upd c μ
      (by norm_num) (by norm_num) 0 0).upd c μ (by norm_num) (by norm_num) 0 1).1
  refine rep_init c μ h1 hS ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [hμF]; simp) (by rw [hμF]; simp)
  · intro i hi
    rw [hfr 19 (by norm_num) (by norm_num), hfr 16 (by norm_num) (by norm_num),
      hfr 17 (by norm_num) (by norm_num), hfr 18 (by norm_num) (by norm_num),
      hfr 20 (by norm_num) (by norm_num), hfr 21 (by norm_num) (by norm_num),
      hfr 22 (by norm_num) (by norm_num)]
    exact hF1 i hi
  · intro b hb h0; rw [hval 23 b (by norm_num)]; simp [h0]; exact hF2 b (by omega)
  · rw [hval 23 0 (by norm_num)]; simp
  · intro e he; rw [hfr 29 (by norm_num) (by norm_num)]; exact hF3 e he
  · intro k hk; rw [hfr 30 (by norm_num) (by norm_num)]; exact hF4 k hk
  · rw [hval 24 0 (by norm_num)]; simp
  · rw [hval 25 0 (by norm_num)]; simp
  · rw [hval 26 0 (by norm_num)]; simp
  · rw [hval 27 0 (by norm_num)]; simp
  · rw [hval 28 0 (by norm_num)]; simp
end
end ForgetAlt.FA.CDR
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace ForgetAlt.FA.CDR
open Light ECL ForgetAlt BergeMatching.Core
theorem card_extV (N : ℕ) : Fintype.card (ExtV (Fin N)) = 2 * N + 1 := by
  have : Fintype.card (ExtV (Fin N)) = Fintype.card (Option (Fin N ⊕ Fin N)) := by
    unfold ACD.instFintypeExtV; exact Fintype.ofEquiv_card _
  rw [this]; simp; ring
theorem log_bound {a b : ℕ} (h : a ≤ b) : Nat.log 2 (2 * a + 1) + 1 ≤ 2 * (Nat.log 2 b + 1) := by
  by_cases hb : b = 0
  · subst hb; have : a = 0 := by omega
    subst this; simp
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) b
  have h2 : 2 * a + 1 < 2 ^ (Nat.log 2 b + 2) := by rw [pow_succ]; omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  omega
section
variable {n : ℕ} {x : AugInstance n}
theorem St1.of_same {c : Ctx} {μ0 μ : ℕ → ℤ} (h : St1 c x μ0)
    (hs : Same c hsCD rsCD (fun _ => False) μ0 μ) : St1 c x μ := by
  have hH : ∀ a < 20, μ a = μ0 a := fun a ha => Same.hdr hs (by simp [hsCD]; omega) (by omega)
  have hA : ∀ r < 16, ar c.m μ r = ar c.m μ0 r := fun r hr => funext (Same.arr hs
    (by simp [hsCD]) (by intro r' hr'; simp [rsCD] at hr'; omega) (by omega) (by simp [rsCD]; omega))
  unfold St1 at h ⊢
  rw [hH 2 (by norm_num), hH 3 (by norm_num), hH 4 (by norm_num), hH 5 (by norm_num),
    hH 6 (by norm_num), hH 7 (by norm_num), hA rINV (by decide), hA rMATE (by decide),
    hA rXU (by decide), hA rXV (by decide), hA rXM (by decide), hA rXP (by decide),
    hA rSTART (by decide), hA rDEG (by decide), hA rADJ (by decide)]
  exact h
theorem CV_init (w : ℕ → ℕ) : CV x ACD.init w = ∑ i ∈ Finset.range (NN x), 2 * w i := by
  unfold CV
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [cv, ACD.init]
theorem inner_init_le (hER : M_extRep) (hx : x.Valid) {c : Ctx} {μ0 : ℕ → ℤ} (h1 : St1 c x μ0)
    (hm : c.m = x.edges.length) : inner x (dg c.m μ0) ACD.init ≤ 290000 * (c.m + 1) := by
  have hs := sum_dg_le hER hx h1
  have hC : CV x ACD.init (fun i => 6000 + 10000 * dg c.m μ0 i) =
      12000 * NN x + 20000 * ∑ i ∈ Finset.range (NN x), dg c.m μ0 i := by
    rw [CV_init]; simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.mul_sum]; ring
  have h2 := n0_le2m x
  have hNN : NN x = 2 * n0 x + 1 := rfl
  have hmp : mpv x = 4 * n0 x + 4 := rfl
  unfold inner
  rw [hC]
  simp only [ACD.init, Multiset.card_singleton, if_true]
  unfold mE at hs
  omega
variable (c : Ctx) (P : Program)
theorem main_ok (hACD : S_ACD) (hER : M_extRep) (x : AugInstance c.n) (hx : x.Valid)
    (hm : c.m = x.edges.length) (hP : HasBodies P bodies) :
    SpecP c P 8 mainB [] (St1 c x) (fun _ => 1000000 * (c.m + 1) * (Nat.log 2 c.n + 1))
      (fun μ μ' _ => St2 c x μ' ∧
        Same c [20, 21, 22, 23, 24, 25, 26, 27] ((List.range 16).map (· + 16)) (fun _ => False) μ μ') := by
  have hp21 : P[21]? = some initB := hP (21, initB) (by simp [bodies])
  have hp22 : P[22]? = some findB := hP (22, findB) (by simp [bodies])
  have hp23 : P[23]? = some pushB := hP (23, pushB) (by simp [bodies])
  have hp24 : P[24]? = some notifyB := hP (24, notifyB) (by simp [bodies])
  have hp27 : P[27]? = some mergeB := hP (27, mergeB) (by simp [bodies])
  have hp28 : P[28]? = some handleB := hP (28, handleB) (by simp [bodies])
  intro hargs d μ hd hstd h1
  have hσ : Ok c ⟨frame (0 :: []), μ⟩ := Ok.frame0 hargs hstd
  beta_reduce
  have hU : UU x ≤ 2 * (Nat.log 2 c.n + 1) := log_bound (n0_le_n x)
  have hI := inner_init_le hER hx h1 hm
  have hTi : Tinit x ≤ 4000 * (c.m + 1) := by
    have := n0_le2m x; unfold Tinit mE; simp only [NN, mpv]; omega
  have hlc : loopC.cost + 1 ≤ 50 := by decide
  have hprod := Nat.mul_le_mul hU hI
  have hA : 2 * (Nat.log 2 c.n + 1) * (290000 * (c.m + 1)) =
      580000 * ((c.m + 1) * (Nat.log 2 c.n + 1)) := by ring
  have hB : 1000000 * (c.m + 1) * (Nat.log 2 c.n + 1) = 1000000 * ((c.m + 1) * (Nat.log 2 c.n + 1)) := by
    ring
  have hC : c.m + 1 ≤ (c.m + 1) * (Nat.log 2 c.n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold mainB
  refine X_seq (Tinit x + 10) (by omega) ?_
  refine SpecP.call (init_ok c P hm) hp21 (by omega) (by omega) (fun e he => by simp at he) (by simp)
    (fun a ha => by simp at ha) hstd h1 (fun μ' r hstd' hr0 hrB hpost => ?_) (by simp only [List.map_nil, List.sum_nil]; omega)
  obtain ⟨hrep, h22, h20⟩ := hpost
  have hσ1 := hσ.upd 1 hr0 hrB hstd'
  have hinv0 : Inv x c μ ⟨Function.update (frame (0 :: [])) 1 r, μ'⟩ ACD.init := by
    refine ⟨hσ1, hrep, Or.inl ⟨h22, rfl⟩, ⟨1, h20, ?_⟩⟩
    rw [CV_init, ← Finset.mul_sum]
  refine Ends.mono' (whileP (fun φ σ => ∃ s, Relation.ReflTransGen (ACD.Step (G0 x) (M0 x) (mpv x))
      ACD.init s ∧ Inv x c μ σ s ∧ φ = UU x * inner x (dg c.m μ) s) ?_
      (UU x * inner x (dg c.m μ) ACD.init) _ ⟨ACD.init, Relation.ReflTransGen.refl, hinv0, rfl⟩)
    (by omega) (fun _ h => h)
  rintro φ σ ⟨s, hreach, hinv, rfl⟩
  have hrep := hinv.2.1
  have hval : ∀ σ' : State, σ'.mem 6 = 2 * n0 x + 1 →
      (loopC.Holds σ' ↔ σ'.mem 21 < (mpv x : ℤ) + 1 + σ'.mem 22) := by
    intro σ' h6
    show (hdE 21).val σ' < (addE MP1E (hdE 22)).val σ' ↔ _
    rw [val_add, val_MP1E h6]; simp
  refine ⟨safeC hinv.1.1 rfl, fun hc => ?_, fun hc => ?_⟩
  · rw [hval σ hrep.h6] at hc
    obtain ⟨t, D, hE, hle⟩ := iter_ok c P hm hER hx hp22 hp23 hp24 hp27 hp28 μ (d := d) (by omega) σ s hinv hc
    refine ⟨t, Ends.mono' hE le_rfl (fun σ' ⟨s', hst, hinv', hdec⟩ =>
      ⟨UU x * inner x (dg c.m μ) s', ⟨s', hreach.tail hst, hinv', rfl⟩, ?_⟩)⟩
    have := Nat.mul_le_mul_left (UU x) hdec
    rw [mul_add] at this
    omega
  · rw [hval σ hrep.h6] at hc
    have hcur := hrep.cur
    obtain ⟨hwn, h22'⟩ : s.walk = none ∧ σ.mem 22 = 0 := by
      rcases hinv.2.2.1 with ⟨h, hw⟩ | ⟨h, hcM, -⟩
      · exact ⟨hw, h⟩
      · exfalso; omega
    have hfin : ACD.Final (mpv x) s := ⟨hwn, by omega⟩
    obtain ⟨hD, hT⟩ := hACD (G0 x) (M0 x) (M0_isMatching' x hx) (mpv x)
      (by rw [card_extV]; simp only [mpv]; omega) s hreach hfin
    refine ⟨hinv.1.std, (hinv.1.loc 0).1, (hinv.1.loc 0).2, ⟨St1.of_same h1 hrep.same, ?_, ?_, ?_⟩,
      hrep.same⟩
    · intro i hi
      have e1 := (hrep.dd .even i hi).1
      have e2 := (hrep.dd .odd i hi).1
      rw [hD] at e1 e2
      exact ⟨e1, e2⟩
    · intro i hi
      rw [show rPAR = 18 from rfl, hrep.par i hi]
      have := extIdx_lt (s.par (ev x i))
      constructor <;> push_cast <;> omega
    · have hpar : parOf (n0 x) (ar c.m σ.mem rPAR) = s.par := by
        funext v
        simp only [parOf]
        rw [show rPAR = 18 from rfl, hrep.par _ (extIdx_lt v)]
        have e : ev x (extIdx v) = v := eV_extIdx v
        rw [e, Int.toNat_natCast]
        exact eV_extIdx _
      rw [hpar]; exact hT
end
theorem ok : S_ACD → M_extRep → S_CD bodies := by
  intro hACD hER
  refine ⟨?_, 1000000, mainB, by simp [bodies], fun c P x hx hm _ hP => main_ok c P hACD hER x hx hm hP⟩
  intro p hp
  simp only [bodies, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end ForgetAlt.FA.CDR
end
section

end


