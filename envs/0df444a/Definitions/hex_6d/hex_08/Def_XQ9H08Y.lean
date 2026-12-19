-- Prove2me | Definitions.hex_6d.hex_08.Def_XQ9H08Y
-- name    : XQ9H08Y
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T10:24:33.777611+00:00
-- url     : https://prove2.me/theorems/6d083702-712c-520a-b30a-25d8b3f6e70b

import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
import Definitions.hex_c2.hex_6d.Def_YuQ9_E794c
import Definitions.hex_95.hex_b3.Def_XQ9H03
import Definitions.hex_b9.hex_95.Def_XQ9H00R
import Definitions.hex_bc.hex_f2.Def_XQ9H07R
import Definitions.hex_1b.hex_38.Def_XQ9H02
/-!
# XQ9H08Y: a reduced port, cut from the published body of the source module.
#
# ATG mechanism (Arithmetic Tensor Geometry, transplanted to the Lean import graph):
#   * restriction to a face   -- only the declarations the consumer actually
#     uses are carried, plus the private helpers their bodies need;
#   * construct-don-t-store   -- the carried declarations are copied verbatim;
#     the source module is never re-stored wholesale;
#   * local map / renaming    -- every public declaration carries the suffix
#     Y, so the port cannot collide with the published original
#     held by the platform base environment;
#   * two-error certificate   -- the statements are identical up to the rename
#     map (exactness), and the dropped declarations are enumerated together
#     with the no-leak check (one-sided error).  The certificate is
#     run/port_certificate_XQ9H08Y.json.
#
# Price: the import hull of this port is a subset of the hull of the source, so
# the price pi = |hull| * log2(q) cannot increase (ATG: a local linear map cannot
# raise the price; a restriction to a face can only lower it).
-/

/-! upstream: YuQ9.Cert.FourierSoundSide -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-
Copyright (c) 2026 YuQ9 Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Soundness of single-engine & pair-combiner primitives in `YuQ9.Cert.FourierEval`:
- `checkCos2Pi` (Proposition 4.2)
- `evalDirectC` (`NEW_c` direct-`c` boxcar-averaged NP)
- `checkS4SideExcl`, `evalS4SideSecant`, `evalS4Direct` (`S4Lagrange`, Theorem 4.3)
- `evalFreeSide`, `evalSideBound` (`FREE`, `SPLIT`, `m-BIG` with panel-wise `iBodyUb5`!)
- `combineSymPair`, `combineAsymPair`, `evalSingleSideAt`, `poly5MaxUb`
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab
private lemma bsel_true_eqY {α : Type} {c : Bool} {a b : α} (h : c = true) :
    bsel c a b = a := by rw [h]; rfl


private lemma bsel_false_eqY {α : Type} {c : Bool} {a b : α} (h : c = false) :
    bsel c a b = b := by rw [h]; rfl


private lemma qLt_of_lt'Y {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (h : ratReal a < ratReal b) : qLt a b = true := by
  by_contra hne
  have hf : qLt a b = false := Bool.eq_false_iff.mpr hne
  linarith [qLt_false_ge ha hb hf]


private lemma B_upperBall_ok_mp'Y {x : B} (h : x.upperBall.ok = true) : x.ok = true := by
  rw [(B.upperBall_spec x).1] at h; exact h


private lemma B_lowerBall_ok_mp'Y {x : B} (h : x.lowerBall.ok = true) : x.ok = true := by
  rw [(B.lowerBall_spec x).1] at h; exact h


private lemma B_lowerBall_leY {x : B} {v : ℝ} (h : Bmem x v) (hok : x.lowerBall.ok = true) :
    x.lowerBall.lbOf ≤ v := by
  rw [(B.lowerBall_spec x).2.1]
  exact ((Bin_iff_Icc x v).mp (h (B_lowerBall_ok_mp'Y hok))).1


private lemma B_upperBall_geY {x : B} {v : ℝ} (h : Bmem x v) (hok : x.upperBall.ok = true) :
    v ≤ x.upperBall.ubOf := by
  rw [(B.upperBall_spec x).2.2]
  exact ((Bin_iff_Icc x v).mp (h (B_upperBall_ok_mp'Y hok))).2


private lemma B_sq_ok_mp'Y {a : B} (h : (B.sq a).ok = true) : a.ok = true := by
  have hf : ∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k := fun _ _ _ => rfl
  have hm : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have hok : ∀ c (x y : B) k, x.ok = k → y.ok = k → (bsel c x y).ok = k := by
    intro c x y k hx hy; cases c <;> simp [bsel, hx, hy]
  unfold B.sq B.sqR at h
  rw [hok _ _ _ a.ok (hm _ _ _) (hf _ _ _)] at h
  exact h


theorem checkS4SideExcl_soundY {ι : Type*} [Fintype ι] [DecidableEq ι]
    {bLoB vMinB amaxB : B} {spec : S4ModelSpec}
    (a : ι → ℝ) {β : ℝ} (hβ_lo : BLb bLoB β) (hv_lo : BLb vMinB (∑ j : ι, a j ^ 2))
    (hcap : ∀ j : ι, |a j| ≤ amaxB.ubOf)
    (hnp : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, a j ^ 2 →
      Real.sqrt (∑ j : ι, a j ^ 2) ≤ (1 - β) * μ +
        E (fun z => Phi2pt μ Δ τ (radSum a z / Real.sqrt (∑ j : ι, a j ^ 2))))
    (hchk : checkS4SideExcl bLoB vMinB amaxB spec = true) :
    False := by
  unfold checkS4SideExcl at hchk
  cases hc : band (band (B.pos vMinB) (B.pos amaxB)) (B.nonneg bLoB)
  · rw [bsel_false_eqY hc] at hchk; cases hchk
  · rw [bsel_true_eqY hc] at hchk
    obtain ⟨hm_ok, hlt⟩ := band_eq_true_iff.mp hchk
    obtain ⟨hc1, _⟩ := band_eq_true_iff.mp hc
    obtain ⟨hpv, hpa⟩ := band_eq_true_iff.mp hc1
    obtain ⟨hv_ok, hvMin_pos⟩ := B_pos_ok hpv
    obtain ⟨_, haMin_pos⟩ := B_pos_ok hpa
    set v := ∑ j : ι, a j ^ 2
    have hv_ge : vMinB.lbOf ≤ v := hv_lo hv_ok
    have hv_pos : 0 < v := hvMin_pos.trans_le hv_ge
    set dHi := (B.div amaxB (B.sqrt vMinB)).upperBall
    set sCap := (B.sq dHi).upperBall
    set m := buildS4Model dHi spec.mu spec.delta spec.tau spec.nBody (qToB spec.tCap) spec.t0 spec.panels
    obtain ⟨lamR, _, hμ_nn, hτ_pos, _, _, _, hmBody_nn, htm_info, hgHi_ub, hFcap⟩ :=
      buildS4Model_sound hm_ok
    have hsCap_ok : sCap.ok = true := by
      have hlt_l := (B_lt_ok hlt).1
      unfold evalFcapUb at hlt_l
      cases h : band m.ok (B.nonneg sCap)
      · rw [bsel_false_eqY h] at hlt_l; cases hlt_l
      · exact (B_nonneg_ok (band_eq_true_iff.mp h).2).1
    have hd_ok : dHi.ok = true := B_sq_ok_mp'Y (B_upperBall_ok_mp'Y hsCap_ok)
    have hsqrt_vMin : Bmem (B.sqrt vMinB) (Real.sqrt vMinB.lbOf) := Bmem_sqrt (Bmem_lbOf vMinB)
    have hamax_le_d : amaxB.ubOf / Real.sqrt vMinB.lbOf ≤ dHi.ubOf :=
      B_upperBall_geY (Bmem_div (Bmem_ubOf amaxB) hsqrt_vMin) hd_ok
    let u : ι → ℝ := fun j => a j / Real.sqrt v
    have hnorm : ∑ j : ι, u j ^ 2 = 1 := by
      have : ∑ j : ι, u j ^ 2 = (∑ j : ι, a j ^ 2) / v := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by
          dsimp [u]; rw [div_pow, Real.sq_sqrt hv_pos.le]
      rw [this]; exact div_self hv_pos.ne'
    have hucap : ∀ j, |u j| ≤ dHi.ubOf := fun j => by
      dsimp [u]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hv_pos)]
      calc |a j| / Real.sqrt v ≤ amaxB.ubOf / Real.sqrt v :=
            div_le_div_of_nonneg_right (hcap j) (Real.sqrt_nonneg _)
        _ ≤ amaxB.ubOf / Real.sqrt vMinB.lbOf :=
            div_le_div_of_nonneg_left (haMin_pos.le.trans (B_lbOf_le_ubOf amaxB))
              (Real.sqrt_pos.mpr hvMin_pos) (Real.sqrt_le_sqrt hv_ge)
        _ ≤ dHi.ubOf := hamax_le_d
    have hS_le_cap : ∑ j : ι, u j ^ 4 ≤ sCap.ubOf := by
      have h1 : ∑ j : ι, u j ^ 4 ≤ dHi.ubOf ^ 2 := by
        calc ∑ j : ι, u j ^ 4 = ∑ j : ι, u j ^ 2 * u j ^ 2 :=
              Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ∑ j : ι, dHi.ubOf ^ 2 * u j ^ 2 := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right
                (by rw [← sq_abs (u j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hucap j) 2) (sq_nonneg _)
          _ = dHi.ubOf ^ 2 * ∑ j : ι, u j ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = dHi.ubOf ^ 2 := by rw [hnorm, mul_one]
      exact h1.trans (B_upperBall_geY (Bmem_sq (Bmem_ubOf dHi)) hsCap_ok)
    have hsCap_nn : 0 ≤ sCap.ubOf := (Finset.sum_nonneg fun j _ => by positivity).trans hS_le_cap
    have hFcap_S := hFcap u hnorm hucap
    have hrad_pt : ∀ z, radSum u z = radSum a z / Real.sqrt v := fun z => by
      unfold radSum; dsimp [u]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hnp' := hnp (ratReal spec.mu) (ratReal spec.delta) (ratReal spec.tau) hτ_pos hv_pos
    simp_rw [← hrad_pt] at hnp'
    have hβ_ge : bLoB.lbOf ≤ β := hβ_lo (B_nonneg_ok (band_eq_true_iff.mp hc).2).1
    have hlhs_le : Real.sqrt vMinB.lbOf - ratReal spec.mu * (1 - bLoB.lbOf) - m.gHi.ubOf ≤
        F_cap m.mBodyHi.ubOf m.iExpTot.ubOf (fun j => (m.terms[j.1]).c.ubOf) lamR
          (fun j => (m.terms[j.1]).H.ubOf) (∑ j : ι, u j ^ 4) := by
      have hsqv := Real.sqrt_le_sqrt hv_ge
      have hmu_le : (1 - β) * ratReal spec.mu ≤ ratReal spec.mu * (1 - bLoB.lbOf) := by
        nlinarith [hμ_nn, hβ_ge]
      linarith [hnp', hFcap_S, hgHi_ub]
    have hfc_ub := BUb_evalFcapUb (Bmem_ubOf sCap)
      (fun j => ⟨(htm_info j).1, (htm_info j).2.1, (htm_info j).2.2.1, (htm_info j).2.2.2.2⟩)
    have hlhs_lb : Bmem (B.sub (B.sub (B.sqrt vMinB) (B.mul (qToB spec.mu) (B.sub B.one bLoB))) m.gHi)
        (Real.sqrt vMinB.lbOf - ratReal spec.mu * (1 - bLoB.lbOf) - m.gHi.ubOf) :=
      Bmem_sub (Bmem_sub hsqrt_vMin (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sub Bmem_one (Bmem_lbOf bLoB))))
        (Bmem_ubOf m.gHi)
    have hstrict := B_lt_ub_lb hlt hfc_ub (BLb_of_Bmem hlhs_lb)
    exact s4_box_exclusion hmBody_nn (fun j => (htm_info j).2.2.1) (fun j => (htm_info j).2.2.2.1)
      hS_le_cap hlhs_le hstrict

/-- Generic `S4Lagrange` secant inversion (`evalS4SideSecant`).
Valid for ANY reference `bRef ≤ β` with `BLb bLoB bRef` (e.g. `bRef = ratReal bLoQ` or `bLoB.lbOf`). -/

theorem evalS4SideSecant_soundY {ι : Type*} [Fintype ι] [DecidableEq ι]
    {bLoB bHiB vMinB vMaxB amaxB : B} {spec : S4ModelSpec} {s0Q s1Q : QPair} {useCapS1 : Bool}
    (a : ι → ℝ) {bRef β : ℝ} (hbRef_lb : BLb bLoB bRef) (hβ_lo : bRef ≤ β) (hβ_hi : BUb bHiB β)
    (hv_lo : BLb vMinB (∑ j : ι, a j ^ 2)) (hv_hi : BUb vMaxB (∑ j : ι, a j ^ 2))
    (hcap : ∀ j : ι, |a j| ≤ amaxB.ubOf)
    (hnp : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, a j ^ 2 →
      Real.sqrt (∑ j : ι, a j ^ 2) ≤ (1 - β) * μ +
        E (fun z => Phi2pt μ Δ τ (radSum a z / Real.sqrt (∑ j : ι, a j ^ 2)))) :
    let out := evalS4SideSecant bLoB bHiB vMinB vMaxB amaxB spec s0Q s1Q useCapS1
    out.ok = true →
      if out.excluded = true then False
      else
        let v := ∑ j : ι, a j ^ 2
        out.s0Lb.ok = true ∧ out.k0Ub.ok = true ∧ out.cSecUb.ok = true ∧ out.muTiltLb.ok = true ∧
        0 < out.cSecUb.ubOf ∧
        vMinB.lbOf ^ 2 * out.s0Lb.lbOf ≤ pow_sum a 4 ∧
        fPow52 out.k0Ub.ubOf v / out.cSecUb.ubOf + out.muTiltLb.lbOf * (β - bRef) ≤ pow_sum a 4 ∧
        fPow52 out.k0Ub.ubOf v / out.cSecUb.ubOf ≤ pow_sum a 4 ∧
        out.muTiltLb.lbOf * (β - bRef) ≤ pow_sum a 4 := by
  intro out hok
  cases hcond : band (band (B.pos vMinB) (B.le vMinB vMaxB))
      (band (band (B.pos amaxB) (B.nonneg bLoB)) (B.le bLoB bHiB))
  · have : out.ok = false := by unfold out evalS4SideSecant; rw [bsel_false_eqY hcond]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · obtain ⟨hvc, hbc⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hpv, hvle⟩ := band_eq_true_iff.mp hvc
    obtain ⟨hab, hble⟩ := band_eq_true_iff.mp hbc
    obtain ⟨hpa, hnn_b⟩ := band_eq_true_iff.mp hab
    obtain ⟨hv_ok, hvMin_pos⟩ := B_pos_ok hpv
    have hvMax_ok := (B_le_ok hvle).2
    obtain ⟨_, haMin_pos⟩ := B_pos_ok hpa
    obtain ⟨hbLo_ok, _⟩ := B_nonneg_ok hnn_b
    have hbHi_ok := (B_le_ok hble).2
    set svMin := B.sqrt vMinB
    set svMax := B.sqrt vMaxB
    set dHi := (B.div amaxB svMin).upperBall
    set sCap := (B.sq dHi).upperBall
    set m := buildS4Model dHi spec.mu spec.delta spec.tau spec.nBody (qToB spec.tCap) spec.t0 spec.panels
    set muB := qToB spec.mu
    set lhsMin := B.sub (B.sub svMin (B.mul muB (B.sub B.one bLoB))) m.gHi
    set lhsMax := (B.sub (B.sub svMax (B.mul muB (B.sub B.one bHiB))) m.gHi).upperBall
    cases hmok : m.ok
    · have : out.ok = false := by
        unfold out evalS4SideSecant; rw [bsel_true_eqY hcond, bsel_false_eqY hmok]
      exact absurd (this.symm.trans hok) Bool.false_ne_true
    · obtain ⟨lamR, _, hμ_nn, hτ_pos, _, _, _, hmBody_nn, htm_info, hgHi_ub, hFcap⟩ :=
        buildS4Model_sound hmok
      set v := ∑ j : ι, a j ^ 2
      have hv_ge : vMinB.lbOf ≤ v := hv_lo hv_ok
      have hv_le : v ≤ vMaxB.ubOf := hv_hi hvMax_ok
      have hv_pos : 0 < v := hvMin_pos.trans_le hv_ge
      have hbRef_ge : bLoB.lbOf ≤ bRef := hbRef_lb hbLo_ok
      have hβ_ge : bLoB.lbOf ≤ β := hbRef_ge.trans hβ_lo
      have hβ_le : β ≤ bHiB.ubOf := hβ_hi hbHi_ok
      have hnp' := hnp (ratReal spec.mu) (ratReal spec.delta) (ratReal spec.tau) hτ_pos hv_pos
      let u : ι → ℝ := fun j => a j / Real.sqrt v
      have hnorm : ∑ j : ι, u j ^ 2 = 1 := by
        have : ∑ j : ι, u j ^ 2 = (∑ j : ι, a j ^ 2) / v := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by
            dsimp [u]; rw [div_pow, Real.sq_sqrt hv_pos.le]
        rw [this]; exact div_self hv_pos.ne'
      have hrad_pt : ∀ z, radSum u z = radSum a z / Real.sqrt v := fun z => by
        unfold radSum; dsimp [u]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [← hrad_pt] at hnp'
      have hpow_eq : v ^ 2 * (∑ j : ι, u j ^ 4) = pow_sum a 4 := by
        unfold pow_sum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          dsimp [u]; rw [div_pow, show Real.sqrt v ^ 4 = (Real.sqrt v ^ 2) ^ 2 by ring,
            Real.sq_sqrt hv_pos.le]; field_simp [hv_pos.ne']
      cases hex : B.lt (evalFcapUb m sCap) lhsMin
      · -- Secant branch (`excluded = false`)
        set s0B := (qToB s0Q).lowerBall
        set s0Ok := band (qNonneg s0Q) (B.le s0B sCap)
        set s1B := bsel useCapS1 sCap (qToB s1Q).upperBall
        set s1Ok := band (bsel useCapS1 true (qPos s1Q)) (band (B.lt s0B s1B) (B.le s1B sCap))
        set f0 := (evalFcapUb m s0B).upperBall
        set f0Lt := B.lt f0 lhsMin
        set cSec := evalFtildeSlopeUb m s0B s1B
        set cPos := B.pos cSec
        set postOk := bsel useCapS1 true (B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B))))
        set k0 := (B.sub (B.add (B.add (B.mul muB (B.sub B.one bLoB)) m.gHi) f0)
                         (B.mul cSec s0B)).upperBall
        set muTilt := (B.div (B.mul muB (B.sq vMinB)) cSec).lowerBall
        cases hall : band (band (band s0Ok s1Ok) (band f0Lt cPos))
                          (band postOk (band k0.ok muTilt.ok))
        · have : out.ok = false := by
            unfold out evalS4SideSecant
            rw [bsel_true_eqY hcond, bsel_true_eqY hmok, bsel_false_eqY hex, bsel_false_eqY hall]
          exact absurd (this.symm.trans hok) Bool.false_ne_true
        · have hout_eq : out = ⟨s0B, k0, cSec, muTilt, false, true⟩ := by
            unfold out evalS4SideSecant
            rw [bsel_true_eqY hcond, bsel_true_eqY hmok, bsel_false_eqY hex, bsel_true_eqY hall]
          rw [hout_eq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hA, hB⟩ := band_eq_true_iff.mp hall
          obtain ⟨hS01, hFC⟩ := band_eq_true_iff.mp hA
          obtain ⟨hs0_ok_b, hs1_ok_b⟩ := band_eq_true_iff.mp hS01
          obtain ⟨hs0_nn_q, hs0_le_cap⟩ := band_eq_true_iff.mp hs0_ok_b
          obtain ⟨_, hs1_lt_le⟩ := band_eq_true_iff.mp hs1_ok_b
          obtain ⟨hs01_lt_b, hs1_le_cap⟩ := band_eq_true_iff.mp hs1_lt_le
          obtain ⟨hf0_lt_b, hc_pos_b⟩ := band_eq_true_iff.mp hFC
          obtain ⟨hpost_b, hkm_ok⟩ := band_eq_true_iff.mp hB
          obtain ⟨hk0_ok, hmuT_ok⟩ := band_eq_true_iff.mp hkm_ok
          have hs0B_ok : s0B.ok = true := (B_le_ok hs0_le_cap).1
          have hsCap_ok : sCap.ok = true := (B_le_ok hs0_le_cap).2
          have hd_ok : dHi.ok = true := B_sq_ok_mp'Y (B_upperBall_ok_mp'Y hsCap_ok)
          have hsqrt_vMin : Bmem svMin (Real.sqrt vMinB.lbOf) := Bmem_sqrt (Bmem_lbOf vMinB)
          have hamax_le_d : amaxB.ubOf / Real.sqrt vMinB.lbOf ≤ dHi.ubOf :=
            B_upperBall_geY (Bmem_div (Bmem_ubOf amaxB) hsqrt_vMin) hd_ok
          have hucap : ∀ j, |u j| ≤ dHi.ubOf := fun j => by
            dsimp [u]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hv_pos)]
            calc |a j| / Real.sqrt v ≤ amaxB.ubOf / Real.sqrt v :=
                  div_le_div_of_nonneg_right (hcap j) (Real.sqrt_nonneg _)
              _ ≤ amaxB.ubOf / Real.sqrt vMinB.lbOf :=
                  div_le_div_of_nonneg_left (haMin_pos.le.trans (B_lbOf_le_ubOf amaxB))
                    (Real.sqrt_pos.mpr hvMin_pos) (Real.sqrt_le_sqrt hv_ge)
              _ ≤ dHi.ubOf := hamax_le_d
          have hS_le_cap : ∑ j : ι, u j ^ 4 ≤ sCap.ubOf := by
            have h1 : ∑ j : ι, u j ^ 4 ≤ dHi.ubOf ^ 2 := by
              calc ∑ j : ι, u j ^ 4 = ∑ j : ι, u j ^ 2 * u j ^ 2 :=
                    Finset.sum_congr rfl fun j _ => by ring
                _ ≤ ∑ j : ι, dHi.ubOf ^ 2 * u j ^ 2 := Finset.sum_le_sum fun j _ =>
                    mul_le_mul_of_nonneg_right
                      (by rw [← sq_abs (u j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hucap j) 2) (sq_nonneg _)
                _ = dHi.ubOf ^ 2 * ∑ j : ι, u j ^ 2 := (Finset.mul_sum _ _ _).symm
                _ = dHi.ubOf ^ 2 := by rw [hnorm, mul_one]
            exact h1.trans (B_upperBall_geY (Bmem_sq (Bmem_ubOf dHi)) hsCap_ok)
          have hc_ok : cSec.ok = true := (B_pos_ok hc_pos_b).1
          have hc_pos : 0 < cSec.ubOf := (B_pos_ok hc_pos_b).2.trans_le (B_lbOf_le_ubOf cSec)
          refine ⟨hs0B_ok, hk0_ok, hc_ok, hmuT_ok, hc_pos, ?_⟩
          set S0R := s0B.lbOf
          set S1R := s1B.ubOf
          have hS01 : S0R < S1R :=
            B_lt_ub_lb hs01_lt_b (BUb_of_Bmem (Bmem_lbOf s0B)) (BLb_of_Bmem (Bmem_ubOf s1B))
          have hS1_cap : S1R ≤ sCap.ubOf :=
            B.le_sound hs1_le_cap (Bmem_ubOf s1B) (Bmem_ubOf sCap)
          have hf0_ok : f0.ok = true := (B_lt_ok hf0_lt_b).1
          have hF0_le : F_cap m.mBodyHi.ubOf m.iExpTot.ubOf
              (fun j => (m.terms[j.1]).c.ubOf) lamR (fun j => (m.terms[j.1]).H.ubOf) S0R ≤ f0.ubOf :=
            BUb_upperBall (BUb_evalFcapUb (Bmem_lbOf s0B)
              (fun j => ⟨(htm_info j).1, (htm_info j).2.1, (htm_info j).2.2.1, (htm_info j).2.2.2.2⟩)) hf0_ok
          have hF0_lt_lo : f0.ubOf < Real.sqrt vMinB.lbOf - ratReal spec.mu * (1 - bLoB.lbOf) - m.gHi.ubOf :=
            B_lt_ub_lb hf0_lt_b (BUb_of_Bmem (Bmem_ubOf f0))
              (BLb_of_Bmem (Bmem_sub (Bmem_sub hsqrt_vMin
                (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sub Bmem_one (Bmem_lbOf bLoB)))) (Bmem_ubOf m.gHi)))
          have hF0_lt : f0.ubOf < Real.sqrt vMinB.lbOf - ratReal spec.mu * (1 - bRef) - m.gHi.ubOf := by
            have : ratReal spec.mu * (1 - bRef) ≤ ratReal spec.mu * (1 - bLoB.lbOf) :=
              mul_le_mul_of_nonneg_left (by linarith) hμ_nn
            linarith
          have hc_sec : (F_tilde m.mBodyHi.ubOf m.iExpTot.ubOf S0R
              (fun j => (m.terms[j.1]).c.ubOf) lamR (fun j => (m.terms[j.1]).H.ubOf) S1R -
              F_tilde m.mBodyHi.ubOf m.iExpTot.ubOf S0R
              (fun j => (m.terms[j.1]).c.ubOf) lamR (fun j => (m.terms[j.1]).H.ubOf) S0R) / (S1R - S0R) ≤
              cSec.ubOf :=
            BUb_evalFtildeSlopeUb (Bmem_lbOf s0B) (Bmem_ubOf s1B)
              (fun j => ⟨(htm_info j).1, (htm_info j).2.1, (htm_info j).2.2.1, (htm_info j).2.2.2.2⟩) hc_ok
          have hlhs_S : Real.sqrt v - ratReal spec.mu * (1 - β) - m.gHi.ubOf ≤
              F_cap m.mBodyHi.ubOf m.iExpTot.ubOf (fun j => (m.terms[j.1]).c.ubOf) lamR
                (fun j => (m.terms[j.1]).H.ubOf) (∑ j : ι, u j ^ 4) := by
            have hF := hFcap u hnorm hucap; linarith
          set lhsMaxR : ℝ := if useCapS1 = true then Real.sqrt v - ratReal spec.mu * (1 - β) - m.gHi.ubOf else lhsMax.ubOf
          have hlhs_max_le : Real.sqrt v - ratReal spec.mu * (1 - β) - m.gHi.ubOf ≤ lhsMaxR := by
            cases huc : useCapS1
            · simp only [lhsMaxR, huc, Bool.false_eq_true, ↓reduceIte]
              have hpb : B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B))) = true := by
                have heq : bsel useCapS1 true (B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B)))) = true := hpost_b
                rwa [bsel_false_eqY huc] at heq
              have hlm_ok : lhsMax.ok = true := (B_le_ok hpb).1
              have hraw := B_upperBall_geY (Bmem_sub (Bmem_sub (Bmem_sqrt (Bmem_ubOf vMaxB))
                (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sub Bmem_one (Bmem_ubOf bHiB)))) (Bmem_ubOf m.gHi)) hlm_ok
              have hsq : Real.sqrt v ≤ Real.sqrt vMaxB.ubOf := Real.sqrt_le_sqrt hv_le
              have hmub : ratReal spec.mu * (1 - bHiB.ubOf) ≤ ratReal spec.mu * (1 - β) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_left hβ_le 1) hμ_nn
              exact (sub_le_sub_right (sub_le_sub hsq hmub) m.gHi.ubOf).trans hraw
            · simp only [lhsMaxR, huc, ↓reduceIte, le_rfl]
          have hpost_disj : S1R = sCap.ubOf ∨
              lhsMaxR ≤ f0.ubOf + cSec.ubOf * (S1R - S0R) := by
            cases huc : useCapS1
            · right
              simp only [lhsMaxR, huc, Bool.false_eq_true, ↓reduceIte]
              have hpb : B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B))) = true := by
                have heq : bsel useCapS1 true (B.le lhsMax (B.add f0 (B.mul cSec (B.sub s1B s0B)))) = true := hpost_b
                rwa [bsel_false_eqY huc] at heq
              exact B.le_sound hpb (Bmem_ubOf lhsMax)
                (Bmem_add (Bmem_ubOf f0) (Bmem_mul (Bmem_ubOf cSec) (Bmem_sub (Bmem_ubOf s1B) (Bmem_lbOf s0B))))
            · left; simp [S1R, s1B, huc, bsel]
          have hsec := secant_inversion_sound hmBody_nn (fun j => (htm_info j).2.2.1)
            (fun j => (htm_info j).2.2.2.1) hμ_nn hvMin_pos hβ_lo hv_ge hS_le_cap hS01 hS1_cap
            hF0_le hF0_lt hc_pos hc_sec hlhs_S hlhs_max_le hpost_disj
          have hK0_lo : ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R ≤
              ratReal spec.mu * (1 - bLoB.lbOf) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R := by
            have : ratReal spec.mu * (1 - bRef) ≤ ratReal spec.mu * (1 - bLoB.lbOf) :=
              mul_le_mul_of_nonneg_left (by linarith) hμ_nn
            linarith
          have hK0_le : ratReal spec.mu * (1 - bLoB.lbOf) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R ≤
              k0.ubOf :=
            B_upperBall_geY (Bmem_sub
              (Bmem_add (Bmem_add (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sub Bmem_one (Bmem_lbOf bLoB)))
                (Bmem_ubOf m.gHi)) (Bmem_ubOf f0))
              (Bmem_mul (Bmem_ubOf cSec) (Bmem_lbOf s0B))) hk0_ok
          have hmuT_le : muTilt.lbOf ≤ ratReal spec.mu * vMinB.lbOf ^ 2 / cSec.ubOf :=
            B_lowerBall_leY (Bmem_div (Bmem_mul (Bmem_qToB spec.mu) (Bmem_sq (Bmem_lbOf vMinB)))
              (Bmem_ubOf cSec)) hmuT_ok
          rw [← hpow_eq]
          refine ⟨?_, ?_⟩
          · rcases le_or_gt 0 S0R with hs0_nn | hs0_neg
            · have hv2 : vMinB.lbOf ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hvMin_pos.le hv_ge 2
              exact mul_le_mul hv2 hsec.1 hs0_nn (sq_nonneg v)
            · have hpos : 0 ≤ v ^ 2 * ∑ j : ι, u j ^ 4 :=
                mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => by positivity)
              have hneg : vMinB.lbOf ^ 2 * S0R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs0_neg.le
              linarith
          · have h1 : fPow52 k0.ubOf v ≤ v ^ 2 * Real.sqrt v -
                (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R) * v ^ 2 := by
              unfold fPow52
              exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hK0_lo.trans hK0_le) (sq_nonneg v)) _
            have h2 := div_le_div_of_nonneg_right h1 hc_pos.le
            have h3 := mul_le_mul_of_nonneg_right hmuT_le (sub_nonneg.mpr hβ_lo)
            have hmu_nn_term : 0 ≤ ratReal spec.mu * vMinB.lbOf ^ 2 / cSec.ubOf * (β - bRef) :=
              mul_nonneg (div_nonneg (mul_nonneg hμ_nn (sq_nonneg _)) hc_pos.le) (sub_nonneg.mpr hβ_lo)
            have hs0_nn : 0 ≤ S0R := by
              have hfb : (evalFcapUb m s0B).ok = true := B_upperBall_ok_mp'Y hf0_ok
              unfold evalFcapUb at hfb
              cases hc_s0 : band m.ok (B.nonneg s0B)
              · rw [bsel_false_eqY hc_s0] at hfb; cases hfb
              · exact (B_nonneg_ok (band_eq_true_iff.mp hc_s0).2).2
            have hrem_nn : 0 ≤ (v ^ 2 * Real.sqrt v -
                (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R) * v ^ 2) / cSec.ubOf := by
              refine div_nonneg ?_ hc_pos.le
              have hsqv : Real.sqrt vMinB.lbOf ≤ Real.sqrt v := Real.sqrt_le_sqrt hv_ge
              have hfac : 0 ≤ Real.sqrt v - (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf) + cSec.ubOf * S0R :=
                add_nonneg (by linarith [hF0_lt, hsqv]) (mul_nonneg hc_pos.le hs0_nn)
              have : v ^ 2 * Real.sqrt v -
                  (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf - cSec.ubOf * S0R) * v ^ 2 =
                  v ^ 2 * (Real.sqrt v - (ratReal spec.mu * (1 - bRef) + m.gHi.ubOf + f0.ubOf) + cSec.ubOf * S0R) := by
                ring
              rw [this]; exact mul_nonneg (sq_nonneg v) hfac
            have h2a := hsec.2
            refine ⟨(add_le_add h2 h3).trans h2a,
              h2.trans ((le_add_of_nonneg_right hmu_nn_term).trans h2a),
              h3.trans ((le_add_of_nonneg_left hrem_nn).trans h2a)⟩
      · -- Excluded (`F_cap(sCap) < lhsMin`)!
        have hout_ex : out.excluded = true := by
          unfold out evalS4SideSecant
          rw [bsel_true_eqY hcond, bsel_true_eqY hmok, bsel_true_eqY hex]
        rw [if_pos hout_ex]
        exact checkS4SideExcl_soundY a (BLb_mono hβ_lo hbRef_lb) hv_lo hcap hnp (by
          unfold checkS4SideExcl
          have hcond2 : band (band (B.pos vMinB) (B.pos amaxB)) (B.nonneg bLoB) = true :=
            band_eq_true_iff.mpr ⟨band_eq_true_iff.mpr ⟨hpv, hpa⟩, hnn_b⟩
          rw [bsel_true_eqY hcond2]
          exact band_eq_true_iff.mpr ⟨hmok, hex⟩)


theorem BUb_poly5MaxUbY {xaQ xbQ dwMaxQ : QPair} (hxa_ok : qOk xaQ = true)
    (hxb_ok : qOk xbQ = true) (hdw_ok : qOk dwMaxQ = true) (hxa_nn : 0 ≤ ratReal xaQ)
    {c0B cxB cyB : B} {c0 cx cy x dw : ℝ}
    (hc0 : BUb c0B c0) (hcx : BUb cxB cx) (hcy : BUb cyB cy)
    (hx_lo : ratReal xaQ ≤ x) (hx_hi : x ≤ ratReal xbQ)
    (hdw0 : 0 ≤ dw) (hdw_hi : dw ≤ min (ratReal dwMaxQ) x) :
    BUb (poly5MaxUb xaQ xbQ dwMaxQ c0B cxB cyB) (c0 + cx * (x - ratReal xaQ) + cy * dw) := by
  have hxab : ratReal xaQ ≤ ratReal xbQ := hx_lo.trans hx_hi
  have hlin := poly5_max_linear (c₀ := c0) (c_x := cx) (c_y := cy) hxab hx_lo hx_hi hdw0 hdw_hi
  unfold poly5MaxUb
  have heval : ∀ (xQ yQ : QPair), ratReal xaQ ≤ ratReal xQ → 0 ≤ ratReal yQ →
      BUb (B.add (B.add c0B (B.mul cxB (B.sub (qToB xQ) (qToB xaQ)))) (B.mul cyB (qToB yQ)))
        (c0 + cx * (ratReal xQ - ratReal xaQ) + cy * ratReal yQ) := by
    intro xQ yQ hge hy0 hok
    obtain ⟨hL_ok, hR_ok⟩ := B_add_ok_parts hok
    obtain ⟨h0_ok, hX_ok⟩ := B_add_ok_parts hL_ok
    obtain ⟨hcx_ok, _⟩ := B_mul_ok_parts hX_ok
    obtain ⟨hcy_ok, _⟩ := B_mul_ok_parts hR_ok
    have hcx_le : cx * (ratReal xQ - ratReal xaQ) ≤ cxB.ubOf * (ratReal xQ - ratReal xaQ) :=
      mul_le_mul_of_nonneg_right (hcx hcx_ok) (sub_nonneg.mpr hge)
    have hcy_le : cy * ratReal yQ ≤ cyB.ubOf * ratReal yQ :=
      mul_le_mul_of_nonneg_right (hcy hcy_ok) hy0
    have hmem := Bmem_add (Bmem_add (Bmem_ubOf c0B)
      (Bmem_mul (Bmem_ubOf cxB) (Bmem_sub (Bmem_qToB xQ) (Bmem_qToB xaQ))))
      (Bmem_mul (Bmem_ubOf cyB) (Bmem_qToB yQ)) hok
    have h1 := ((Bin_iff_Icc _ _).mp hmem).2
    linarith [hc0 h0_ok]
  have hdwMax_nn : 0 ≤ ratReal dwMaxQ := hdw0.trans (hdw_hi.trans (min_le_left _ _))
  have h1 := heval xaQ qZero le_rfl (by rw [ratReal_zero])
  have h2 := heval xbQ qZero hxab (by rw [ratReal_zero])
  have h3 := heval xaQ (qMin xaQ dwMaxQ) le_rfl
    (by rw [ratReal_min hxa_ok hdw_ok]; exact le_min hxa_nn hdwMax_nn)
  have h4 := heval xbQ (qMin xbQ dwMaxQ) hxab
    (by rw [ratReal_min hxb_ok hdw_ok]; exact le_min (hxa_nn.trans hxab) hdwMax_nn)
  rw [ratReal_zero] at h1 h2
  rw [ratReal_min hxa_ok hdw_ok] at h3
  rw [ratReal_min hxb_ok hdw_ok] at h4
  refine BUb_bsel (fun hcond => ?_) (fun hcond => ?_)
  · obtain ⟨h5a, h5b⟩ := band_eq_true_iff.mp hcond
    have hlt1 := (qLt_sound h5a).2.2
    have hlt2 := (qLt_sound h5b).2.2
    have h5 := heval dwMaxQ dwMaxQ hlt1.le hdwMax_nn
    have hlin' : c0 + cx * (x - ratReal xaQ) + cy * dw ≤
        max (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * 0)
          (max (c0 + cx * (ratReal xbQ - ratReal xaQ) + cy * 0)
            (max (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * min (ratReal xaQ) (ratReal dwMaxQ))
              (max (c0 + cx * (ratReal xbQ - ratReal xaQ) + cy * min (ratReal xbQ) (ratReal dwMaxQ))
                (c0 + cx * (ratReal dwMaxQ - ratReal xaQ) + cy * ratReal dwMaxQ)))) := by
      dsimp only at hlin; rwa [if_pos ⟨hlt1, hlt2⟩] at hlin
    exact BUb_mono (hlin'.trans (max_le
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
          (max_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
            (le_max_right _ _))))))
      (BUb_maxUb (BUb_maxUb (BUb_maxUb h1 h2) (BUb_maxUb h3 h4)) h5)
  · have hnot : ¬ (ratReal xaQ < ratReal dwMaxQ ∧ ratReal dwMaxQ < ratReal xbQ) := by
      intro ⟨h1', h2'⟩
      have hb1 := qLt_of_lt'Y hxa_ok hdw_ok h1'
      have hb2 := qLt_of_lt'Y hdw_ok hxb_ok h2'
      rw [hb1, hb2] at hcond; cases hcond
    have hlin' : c0 + cx * (x - ratReal xaQ) + cy * dw ≤
        max (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * 0)
          (max (c0 + cx * (ratReal xbQ - ratReal xaQ) + cy * 0)
            (max (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * min (ratReal xaQ) (ratReal dwMaxQ))
              (max (c0 + cx * (ratReal xbQ - ratReal xaQ) + cy * min (ratReal xbQ) (ratReal dwMaxQ))
                (c0 + cx * (ratReal xaQ - ratReal xaQ) + cy * 0)))) := by
      dsimp only at hlin; rwa [if_neg hnot] at hlin
    exact BUb_mono (hlin'.trans (max_le ((le_max_left _ _).trans (le_max_left _ _))
      (max_le ((le_max_right _ _).trans (le_max_left _ _))
        (max_le ((le_max_left _ _).trans (le_max_right _ _))
          (max_le ((le_max_right _ _).trans (le_max_right _ _))
            ((le_max_left _ _).trans (le_max_left _ _)))))))
      (BUb_maxUb (BUb_maxUb h1 h2) (BUb_maxUb h3 h4))


end YuQ9.Cert.FourierSound

namespace YuQ9.Cert.FourierSound
open scoped BigOperators
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab
theorem Bmem_fPow52BY {cAB uB : B} {cA u : ℝ} (hc : Bmem cAB cA) (hu : Bmem uB u) :
    Bmem (fPow52B cAB uB) (fPow52 cA u) := by
  unfold fPow52B fPow52
  have h := Bmem_mul (Bmem_sq hu) (Bmem_sub (Bmem_sqrt hu) hc)
  rwa [show u ^ 2 * (Real.sqrt u - cA) = u ^ 2 * Real.sqrt u - cA * u ^ 2 by ring] at h

theorem Bmem_fPow52DerivBY {cAB uB : B} {cA u : ℝ} (hc : Bmem cAB cA) (hu : Bmem uB u) :
    Bmem (fPow52DerivB cAB uB) (fPow52_deriv cA u) := by
  unfold fPow52DerivB fPow52_deriv
  have h1 := Bmem_mul (Bmem_mul Bmem_q5_2B hu) (Bmem_sqrt hu)
  have h2 := Bmem_double (Bmem_mul hc hu)
  have hsub := Bmem_sub h1 h2
  rwa [show 5 / 2 * u * Real.sqrt u - 2 * (cA * u) = (5 / 2 : ℝ) * u * Real.sqrt u - 2 * cA * u by ring] at hsub

theorem fPow52ConvexOk_soundY {cAB uLoB : B} {cA uLo : ℝ}
    (hchk : fPow52ConvexOk cAB uLoB = true) (hc : Bmem cAB cA) (hu : Bmem uLoB uLo) :
    0 < uLo ∧ 2 * cA ≤ (15 / 4 : ℝ) * Real.sqrt uLo := by
  unfold fPow52ConvexOk at hchk
  obtain ⟨hp, hle⟩ := band_eq_true_iff.mp hchk
  refine ⟨B.pos_sound hp hu, ?_⟩
  exact B.le_sound hle (Bmem_double hc) (Bmem_mul Bmem_q15_4B (Bmem_sqrt hu))

theorem combineAsymPair_soundY {wLoB d0B d1B dsB cApB mPB cAmB mMB eMaxB : B}
    {wLo d0 d1 ds cAp mP cAm mM w Δ : ℝ}
    (hwLo : Bmem wLoB wLo) (hd0 : Bmem d0B d0) (hd1 : Bmem d1B d1) (hds : Bmem dsB ds)
    (hcAp : Bmem cApB cAp) (hmP : Bmem mPB mP) (hcAm : Bmem cAmB cAm) (hmM : Bmem mMB mM)
    (hw : wLo ≤ w) (hΔ0 : d0 ≤ Δ) (hΔ1 : Δ ≤ d1) :
    let p := combineAsymPair wLoB d0B d1B dsB cApB mPB cAmB mMB eMaxB
    p.ok = true →
      p.l0Lb.ok = true ∧ p.swLb.ok = true ∧ p.eMax.ok = true ∧
      p.l0Lb.lbOf + p.swLb.lbOf * (w - wLo) ≤
        fPow52 cAp (w + Δ) / mP + fPow52 cAm (w - Δ) / mM := by
  intro p hok
  cases h0 : band (band (B.le d0B dsB) (B.le dsB d1B))
      (band (band (B.pos mPB) (B.pos mMB))
            (band (fPow52ConvexOk cApB (B.add wLoB d0B)) (fPow52ConvexOk cAmB (B.sub wLoB d1B))))
  · have : p.ok = false := by unfold p combineAsymPair; rw [bsel_false_eqY h0]
    exact absurd (this.symm.trans hok) Bool.false_ne_true
  · obtain ⟨hD, hM⟩ := band_eq_true_iff.mp h0
    obtain ⟨hds0_b, hds1_b⟩ := band_eq_true_iff.mp hD
    obtain ⟨hMP, hconv⟩ := band_eq_true_iff.mp hM
    obtain ⟨hmP_b, hmM_b⟩ := band_eq_true_iff.mp hMP
    obtain ⟨hcp_b, hcm_b⟩ := band_eq_true_iff.mp hconv
    have hds0 : d0 ≤ ds := B.le_sound hds0_b hd0 hds
    have hds1 : ds ≤ d1 := B.le_sound hds1_b hds hd1
    have hmP_pos : 0 < mP := B.pos_sound hmP_b hmP
    have hmM_pos : 0 < mM := B.pos_sound hmM_b hmM
    obtain ⟨hwp_pos, hcp⟩ := fPow52ConvexOk_soundY hcp_b hcAp (Bmem_add hwLo hd0)
    obtain ⟨hwm_pos, hcm⟩ := fPow52ConvexOk_soundY hcm_b hcAm (Bmem_sub hwLo hd1)
    have hasym := convex_tangent_pair_asym hds0 hds1 hmP_pos hmM_pos hwp_pos hwm_pos hcp hcm hw hΔ0 hΔ1
    set up := B.add wLoB dsB; set um := B.sub wLoB dsB
    set sp := B.div (fPow52DerivB cApB up) mPB
    set sm := B.div (fPow52DerivB cAmB um) mMB
    set sd := B.sub sp sm
    set dMin := B.min (B.mul sd (B.sub d0B dsB)) (B.mul sd (B.sub d1B dsB))
    set l0 := (B.add (B.add (B.div (fPow52B cApB up) mPB) (B.div (fPow52B cAmB um) mMB)) dMin).lowerBall
    set sw := (B.add sp sm).lowerBall
    have hp_eq : p = ⟨l0, sw, eMaxB, false, band (band l0.ok sw.ok) eMaxB.ok⟩ := by
      unfold p combineAsymPair; rw [bsel_true_eqY h0]
    rw [hp_eq] at hok ⊢
    obtain ⟨h12, he_ok⟩ := band_eq_true_iff.mp hok
    obtain ⟨hl0_ok, hsw_ok⟩ := band_eq_true_iff.mp h12
    refine ⟨hl0_ok, hsw_ok, he_ok, ?_⟩
    have hup := Bmem_add hwLo hds; have hum := Bmem_sub hwLo hds
    have hsp := Bmem_div (Bmem_fPow52DerivBY hcAp hup) hmP
    have hsm := Bmem_div (Bmem_fPow52DerivBY hcAm hum) hmM
    have hsd := Bmem_sub hsp hsm
    have hdMin := Bmem_min (Bmem_mul hsd (Bmem_sub hd0 hds)) (Bmem_mul hsd (Bmem_sub hd1 hds))
    have hl0_le := B_lowerBall_leY (Bmem_add (Bmem_add (Bmem_div (Bmem_fPow52BY hcAp hup) hmP)
      (Bmem_div (Bmem_fPow52BY hcAm hum) hmM)) hdMin) hl0_ok
    have hsw_le := B_lowerBall_leY (Bmem_add hsp hsm) hsw_ok
    dsimp only at hasym
    exact (add_le_add hl0_le (mul_le_mul_of_nonneg_right hsw_le (sub_nonneg.mpr hw))).trans hasym

theorem evalSingleSideAt_soundY {uLoB cAB mUbB : B} {uLo cA mUb u : ℝ}
    (hm_pos : 0 < mUb) (huLo : Bmem uLoB uLo) (hcA : Bmem cAB cA) (hm : Bmem mUbB mUb)
    (hu : uLo ≤ u) {p : ℝ} (hp_nn : 0 ≤ p) (hp_ge : fPow52 cA u / mUb ≤ p) :
    let r := evalSingleSideAt uLoB cAB mUbB
    r.2.2 = true → r.1.ok = true ∧ r.2.1.ok = true ∧ r.1.lbOf + r.2.1.lbOf * (u - uLo) ≤ p := by
  intro r hok
  cases hconv : fPow52ConvexOk cAB uLoB
  · have : r = (B.zero, B.zero, true) := by unfold r evalSingleSideAt; rw [bsel_false_eqY hconv]
    rw [this]; refine ⟨rfl, rfl, ?_⟩; rw [B.zero_exact.2.1]; linarith
  · obtain ⟨huLo_pos, hc⟩ := fPow52ConvexOk_soundY hconv hcA huLo
    cases hnn : B.nonneg (B.div (fPow52DerivB cAB uLoB) mUbB)
    · have : r = (B.zero, B.zero, true) := by
        unfold r evalSingleSideAt; rw [bsel_true_eqY hconv, bsel_false_eqY hnn]
      rw [this]; refine ⟨rfl, rfl, ?_⟩; rw [B.zero_exact.2.1]; linarith
    · have hr_eq : r = ((B.div (fPow52B cAB uLoB) mUbB).lowerBall,
          (B.div (fPow52DerivB cAB uLoB) mUbB).lowerBall,
          band (B.div (fPow52B cAB uLoB) mUbB).ok (B.div (fPow52DerivB cAB uLoB) mUbB).ok) := by
        unfold r evalSingleSideAt; rw [bsel_true_eqY hconv, bsel_true_eqY hnn]
      rw [hr_eq] at hok ⊢
      obtain ⟨hf0_ok, hfp_ok⟩ := band_eq_true_iff.mp hok
      have hf0l_ok : (B.div (fPow52B cAB uLoB) mUbB).lowerBall.ok = true := by
        rw [(B.lowerBall_spec _).1]; exact hf0_ok
      have hfpl_ok : (B.div (fPow52DerivB cAB uLoB) mUbB).lowerBall.ok = true := by
        rw [(B.lowerBall_spec _).1]; exact hfp_ok
      refine ⟨hf0l_ok, hfpl_ok, ?_⟩
      have hf0_le := B_lowerBall_leY (Bmem_div (Bmem_fPow52BY hcA huLo) hm) hf0l_ok
      have hfp_le := B_lowerBall_leY (Bmem_div (Bmem_fPow52DerivBY hcA huLo) hm) hfpl_ok
      have htng := div_le_div_of_nonneg_right
        (fPow52_tangent_le huLo_pos hc (u₀ := uLo) (u := u) le_rfl hu) hm_pos.le
      rw [add_div, mul_div_right_comm] at htng
      nlinarith [sub_nonneg.mpr hu]

private lemma evalSingleSideAt_slope_nonneg_aux (convOk : Bool) (f0 fp : B) :
    0 ≤ (bsel convOk
      (bsel (B.nonneg fp) (f0.lowerBall, fp.lowerBall, band f0.ok fp.ok) (B.zero, B.zero, true))
      (B.zero, B.zero, true)).2.1.lbOf := by
  cases convOk
  · change 0 ≤ B.zero.lbOf; rw [B.zero_exact.2.1]
  · cases hnn : B.nonneg fp
    · change 0 ≤ B.zero.lbOf; rw [B.zero_exact.2.1]
    · change 0 ≤ fp.lowerBall.lbOf
      rw [(B.lowerBall_spec fp).2.1]; exact (B_nonneg_ok hnn).2

theorem evalSingleSideAt_slope_nonnegY {uLoB cAB mUbB : B}
    (_hok : (evalSingleSideAt uLoB cAB mUbB).2.2 = true) :
    0 ≤ (evalSingleSideAt uLoB cAB mUbB).2.1.lbOf :=
  evalSingleSideAt_slope_nonneg_aux (fPow52ConvexOk cAB uLoB)
    (B.div (fPow52B cAB uLoB) mUbB) (B.div (fPow52DerivB cAB uLoB) mUbB)

end YuQ9.Cert.FourierSound


