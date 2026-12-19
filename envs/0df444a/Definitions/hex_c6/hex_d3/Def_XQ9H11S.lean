-- Prove2me | Definitions.hex_c6.hex_d3.Def_XQ9H11S
-- name    : XQ9H11S
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T10:06:53.6006+00:00
-- url     : https://prove2.me/theorems/c6d317a1-89fd-5069-aba4-81f8e72e520a

import Mathlib
import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
import Definitions.hex_95.hex_b3.Def_XQ9H03
/-!
# XQ9H11S: a reduced port, cut from the published body of the source module.
#
# ATG mechanism (Arithmetic Tensor Geometry, transplanted to the Lean import graph):
#   * restriction to a face   -- only the declarations the consumer actually
#     uses are carried, plus the private helpers their bodies need;
#   * construct-don-t-store   -- the carried declarations are copied verbatim;
#     the source module is never re-stored wholesale;
#   * local map / renaming    -- every public declaration carries the suffix
#     S, so the port cannot collide with the published original
#     held by the platform base environment;
#   * two-error certificate   -- the statements are identical up to the rename
#     map (exactness), and the dropped declarations are enumerated together
#     with the no-leak check (one-sided error).  The certificate is
#     run/port_certificate_XQ9H11S.json.
#
# Price: the import hull of this port is a subset of the hull of the source, so
# the price pi = |hull| * log2(q) cannot increase (ATG: a local linear map cannot
# raise the price; a restriction to a face can only lower it).
-/


/-!
# XQ9H11R: a reduced port of the three XQ9H11 declarations that XQ9H12 uses.

The published module XQ9H11 cannot be imported: its stored body breaks the
platform environment for every importer (the symptom is: unknown namespace
YuHalf.Cert).  This port re-proves, in the namespace YuQ9.Cert.FourierSound
where XQ9H12 looks them up, exactly the three declarations that XQ9H12 uses --
Bmem_sqrtNNS, w1d_nonnegS, checkFtildeExclPair_soundS -- together with the
private helpers they need.
-/

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab

private lemma bsel_t {α : Type} {c : Bool} {a b : α} (h : c = true) : bsel c a b = a := by
  rw [h]; rfl

private lemma bsel_f {α : Type} {c : Bool} {a b : α} (h : c = false) : bsel c a b = b := by
  rw [h]; rfl

private lemma B_nonneg_false_lbOf_le_zero {a : B} (hok : a.ok = true)
    (hf : B.nonneg a = false) : a.lbOf ≤ 0 := by
  have hdef : B.nonneg a = band a.ok (bsel (Nat.blt a.M (Nat.add B.cO a.R)) false true) := rfl
  rw [hdef, hok] at hf
  have hblt : a.M.blt (B.cO + a.R) = true := by
    cases h : a.M.blt (B.cO + a.R)
    · rw [show a.M.blt (B.cO.add a.R) = false from h] at hf; cases hf
    · rfl
  have hlt : a.M < B.cO + a.R := (Nat.blt_eq).mp hblt
  have hcO : (B.cO : ℝ) = (2 : ℝ) ^ (192 : ℕ) := by
    have : B.cO = 2 ^ 192 := by decide
    rw [this, Nat.cast_pow]; norm_num
  have hlt' : (a.M : ℝ) < (2 : ℝ) ^ (192 : ℕ) + (a.R : ℝ) := by
    have h := Nat.cast_lt (α := ℝ).mpr hlt
    push_cast at h; rwa [hcO] at h
  unfold B.lbOf B.mid B.rad
  linarith [show (0 : ℝ) < (2 : ℝ) ^ (96 : ℕ) by positivity,
    div_le_div_of_nonneg_right (show (a.M : ℝ) - (2 : ℝ) ^ (192 : ℕ) ≤ (a.R : ℝ) by linarith)
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (96 : ℕ) by positivity)]

lemma Bmem_sqrtNNS {a : B} {x : ℝ} (h : Bmem a x) :
    Bmem (B.sqrtNonneg a) (Real.sqrt x) :=
  Bmem_sqrtNonneg h

lemma w1d_nonnegS {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FourierSection ι) :
    0 ≤ S.W1d := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma checkFtildeExclPair_soundS {xaB xbB c14B s4BaseB : B} {p : PairLinOut}
    {xa xb x : ℝ} (hxa : Bmem xaB xa) (hxb : Bmem xbB xb)
    (hx_lo : xa ≤ x) (hx_hi : x ≤ xb) (hx_nn : 0 ≤ x)
    (hchk : checkFtildeExclPair xaB xbB c14B s4BaseB p = true)
    (hpl : p.ok = true → p.excluded = false → c14B.ok = true → s4BaseB.ok = true →
      p.l0Lb.lbOf + p.swLb.lbOf * (x - xa) - p.eMax.ubOf * x ≤ s4BaseB.ubOf + c14B.ubOf * x)
    (hpex : p.ok = true → p.excluded = true → False) :
    False := by
  unfold checkFtildeExclPair at hchk
  cases hpo : p.ok
  · rw [bsel_f hpo] at hchk; cases hchk
  · rw [bsel_t hpo] at hchk
    cases hpex_b : p.excluded
    · rw [bsel_f hpex_b] at hchk
      set cLinB := B.add p.eMax c14B
      set gXaB := B.sub (B.sub p.l0Lb (B.mul cLinB xaB)) s4BaseB
      set gSlB := B.sub p.swLb cLinB
      have hgXa_ok : gXaB.ok = true := by
        cases hn : B.nonneg gSlB
        · have hchk' : B.pos (B.add gXaB (B.mul gSlB (B.sub xbB xaB))) = true := by
            have := bsel_f (a := gXaB) (b := B.add gXaB (B.mul gSlB (B.sub xbB xaB))) hn
            simpa [gXaB, gSlB, cLinB, this] using hchk
          exact (B_add_ok_parts (B_pos_ok hchk').1).1
        · have hchk' : B.pos gXaB = true := by
            have := bsel_t (a := gXaB) (b := B.add gXaB (B.mul gSlB (B.sub xbB xaB))) hn
            simpa [gXaB, gSlB, cLinB, this] using hchk
          exact (B_pos_ok hchk').1
      have hs4_ok : s4BaseB.ok = true := (B_sub_ok_parts hgXa_ok).2
      have hcLin_ok : cLinB.ok = true :=
        (B_mul_ok_parts (B_sub_ok_parts (B_sub_ok_parts hgXa_ok).1).2).1
      have hc14_ok : c14B.ok = true := (B_add_ok_parts hcLin_ok).2
      have hbd := hpl hpo hpex_b hc14_ok hs4_ok
      have hcLin_ge : p.eMax.ubOf + c14B.ubOf ≤ cLinB.ubOf :=
        ((Bin_iff_Icc _ _).mp (Bmem_add (Bmem_ubOf p.eMax) (Bmem_ubOf c14B) hcLin_ok)).2
      have hgXa_m : Bmem gXaB (p.l0Lb.lbOf - cLinB.ubOf * xa - s4BaseB.ubOf) :=
        Bmem_sub (Bmem_sub (Bmem_lbOf p.l0Lb) (Bmem_mul (Bmem_ubOf cLinB) hxa)) (Bmem_ubOf s4BaseB)
      have hgSl_m : Bmem gSlB (p.swLb.lbOf - cLinB.ubOf) :=
        Bmem_sub (Bmem_lbOf p.swLb) (Bmem_ubOf cLinB)
      have hre : p.l0Lb.lbOf - cLinB.ubOf * xa - s4BaseB.ubOf +
          (p.swLb.lbOf - cLinB.ubOf) * (x - xa) ≤ 0 := by
        have hm : (p.eMax.ubOf + c14B.ubOf) * x ≤ cLinB.ubOf * x :=
          mul_le_mul_of_nonneg_right hcLin_ge hx_nn
        linarith
      have hdx_nn : 0 ≤ x - xa := sub_nonneg.mpr hx_lo
      cases hn : B.nonneg gSlB
      · have hchk' : B.pos (B.add gXaB (B.mul gSlB (B.sub xbB xaB))) = true := by
          have := bsel_f (a := gXaB) (b := B.add gXaB (B.mul gSlB (B.sub xbB xaB))) hn
          simpa [gXaB, gSlB, cLinB, this] using hchk
        rcases le_or_gt (p.swLb.lbOf - cLinB.ubOf) 0 with hle | hgt
        · have hpos : 0 < (p.l0Lb.lbOf - cLinB.ubOf * xa - s4BaseB.ubOf) +
              (p.swLb.lbOf - cLinB.ubOf) * (xb - xa) :=
            B.pos_sound hchk' (Bmem_add hgXa_m (Bmem_mul hgSl_m (Bmem_sub hxb hxa)))
          have : (p.swLb.lbOf - cLinB.ubOf) * (xb - xa) ≤ (p.swLb.lbOf - cLinB.ubOf) * (x - xa) :=
            mul_le_mul_of_nonpos_left (by linarith) hle
          linarith
        · have hok_sl : gSlB.ok = true :=
            (B_mul_ok_parts (B_add_ok_parts (B_pos_ok hchk').1).2).1
          have hgSl_lb_neg : gSlB.lbOf ≤ 0 := B_nonneg_false_lbOf_le_zero hok_sl hn
          have hpos_m : 0 < (p.l0Lb.lbOf - cLinB.ubOf * xa - s4BaseB.ubOf) +
              gSlB.lbOf * (xb - xa) :=
            B.pos_sound hchk' (Bmem_add hgXa_m (Bmem_mul (Bmem_lbOf gSlB) (Bmem_sub hxb hxa)))
          have hneg_t : gSlB.lbOf * (xb - xa) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hgSl_lb_neg (sub_nonneg.mpr (hx_lo.trans hx_hi))
          have hgt_t : 0 ≤ (p.swLb.lbOf - cLinB.ubOf) * (x - xa) := mul_nonneg hgt.le hdx_nn
          linarith
      · have hchk' : B.pos gXaB = true := by
          have := bsel_t (a := gXaB) (b := B.add gXaB (B.mul gSlB (B.sub xbB xaB))) hn
          simpa [gXaB, gSlB, cLinB, this] using hchk
        have hpos_a := B.pos_sound hchk' hgXa_m
        have hge : 0 ≤ p.swLb.lbOf - cLinB.ubOf := B.nonneg_sound hn hgSl_m
        have : 0 ≤ (p.swLb.lbOf - cLinB.ubOf) * (x - xa) := mul_nonneg hge hdx_nn
        linarith
    · exact hpex hpo hpex_b

end YuQ9.Cert.FourierSound


