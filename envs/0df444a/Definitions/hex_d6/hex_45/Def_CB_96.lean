-- Prove2me | Definitions.hex_d6.hex_45.Def_CB_96
-- name    : CB_96
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:44:21.294135+00:00
-- url     : https://prove2.me/theorems/d645ab83-1dfc-5eb3-8150-fa99d3487973
-- title:
--   Coordinating Boundaries library, part 96
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.DAG.PolyB` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_95`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_11.hex_b6.Def_CB_95

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1 M1.R1.Ex
local notation "T" => ComputableTidilyInPolyTime
section
variable {γ : Type} {enc : γ ↪ List Bool}
theorem addT {a b : γ → ℕ} (ha : T a enc encNat) (hb : T b enc encNat) :
    T (fun g => a g + b g) enc encNat := ComputableTidilyInPolyTime.binary_add' ha hb
theorem mulT {a b : γ → ℕ} (ha : T a enc encNat) (hb : T b enc encNat) :
    T (fun g => a g * b g) enc encNat := ComputableTidilyInPolyTime.binary_mul' ha hb
theorem divT {a b : γ → ℕ} (ha : T a enc encNat) (hb : T b enc encNat) :
    T (fun g => a g / b g) enc encNat := ComputableTidilyInPolyTime.binary_div' ha hb
theorem modT {a b : γ → ℕ} (ha : T a enc encNat) (hb : T b enc encNat) :
    T (fun g => a g % b g) enc encNat := ComputableTidilyInPolyTime.binary_mod' ha hb
theorem cT (n : ℕ) : T (fun _ : γ => n) enc encNat := ComputableTidilyInPolyTime.const n
theorem andT {a b : γ → Bool} (ha : T a enc encBool) (hb : T b enc encBool) :
    T (fun g => a g && b g) enc encBool := ComputableTidilyInPolyTime.bool_and' ha hb
variable {x : γ → DIn} (hx : T x enc encIn)
include hx
theorem idx_t {r i u t : γ → ℕ} (hr : T r enc encNat) (hi : T i enc encNat) (hu : T u enc encNat)
    (ht : T t enc encNat) : T (fun g => idx (x g) (r g) (i g) (u g) (t g)) enc encNat := by
  unfold idx
  exact addT (addT (cT 1) ht) (mulT (addT (Hh_t hx) (cT 1))
    (addT hu (mulT (P2_t hx) (addT hi (mulT (Md_t hx) hr)))))
theorem col_t {r j : γ → ℕ} (hr : T r enc encNat) (hj : T j enc encNat) :
    T (fun g => col (x g) (r g) (j g)) enc encNat := by
  unfold col
  exact ComputableTidilyInPolyTime.listGetD_binary 0
    (ComputableTidilyInPolyTime.listGetD_binary (encA := encList encNat) [] (rsx_t hx) hr) hj
theorem minfuU_t {c : γ → ℕ} (hc : T c enc encNat) :
    T (fun g => min (c g) (fu (x g))) enc encUnary :=
  ComputableTidilyInPolyTime.binary_to_unary_bounded (minT hc (fuB_t hx)) (fu_t hx)
    (fun g => min_le_right _ _)
theorem tb_t {u c : γ → ℕ} (hu : T u enc encNat) (hc : T c enc encNat) :
    T (fun g => tb (x g) (u g) (c g)) enc encBool := by
  unfold tb
  exact ComputableTidilyInPolyTime.binary_testBit hu (minfuU_t hx hc)
theorem cardU_t {u : γ → ℕ} (hu : T u enc encNat) : T (fun g => cardU (x g) (u g)) enc encNat := by
  unfold cardU
  refine lenB (encA := encUnary) ?_
  refine ComputableTidilyInPolyTime.filterWithInput
    (ComputableTidilyInPolyTime.range.comp (cKU_t hx)) ?_
  exact ComputableTidilyInPolyTime.binary_testBit (hu.comp (ComputableTidilyInPolyTime.fst _ _))
    (ComputableTidilyInPolyTime.snd _ _)
theorem stj_t {t j : γ → ℕ} (ht : T t enc encNat) (hj : T j enc encNat) :
    T (fun g => stj (x g) (t g) (j g)) enc encNat := by
  unfold stj
  exact maxT ht (maxT (jr_t (Lx_t hx) hj) (Lo_t hx))
theorem jp_t {j : γ → ℕ} (hj : T j enc encNat) :
    T (fun g => (job (Lx (x g)) (j g)).1) enc encNat := (job_poly (Lx_t hx) hj).fst'
theorem cond_t {r i u t j : γ → ℕ} (hr : T r enc encNat) (hi : T i enc encNat)
    (hu : T u enc encNat) (ht : T t enc encNat) (hj : T j enc encNat) :
    T (fun g => cond (x g) (r g) (i g) (u g) (t g) (j g)) enc encBool := by
  unfold cond
  have hcol := col_t hx hr hj
  have hmA : T (fun g => decide (j g ∈ alx (x g))) enc encBool :=
    ComputableTidilyInPolyTime.decide_mem (alx_t hx) hj
  have hmap : T (fun g => (alx (x g)).map (col (x g) (r g))) enc (encList encNat) :=
    ComputableTidilyInPolyTime.mapWithInput (alx_t hx)
      (col_t (hx.comp (ComputableTidilyInPolyTime.fst _ _))
        (hr.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _))
  refine andT (andT (andT (andT (andT (andT ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact eligB_t (plx_t hx) (Lx_t hx) hj (kx_t hx)
  · exact orT (notT (ComputableTidilyInPolyTime.decide_mem (hlx_t hx) hj)) hmA
  · exact ComputableTidilyInPolyTime.binary_lt' hi (Lx_t hx).fst'
  · exact ComputableTidilyInPolyTime.binary_lt' hcol (cK_t hx)
  · exact notT (tb_t hx hu hcol)
  · exact orT (notT (ComputableTidilyInPolyTime.decide_mem hmap hcol)) hmA
  · exact ComputableTidilyInPolyTime.binary_le' (addT (stj_t hx ht hj) (jp_t hx hj))
      (minT (jd_t (Lx_t hx) hj) (Hh_t hx))
theorem jArc_t {v r i u t j : γ → ℕ} (hv : T v enc encNat) (hr : T r enc encNat)
    (hi : T i enc encNat) (hu : T u enc encNat) (ht : T t enc encNat) (hj : T j enc encNat) :
    T (fun g => jArc (x g) (v g) (r g) (i g) (u g) (t g) (j g)) enc encArc := by
  unfold jArc
  have hpow : T (fun g => 2 ^ min (col (x g) (r g) (j g)) (fu (x g))) enc encNat :=
    ComputableTidilyInPolyTime.binary_two_pow.comp (minfuU_t hx (col_t hx hr hj))
  exact (addT hv (cT 1)).prod ((idx_t hx hr hi (addT hu hpow)
    (addT (stj_t hx ht hj) (jp_t hx hj))).prod ((ComputableTidilyInPolyTime.optionSome encNat).comp hj))
theorem nextA_t {v r i u : γ → ℕ} (hv : T v enc encNat) (hr : T r enc encNat)
    (hi : T i enc encNat) (hu : T u enc encNat) :
    T (fun g => nextA (x g) (v g) (r g) (i g) (u g)) enc (encList encArc) := by
  unfold nextA
  refine ComputableTidilyInPolyTime.ite_decide
    (ComputableTidilyInPolyTime.binary_lt' (addT hi (cT 1)) (Md_t hx)) ?_
    (ComputableTidilyInPolyTime.const _)
  refine ComputableTidilyInPolyTime.cons' ?_ (ComputableTidilyInPolyTime.const _)
  exact (addT hv (cT 1)).prod ((idx_t hx hr (addT hi (cT 1)) hu (Lo_t hx)).prod
    (ComputableTidilyInPolyTime.const _))
theorem accB_t {r u : γ → ℕ} (hr : T r enc encNat) (hu : T u enc encNat) :
    T (fun g => accB (x g) (r g) (u g)) enc encBool := by
  unfold accB
  refine andT (ComputableTidilyInPolyTime.allWithInput (alx_t hx) ?_)
    (ComputableTidilyInPolyTime.binary_le' (cardU_t hx hu) (Kx_t hx))
  have hx' := hx.comp (ComputableTidilyInPolyTime.fst enc encNat)
  exact tb_t hx' (hu.comp (ComputableTidilyInPolyTime.fst _ _))
    (col_t hx' (hr.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _))
theorem accA_t {v r u : γ → ℕ} (hv : T v enc encNat) (hr : T r enc encNat) (hu : T u enc encNat) :
    T (fun g => accA (x g) (v g) (r g) (u g)) enc (encList encArc) := by
  unfold accA
  refine ComputableTidilyInPolyTime.cond (accB_t hx hr hu) ?_ (ComputableTidilyInPolyTime.const _)
  refine ComputableTidilyInPolyTime.cons' ?_ (ComputableTidilyInPolyTime.const _)
  exact (addT hv (cT 1)).prod ((addT (nS_t hx) (cT 2)).prod (ComputableTidilyInPolyTime.const _))
theorem arcsAt_t {v r i u t : γ → ℕ} (hv : T v enc encNat) (hr : T r enc encNat)
    (hi : T i enc encNat) (hu : T u enc encNat) (ht : T t enc encNat) :
    T (fun g => arcsAt (x g) (v g) (r g) (i g) (u g) (t g)) enc (encList encArc) := by
  unfold arcsAt
  have hx' := hx.comp (ComputableTidilyInPolyTime.fst enc encNat)
  have f := fun {h : γ → ℕ} (hh : T h enc encNat) => hh.comp (ComputableTidilyInPolyTime.fst enc encNat)
  refine ComputableTidilyInPolyTime.listAppend' ?_
    (ComputableTidilyInPolyTime.listAppend' (nextA_t hx hv hr hi hu) (accA_t hx hv hr hu))
  refine ComputableTidilyInPolyTime.mapWithInput ?_
    (jArc_t hx' (f hv) (f hr) (f hi) (f hu) (f ht) (ComputableTidilyInPolyTime.snd _ _))
  exact ComputableTidilyInPolyTime.filterWithInput (rangeB (lenU (Lx_t hx).snd'))
    (cond_t hx' (f hr) (f hi) (f hu) (f ht) (ComputableTidilyInPolyTime.snd _ _))
theorem arcsFrom_t {v : γ → ℕ} (hv : T v enc encNat) :
    T (fun g => arcsFrom (x g) (v g)) enc (encList encArc) := by
  unfold arcsFrom dR dI dU dT
  have hH := addT (Hh_t hx) (cT 1)
  exact arcsAt_t hx hv (divT (divT (divT hv hH) (P2_t hx)) (Md_t hx))
    (modT (divT (divT hv hH) (P2_t hx)) (Md_t hx)) (modT (divT hv hH) (P2_t hx)) (modT hv hH)
theorem injB_t {r : γ → ℕ} (hr : T r enc encNat) : T (fun g => injB (x g) (r g)) enc encBool := by
  unfold injB
  refine ComputableTidilyInPolyTime.allWithInput (alx_t hx) ?_
  have hx1 := hx.comp (ComputableTidilyInPolyTime.fst enc encNat)
  refine ComputableTidilyInPolyTime.allWithInput (alx_t hx1) ?_
  have hx2 := hx1.comp (ComputableTidilyInPolyTime.fst (encPair enc encNat) encNat)
  have hr2 := (hr.comp (ComputableTidilyInPolyTime.fst enc encNat)).comp
    (ComputableTidilyInPolyTime.fst (encPair enc encNat) encNat)
  have ha : T (fun p : (γ × ℕ) × ℕ => p.1.2) (encPair (encPair enc encNat) encNat) encNat :=
    (ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.fst _ _)
  have hb : T (fun p : (γ × ℕ) × ℕ => p.2) (encPair (encPair enc encNat) encNat) encNat :=
    ComputableTidilyInPolyTime.snd _ _
  exact orT (notT (ComputableTidilyInPolyTime.decide_eq' (col_t hx2 hr2 ha) (col_t hx2 hr2 hb)))
    (ComputableTidilyInPolyTime.decide_eq' ha hb)
theorem rootArcs_t : T (fun g => rootArcs (x g)) enc (encList encArc) := by
  unfold rootArcs
  have hx' := hx.comp (ComputableTidilyInPolyTime.fst enc encNat)
  refine ComputableTidilyInPolyTime.mapWithInput (encA := encNat) ?_ ?_
  · exact ComputableTidilyInPolyTime.filterWithInput (rangeB (lenU (rsx_t hx)))
      (injB_t hx' (ComputableTidilyInPolyTime.snd _ _))
  · exact (cT 0).prod ((idx_t hx' (ComputableTidilyInPolyTime.snd _ _) (cT 0) (cT 0)
      (Lo_t hx')).prod (ComputableTidilyInPolyTime.const _))
theorem raw_t : T (fun g => raw (x g)) enc (encList encArc) := by
  unfold raw
  refine ComputableTidilyInPolyTime.cons' ?_ (ComputableTidilyInPolyTime.listAppend' (rootArcs_t hx) ?_)
  · exact (addT (nS_t hx) (cT 1)).prod ((addT (nS_t hx) (cT 2)).prod
      (ComputableTidilyInPolyTime.const _))
  · refine ComputableTidilyInPolyTime.flatMapWithInput (rangeB (minfuU_t hx (nS_t hx))) ?_
    exact arcsFrom_t (hx.comp (ComputableTidilyInPolyTime.fst enc encNat))
      (ComputableTidilyInPolyTime.snd _ _)
end
theorem dg_poly : ComputableInPolyTime dg encIn (encList encArc) := by
  unfold dg
  refine ComputableInPolyTime.eraseDupsByWithInput
    (ComputableInPolyTime.of_tidy (raw_t (x := fun d => d) ComputableTidilyInPolyTime.id')) ?_
  exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_eq'
    ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.fst _ _))
    (ComputableTidilyInPolyTime.snd _ _))
end CoordBoundaries.Throughput.M2.DAG
end


