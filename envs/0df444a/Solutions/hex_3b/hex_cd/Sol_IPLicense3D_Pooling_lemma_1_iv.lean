-- Prove2me | solution 1 for IPLicense3D.Pooling.lemma_1_iv
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:53.5824+00:00
-- url     : https://prove2.me/submissions/182c130e-1a35-4911-b827-090f5433660e

import Mathlib
import Definitions.hex_1a.hex_1e.Def_IPLicense3D_Pooling_Model

open IPLicense3D.Pooling IPLicense3D.Pooling.Model

theorem solution {n : ℕ} (M : Model n) (hM : M.Standing) (i : Fin n) (f r : ℝ) (hr : 0 ≤ r) :
    deriv (fun l => deriv (fun r' => M.surplusL l f r') r) (M.lam i) < 0 := by
  obtain ⟨hh, _, hp, hk, _, he, _, hz, hlam⟩ := hM
  have hi := hlam i
  have hrp := add_pos_of_nonneg_of_pos hr hp
  let d := Real.sqrt (2 * M.h) * (1 / (2 * Real.sqrt (r + M.p)))
  have hd : 0 < d := by unfold d; positivity
  -- Differentiate the marginal royalty cost with respect to demand.
  have dl := hasDerivAt_id' (M.lam i)
  have dt := dl.mul_const M.ellA
  have ds := (dt.sqrt (mul_pos hi he).ne').const_mul M.z
  have dh := (dt.fun_add ds).const_mul M.h
  have dk := ((Real.hasDerivAt_sqrt hi.ne').const_mul d).mul_const (Real.sqrt M.kA)
  have dm := ((dh.fun_add dk).fun_add dl).neg
  refine lt_of_eq_of_lt (dm.congr_of_eventuallyEq ?_).deriv (neg_neg_of_pos (by positivity))
  -- Identify the royalty derivative throughout a neighborhood of the buyer's demand.
  filter_upwards [lt_mem_nhds hi] with l hl
  have dr := (hasDerivAt_id' r).add_const M.p
  have da := ((dr.const_mul M.h).mul_const
    (l * M.ellA + M.z * Real.sqrt (l * M.ellA))).const_add f
  have db := (((dr.sqrt hrp.ne').const_mul (Real.sqrt (2 * M.h))).mul_const
    (Real.sqrt l)).mul_const (Real.sqrt M.kA)
  have dc := ((da.fun_add db).fun_add (dr.mul_const l)).const_sub
    (costTF M.h M.w M.kT M.ellT M.z l)
  have h2 : 0 ≤ 2 * M.h := by positivity
  simpa only [surplusL, surplusF, costAF, Real.sqrt_mul' _ hk.le, Real.sqrt_mul' _ hl.le,
    Real.sqrt_mul h2, d, Pi.neg_apply, mul_one, one_mul] using dc.deriv
