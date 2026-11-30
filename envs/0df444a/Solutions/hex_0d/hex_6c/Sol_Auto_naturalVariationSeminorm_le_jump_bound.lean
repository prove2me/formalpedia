-- Prove2me | solution 1 for Auto.naturalVariationSeminorm_le_jump_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:07:48.053922+00:00
-- url     : https://prove2.me/submissions/4471ed43-761d-47c3-88ef-68cf0ff171ec

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_e1.hex_54.Thm_Auto_chain_variation_rpow_bound
public import Theorems.hex_7d.hex_50.Thm_Auto_ennreal_chain_root_le_of_real_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {B : Type*} [SeminormedAddCommGroup B]
    (a : ℕ → B) {r0 D r : ℝ} (hr0 : 2 ≤ r0) (hD : 0 ≤ D) (hr : r0 < r)
    (hjump : ∀ (L : ℕ), 1 ≤ L → ∀ (M : Fin (L + 1) → ℕ),
      StrictMono M → (∀ q, 0 < M q) →
      (∑ q : Fin L, ‖a (M q.succ) - a (M q.castSucc)‖ ^ (2 : ℕ)) ≤
        D * (L : ℝ) ^ (1 - 2 / r0)) :
    naturalVariationSeminorm a r ≤
      (ENNReal.ofReal ((2 ^ (1 - 1 / r0) * √D) ^ r * (r / (r - r0)))) ^ r⁻¹ := by
  have hr0pos : 0 < r0 := by linarith
  have hrpos : 0 < r := lt_trans hr0pos hr
  unfold naturalVariationSeminorm
  apply iSup_le
  intro J
  apply iSup_le
  intro N
  exact ennreal_chain_root_le_of_real_bound a N.1 hrpos
    (chain_variation_rpow_bound a N.1 N.2.1 N.2.2 hr0 hD hr hjump)
end Auto
