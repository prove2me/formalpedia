-- Prove2me | solution 1 for Auto.doubledEndpoint_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:58:09.565669+00:00
-- url     : https://prove2.me/submissions/50a62876-ec6e-44d7-8552-ad741cd5649f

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
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {J k : ℕ} (N : Fin (J + 1) → ℕ)
    (hN : StrictMono N) (e : Fin k → Fin J)
    (hgap : ∀ i j, i < j → (e i).val + 1 < (e j).val) :
    StrictMono (doubledEndpoint N e) := by
  intro q q' hqq'
  have hq : 2 * q.divNat.val + q.val % 2 = q.val := by
    simpa [Fin.divNat] using Nat.div_add_mod q.val 2
  have hq' : 2 * q'.divNat.val + q'.val % 2 = q'.val := by
    simpa [Fin.divNat] using Nat.div_add_mod q'.val 2
  have hmod : q.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hmod' : q'.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hdiv : q.divNat.val ≤ q'.divNat.val := by omega
  unfold doubledEndpoint
  by_cases hsame : q.divNat = q'.divNat
  · have hmods : q.val % 2 < q'.val % 2 := by omega
    have hqzero : q.val % 2 = 0 := by omega
    have hq'one : q'.val % 2 = 1 := by omega
    simp only [hqzero, hq'one, reduceIte, gt_iff_lt]
    apply hN
    rw [hsame]
    exact Fin.castSucc_lt_succ
  · have hdiv' : q.divNat < q'.divNat := lt_of_le_of_ne hdiv hsame
    have hegap : (e q.divNat).val + 1 < (e q'.divNat).val := hgap _ _ hdiv'
    have hpos : (e q.divNat).succ < (e q'.divNat).castSucc := by
      exact hegap
    apply hN
    apply lt_of_le_of_lt
    · split
      · exact Fin.castSucc_le_succ _
      · exact le_rfl
    · apply lt_of_lt_of_le hpos
      split
      · exact le_rfl
      · exact Fin.castSucc_le_succ _
end Auto
