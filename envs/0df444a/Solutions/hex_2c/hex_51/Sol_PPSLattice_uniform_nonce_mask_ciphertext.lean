-- Prove2me | solution 1 for PPSLattice.uniform_nonce_mask_ciphertext
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:34:10.190523+00:00
-- url     : https://prove2.me/submissions/7c84d15c-3b69-4764-920f-3ecb5a9f043e

import Definitions.hex_fa.hex_03.Def_PPSLattice_xorStr
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

private def xorBitEquiv (n : ℕ) (mask : Str) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun f i := xor (mask.getD i.val false) (f i)
  invFun f i := xor (mask.getD i.val false) (f i)
  left_inv f := by
    funext i
    change xor (mask.getD i.val false) (xor (mask.getD i.val false) (f i)) = f i
    cases mask.getD i.val false <;> cases f i <;> rfl
  right_inv f := by
    funext i
    change xor (mask.getD i.val false) (xor (mask.getD i.val false) (f i)) = f i
    cases mask.getD i.val false <;> cases f i <;> rfl

private theorem uniform_map_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp
  · intro i hi
    have hne : x ≠ e i := fun h => hi (by rw [h, e.symm_apply_apply])
    simp [hne]

private theorem xorStr_ofFn (mask : Str) (n : ℕ) (h : mask.length = n) (f : Fin n → Bool) :
    xorStr mask (List.ofFn f) = List.ofFn (xorBitEquiv n mask f) := by
  apply List.ext_getElem
  · simp [xorStr,h]
  · intro i hi hj
    have hiMask : i < mask.length := by simpa [h] using hj
    simp only [xorStr, List.getElem_zipWith, List.getElem_ofFn, xorBitEquiv, Equiv.coe_fn_mk]
    rw [List.getD_eq_getElem _ _ hiMask]

/-- XOR with any fixed mask preserves the uniform distribution on words of the same width. -/
theorem uniformDist_map_xorStr (mask : Str) (n : ℕ) (h : mask.length = n) :
    (AvgPHETH.uniformDist n).map (xorStr mask) = AvgPHETH.uniformDist n := by
  unfold AvgPHETH.uniformDist
  calc
    _ = ((PMF.uniformOfFintype (Fin n → Bool)).map (xorBitEquiv n mask)).map List.ofFn := by
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext f
      exact xorStr_ofFn mask n h f
    _ = _ := by rw [uniform_map_equiv]

theorem uniformDist_support_length {n : ℕ} {w : Str} (hw : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  unfold AvgPHETH.uniformDist at hw
  rw [PMF.support_map] at hw
  obtain ⟨f,_,h⟩ := hw
  rw [← h, List.length_ofFn]

/-- A fresh uniform payload remains uniform under masks that depend on a separately
sampled uniform nonce. This is the final uniform-ciphertext step in both PPS hybrids. -/
theorem _root_.solution (lam L : ℕ) (mask : Str → Str)
    (hMask : ∀ t : Str, t.length = lam → (mask t).length = L) :
    ((AvgPHETH.uniformDist lam).bind fun t =>
      (AvgPHETH.uniformDist L).map fun data => BeyondDS.tup [t, xorStr (mask t) data]) =
    ((AvgPHETH.uniformDist lam).bind fun t =>
      (AvgPHETH.uniformDist L).map fun data => BeyondDS.tup [t, data]) := by
  apply PMF.ext
  intro ciphertext
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro t
  by_cases ht : t ∈ (AvgPHETH.uniformDist lam).support
  · have hwidth := hMask t (uniformDist_support_length ht)
    have hdist :
        (AvgPHETH.uniformDist L).map (fun data => BeyondDS.tup [t, xorStr (mask t) data]) =
          (AvgPHETH.uniformDist L).map (fun data => BeyondDS.tup [t, data]) := by
      calc
        _ = ((AvgPHETH.uniformDist L).map (xorStr (mask t))).map
              (fun data => BeyondDS.tup [t, data]) := by simp only [PMF.map_comp, Function.comp_def]
        _ = _ := by rw [uniformDist_map_xorStr _ _ hwidth]
    rw [hdist]
  · have hz : AvgPHETH.uniformDist lam t = 0 := not_not.mp (by
      simpa only [PMF.mem_support_iff] using ht)
    simp only [hz, zero_mul]

end PPSLattice

#print axioms solution
