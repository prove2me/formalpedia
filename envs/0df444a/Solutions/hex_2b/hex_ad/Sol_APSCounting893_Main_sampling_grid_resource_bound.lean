-- Prove2me | solution 1 for APSCounting893.Main.sampling_grid_resource_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:38:36.701241+00:00
-- url     : https://prove2.me/submissions/5e9a9fa2-ffb7-4491-b037-fc89bd4146e1

import Theorems.hex_5e.hex_1e.Thm_APSCounting893_Main_sampled_resultant_degree_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace APSCounting893.Main

lemma sampling_grid_resource_bound_proof (I : ReducedCircuit) :
    ∃ k : ℕ, samplingGridSize I = 2^k ∧
      48 * sourceDStar I.n I.rawMap.d < samplingGridSize I ∧
      k ≤ polyBound 40 2 I.C.encode.length := by
  let p := polyBound 32 2 I.C.encode.length
  let D := sourceDStar I.n I.rawMap.d
  let k := Nat.log2 (48*D)+1
  have hDegree : D ≤ 2^p := (sampled_resultant_degree_bound I (fun _ => 0)).2
  have hd : 0 < I.rawMap.d := by
    change 0 < max 2 (Finset.univ.sup (outputFormalDegree I.C))
    omega
  have hD : 0 < D := by
    change 0 < (I.n+(I.n+1)+1)*(2*(I.n+(I.n+1))+1)*
      I.rawMap.d^(I.n+(I.n+1))
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos hd)
  have hUpper : 48*D ≤ 2^(p+6) := by
    calc
      48*D ≤ 64*(2^p) := Nat.mul_le_mul (by decide) hDegree
      _ = 2^(p+6) := by rw [pow_add]; omega
  have hLog : Nat.log2 (48*D) ≤ p+6 := by
    have hNext : 2^(p+6) < 2^(p+7) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have h := (Nat.log2_lt (by omega : 48*D ≠ 0)).mpr (hUpper.trans_lt hNext)
    omega
  have hK : k ≤ polyBound 40 2 I.C.encode.length := by
    have hOne : 1 ≤ (I.C.encode.length+1)^2 :=
      Nat.one_le_pow _ _ (by omega)
    dsimp [k,p,polyBound] at *
    omega
  refine ⟨k,rfl,?_,hK⟩
  exact Nat.lt_log2_self

end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution (I : ReducedCircuit) :
    ∃ k : ℕ, samplingGridSize I = 2^k ∧
      48 * sourceDStar I.n I.rawMap.d < samplingGridSize I ∧
      k ≤ polyBound 40 2 I.C.encode.length := by
  exact sampling_grid_resource_bound_proof I
