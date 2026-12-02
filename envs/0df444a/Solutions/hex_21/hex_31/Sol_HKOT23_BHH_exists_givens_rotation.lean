-- Prove2me | solution 1 for HKOT23.BHH.exists_givens_rotation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:24.221195+00:00
-- url     : https://prove2.me/submissions/47f56249-a58d-4e82-90ea-ec9528ba0f60

import Definitions.hex_a7.hex_24.Def_HKOT23Verified_HKOT23GivensRotation
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix

namespace HKOT23.BHH



theorem givensRaw_mul_star (a b : ℂ) :
    givensRaw a b*star (givensRaw a b)=
      ((Complex.normSq a+Complex.normSq b : ℝ):ℂ) • (1:Matrix Bool Bool ℂ) := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply,Fintype.sum_bool,Matrix.star_apply,givensRaw,
      Matrix.one_apply,Complex.ofReal_add,Complex.normSq_eq_conj_mul_self,
      Complex.star_def] <;> ring



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution (a b : ℂ) :
    ∃ U : Matrix.unitaryGroup Bool ℂ,
      (U.val*ᵥ(fun t => if t then b else a)) true=0 := by
  classical
  by_cases hab : a=0 ∧ b=0
  · refine ⟨1,?_⟩
    simp [hab.2]
  · let r : ℝ := Real.sqrt (Complex.normSq a+Complex.normSq b)
    have hs : 0 < Complex.normSq a+Complex.normSq b := by
      have ha := Complex.normSq_nonneg a
      have hb := Complex.normSq_nonneg b
      have he : Complex.normSq a+Complex.normSq b ≠ 0 := by
        intro he
        apply hab
        constructor <;> apply Complex.normSq_eq_zero.mp <;> linarith
      exact lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm he)
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
    have hrc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hr2 : ((r:ℂ))^2=((Complex.normSq a+Complex.normSq b : ℝ):ℂ) := by
      exact_mod_cast Real.sq_sqrt (le_of_lt hs)
    let M : Matrix Bool Bool ℂ := (r:ℂ)⁻¹ • HKOT23.BHH.givensRaw a b
    have hM : M ∈ Matrix.unitaryGroup Bool ℂ := by
      apply Matrix.mem_unitaryGroup_iff.mpr
      change M*star M=1
      simp only [M,star_smul,Matrix.smul_mul,Matrix.mul_smul,HKOT23.BHH.givensRaw_mul_star,
        map_inv₀,Complex.conj_ofReal,smul_smul]
      have hstar : star ((r:ℂ)⁻¹)=(r:ℂ)⁻¹ := by simp
      rw [hstar]
      rw [← hr2]
      have he : (r:ℂ)⁻¹*((r:ℂ)⁻¹*(r:ℂ)^2)=1 := by field_simp
      rw [he,one_smul]
    refine ⟨⟨M,hM⟩,?_⟩
    simp [M,Matrix.mulVec,dotProduct,Fintype.sum_bool,HKOT23.BHH.givensRaw]
    ring
