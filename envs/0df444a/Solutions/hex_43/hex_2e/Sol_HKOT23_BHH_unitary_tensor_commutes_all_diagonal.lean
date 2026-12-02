-- Prove2me | solution 1 for HKOT23.BHH.unitary_tensor_commutes_all_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:53:09.704277+00:00
-- url     : https://prove2.me/submissions/98a6d607-c2d9-4fe7-90e8-a14fe820c50d

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem tensorPower_diagonal {d : ℕ} (z : Fin d → ℂ) (r : ℕ) :
    tensorPower (Matrix.diagonal z) r=Matrix.diagonal (fun w : Fin r → Fin d => ∏ k,z (w k)) := by
  classical
  ext i j
  by_cases hij : i=j
  · subst j
    simp [tensorPower]
  · have hne : ∃ k,i k ≠ j k := by
      by_contra! h
      exact hij (funext h)
    obtain ⟨k,hk⟩ := hne
    rw [Matrix.diagonal_apply_ne _ hij]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne _ hk)

theorem circle_coe_range_infinite : (Set.range (fun z : Circle => (z:ℂ))).Infinite := by
  letI : Infinite (Set.Ioc (-Real.pi) Real.pi) := Set.Ioc.infinite (by linarith [Real.pi_pos])
  letI : Infinite Circle := Infinite.of_injective Circle.argEquiv.symm Circle.argEquiv.symm.injective
  exact Set.infinite_range_of_injective Circle.coe_injective

theorem diagonal_mem_unitary_of_norm {d : ℕ} (z : Fin d → ℂ) (hz : ∀ i,‖z i‖=1) :
    Matrix.diagonal z ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  classical
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  have he (i : Fin d) : z i*star (z i)=1 := by
    change z i*(starRingEnd ℂ) (z i)=1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  simp only [Pi.mul_apply,Pi.star_apply,he,Matrix.diagonal_one]



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)

theorem solution {d r : ℕ}
    (T : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ)
    (hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,tensorPower U.val r*T=T*tensorPower U.val r)
    (z : Fin d → ℂ) :
    tensorPower (Matrix.diagonal z) r*T=T*tensorPower (Matrix.diagonal z) r := by
  classical
  rw [HKOT23.BHH.tensorPower_diagonal]
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  let p : MvPolynomial (Fin d) ℂ :=
    (∏ k : Fin r,MvPolynomial.X (i k))*MvPolynomial.C (T i j)-
      MvPolynomial.C (T i j)*(∏ k : Fin r,MvPolynomial.X (j k))
  have hp : p=0 := by
    apply MvPolynomial.funext_set (fun _ : Fin d => Set.range (fun w : Circle => (w:ℂ)))
      (fun _ => HKOT23.BHH.circle_coe_range_infinite)
    intro x hx
    have hnorm (a : Fin d) : ‖x a‖=1 := by
      obtain ⟨w,hw⟩ := hx a (Set.mem_univ _)
      rw [← hw]
      exact w.norm_coe
    have hh := congrArg (fun M : Matrix (Fin r → Fin d) (Fin r → Fin d) ℂ => M i j)
      (hT ⟨Matrix.diagonal x,HKOT23.BHH.diagonal_mem_unitary_of_norm x hnorm⟩)
    simp only [HKOT23.BHH.tensorPower_diagonal,Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
    simpa only [p,map_sub,map_mul,map_prod,MvPolynomial.eval_X,MvPolynomial.eval_C,map_zero] using
      sub_eq_zero.mpr hh
  have he := congrArg (MvPolynomial.eval z) hp
  simp only [p,map_sub,map_mul,map_prod,MvPolynomial.eval_X,MvPolynomial.eval_C,map_zero] at he
  exact sub_eq_zero.mp he
