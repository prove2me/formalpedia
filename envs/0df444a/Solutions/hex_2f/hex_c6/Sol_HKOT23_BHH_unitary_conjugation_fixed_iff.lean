-- Prove2me | solution 1 for HKOT23.BHH.unitary_conjugation_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:36.703604+00:00
-- url     : https://prove2.me/submissions/3aedddb8-4c9b-47dd-a611-37cc9b4edcc9

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (tensorPower)
theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (A M : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    A*M*A.conjTranspose=M ↔ A*M=M*A := by
  have hL : A.conjTranspose*A=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hA)
  have hR : A*A.conjTranspose=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hA)
  constructor
  · intro h
    calc
      A*M = A*M*(A.conjTranspose*A) := by rw [hL,mul_one]
      _ = (A*M*A.conjTranspose)*A := by simp only [Matrix.mul_assoc]
      _ = M*A := congrArg (fun B : Matrix I I ℂ => B*A) h
  · intro h
    calc
      A*M*A.conjTranspose = (M*A)*A.conjTranspose := congrArg (fun B : Matrix I I ℂ => B*A.conjTranspose) h
      _ = M := by rw [Matrix.mul_assoc,hR,mul_one]
