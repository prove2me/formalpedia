-- Prove2me | solution 1 for HKOT23.BHH.spectralSupport_factorization
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:30:27.278513+00:00
-- url     : https://prove2.me/submissions/10decfe8-e87b-4724-9ec3-1d7d576f3352

import Definitions.hex_21.hex_7a.Def_HKOT23Verified_HKOT23BHHFrameSupport
import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    ∃ R : Matrix I I ℂ,A*R=HKOT23.BHH.spectralSupport A hA := by
  classical
  let F := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))
  let R := Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ)⁻¹)
  let S := Matrix.diagonal (fun i => if hA.eigenvalues i=0 then (0:ℂ) else 1)
  have hDR : D*R=S := by
    dsimp only [D,R,S]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : hA.eigenvalues i=0
    · simp [hi]
    · have hiC : (hA.eigenvalues i:ℂ) ≠ 0 := by exact_mod_cast hi
      simp [hi,hiC]
  have hspec : A=F D := hA.spectral_theorem
  refine ⟨F R,?_⟩
  change A*F R=F S
  calc
    _ = F D*F R := congrArg (fun X => X*F R) hspec
    _ = F (D*R) := (F.map_mul' D R).symm
    _ = _ := congrArg F hDR
