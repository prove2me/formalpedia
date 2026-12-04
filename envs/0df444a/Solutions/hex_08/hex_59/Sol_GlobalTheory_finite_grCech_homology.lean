-- Prove2me | solution 1 for GlobalTheory.finite_grCech_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:46:58.011089+00:00
-- url     : https://prove2.me/submissions/3d8353b6-54cc-4938-b5a6-7a78d911c109

import Mathlib
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_de.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteCechHomologyOfFiniteCubeHomology
import Definitions.hex_99.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinitePieceOfPolyGradedSMul
import Definitions.hex_18.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteHomologyCubeComplexGradedModuleStatement
import Definitions.hex_4b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FiniteGrCechHomology
import Theorems.hex_b3.hex_87.Thm_GlobalTheory_T_finite_homology_cubeComplex_gradedModule
import Theorems.hex_98.hex_ac.Thm_GlobalTheory_finite_cechHomology_of_finite_cubeHomology
import Theorems.hex_2d.hex_8a.Thm_GlobalTheory_finite_piece_of_polyGradedSMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits DirectSum MvPolynomial TensorProduct GlobalTheory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (R : Type) [CommRing R]
    [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M] [Module (MvPolynomial ι R) M]
    [IsScalarTower R (MvPolynomial ι R) M] (ℳ : ℤ → Submodule R M) [PolyGradedSMul ι ℳ]
    [Decomposition ℳ], Module.Finite (MvPolynomial ι R) M →
      ∀ n p, Module.Finite R ((cechComplex (grCube ι ℳ n)).homology p) := by
  intro ι _ _ R _ _ M _ _ _ _ ℳ _ _ hM n p
  have h₀ : Module.Finite R (ℳ n) := finite_piece_of_polyGradedSMul ι R M ℳ hM n
  have h₁ : Module.Finite R ((grCube ι ℳ n).obj ∅) :=
    Module.Finite.equiv (homLocEmptyEquiv ι ℳ n)
  exact finite_cechHomology_of_finite_cubeHomology ι R (grCube ι ℳ n) h₁
    (GlobalTheory.T.finite_homology_cubeComplex_gradedModule ι R M ℳ hM n) p
end GlobalTheory
