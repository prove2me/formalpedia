-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LocalParam.trace_eq_roots_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:49.659857+00:00
-- url     : https://prove2.me/submissions/e7b5048b-a4e5-4410-827e-70bb60a23951

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam
namespace GlobalTheory.CompanionTheory.LocalParam
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) : LinearMap.trace ℂ V f = f.charpoly.roots.sum := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ V) f,
    Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
end GlobalTheory.CompanionTheory.LocalParam
