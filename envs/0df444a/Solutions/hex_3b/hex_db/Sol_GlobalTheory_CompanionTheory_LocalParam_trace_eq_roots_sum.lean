-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalParam.trace_eq_roots_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:09:47.38086+00:00
-- url     : https://prove2.me/submissions/fff2c892-c22b-48b2-b904-f7ca0ee3b202

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup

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
theorem solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) : LinearMap.trace ℂ V f = f.charpoly.roots.sum := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ V) f,
    Matrix.trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
