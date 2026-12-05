-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelIneAbProof.eq_one_of_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:11:42.347302+00:00
-- url     : https://prove2.me/submissions/3b84aefb-2d9b-4051-b16e-c2b60eb9cc7c

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ec.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationInequalityAbelian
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
open scoped commutatorElement
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelIneAbProof
theorem solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (hs : f.IsSemisimple)
    (hc : f.charpoly = (X - 1) ^ Module.finrank ℂ V) : f = 1 := by
  have h1 : (f - 1) ^ Module.finrank ℂ V = 0 := by
    have := LinearMap.aeval_self_charpoly f
    rw [hc] at this
    simpa using this
  have h2 : (f - 1).IsSemisimple :=
    Module.End.IsSemisimple.sub_of_commute (Commute.one_right _) hs Module.End.isSemisimple_id
  exact sub_eq_zero.mp (Module.End.eq_zero_of_isNilpotent_isSemisimple ⟨_, h1⟩ h2)
