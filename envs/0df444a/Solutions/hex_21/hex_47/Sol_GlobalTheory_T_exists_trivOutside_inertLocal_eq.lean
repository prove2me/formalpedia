-- Prove2me | solution 1 for GlobalTheory.T.exists_trivOutside_inertLocal_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:48.295073+00:00
-- url     : https://prove2.me/submissions/ad4b2c55-50b7-4c63-a4c3-06d1bdaf4ceb

import Mathlib
import Definitions.hex_e5.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertLocalEq
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsCharacterEigenvectorOfCommutingRepresentat
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_d6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosetsStatement
import Definitions.hex_7a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegralStatement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosetsStatement
import Definitions.hex_f8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertLocalEqStatement
import Theorems.hex_14.hex_26.Thm_GlobalTheory_InertLocSurj_exists_trivOutside_loc_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.UG
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (w : HeightOneSpectrum (𝓞 L)) (Dv : InertDatum L n v w), ∀ y : GL (Fin n) (w.adicCompletion L), y ∈ GU Dv.σw n → ∃ x : GAf L n, TrivOutside {v} x ∧ Dv.loc x = y := by
  first | exact @GlobalTheory.InertLocSurj.exists_trivOutside_loc_eq | exact GlobalTheory.InertLocSurj.exists_trivOutside_loc_eq | (intros; apply GlobalTheory.InertLocSurj.exists_trivOutside_loc_eq <;> assumption)
