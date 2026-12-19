-- Prove2me | Definitions.hex_1b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTauFamily
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTauFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T23:54:38.658207+00:00
-- url     : https://prove2.me/theorems/1b54a75a-4028-59bf-99a9-2af0750c66d7
-- title:
--   Exists Tau Family
-- statement:
--   Definitions and structural lemmas for Exists Tau Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTauFamily.lean

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KeepSideBMtVPlaces
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBTies
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
import Definitions.hex_53.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharactersTypePlacesEqLocalComponents
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameCharEqOfTameRepCongrStatement
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
import Definitions.hex_75.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstTwistCharacterEqLadicHeckeCharacter
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
end


