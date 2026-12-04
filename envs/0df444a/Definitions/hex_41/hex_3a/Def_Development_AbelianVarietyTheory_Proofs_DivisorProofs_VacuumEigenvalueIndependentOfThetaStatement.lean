-- Prove2me | Definitions.hex_41.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenvalueIndependentOfThetaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenvalueIndependentOfThetaStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T21:06:07.564642+00:00
-- url     : https://prove2.me/theorems/413afcdb-8b89-5de2-9c88-a91af2727db6
-- title:
--   Vacuum Eigenvalue Independent Of Theta Statement
-- statement:
--   Definitions and structural lemmas for Vacuum Eigenvalue Independent Of Theta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumEigenvalueIndependentOfThetaStatement.lean

import Mathlib
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenvalueIndependentOfTheta
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny


