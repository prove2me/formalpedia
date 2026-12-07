-- Prove2me | Definitions.hex_29.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCutOperatorsMirabolicFinitePlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCutOperatorsMirabolicFinitePlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:08.997484+00:00
-- url     : https://prove2.me/theorems/2918d0df-cac2-555d-9ed2-83e445a8c9cc
-- title:
--   Exists Cut Operators Mirabolic Finite Places
-- statement:
--   Definitions and structural lemmas for Exists Cut Operators Mirabolic Finite Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCutOperatorsMirabolicFinitePlaces.lean

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_eb.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerIndicatorCutMulOpenSubgroupStatement
import Definitions.hex_bc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerCutInductionStepOfOpenSubgroupStatement
import Definitions.hex_82.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCutoffsOfRestrictionCutoffsStatement
import Definitions.hex_36.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceStandardCharLocallyConstantNontrivialStatement
import Definitions.hex_95.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCellFiniteUnionLocalDoubleCosetsStatement
import Definitions.hex_53.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositeCutOperatorsProductLocalCellsMirabolicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
namespace GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin GlobalTheory.SmGL
end GlobalTheory.JSW.Cut


