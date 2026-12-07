-- Prove2me | Definitions.hex_96.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PartsRowOfEigensystemIndexGoodCharacters
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PartsRowOfEigensystemIndexGoodCharacters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:19.99949+00:00
-- url     : https://prove2.me/theorems/965af2d0-595f-52a8-b5d1-30ecb54055bb
-- title:
--   Parts Row Of Eigensystem Index Good Characters
-- statement:
--   Definitions and structural lemmas for Parts Row Of Eigensystem Index Good Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PartsRowOfEigensystemIndexGoodCharacters.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasEigEigOfType
import Definitions.hex_a8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSphericalEigensystemFirstLiftBaseLevelStatement
import Definitions.hex_63.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqOfMemISup
import Definitions.hex_02.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdPsiOfStdFrame
import Definitions.hex_09.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrtLeHPartOfCarries
import Definitions.hex_a2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrtWLeHPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.Mem.R3
end GlobalTheory.Mem.R3
end


