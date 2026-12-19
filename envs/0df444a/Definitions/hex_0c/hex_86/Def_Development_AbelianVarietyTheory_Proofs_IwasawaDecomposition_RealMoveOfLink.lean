-- Prove2me | Definitions.hex_0c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealMoveOfLink
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealMoveOfLink
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T07:34:09.977073+00:00
-- url     : https://prove2.me/theorems/0c86c2fc-667b-5f40-b6f6-532adbf2d3e7
-- title:
--   Real Move Of Link
-- statement:
--   Definitions and structural lemmas for Real Move Of Link, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RealMoveOfLink.lean

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_be.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesCoefficientFieldFiniteGroupEqStatement
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFramesLatticesModelsAgreeStatement
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedConstructionStatesCharactersAgreeStatement
import Definitions.hex_33.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFiniteGroupsLevelsCorrespondStatement
import Definitions.hex_41.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesTuplePlacesOverFixedCharacterPrimeStatement
import Definitions.hex_93.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFockPolynomialsAgreeStatement
import Definitions.hex_3f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalFormsLinkedConstructionStatesIdentifiedStatement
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
namespace GlobalTheory.HeightCounting.SerMove
end GlobalTheory.HeightCounting.SerMove


