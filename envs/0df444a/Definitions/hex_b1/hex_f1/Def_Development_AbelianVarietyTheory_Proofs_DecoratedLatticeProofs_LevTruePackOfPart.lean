-- Prove2me | Definitions.hex_b1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevTruePackOfPart
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevTruePackOfPart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:50:20.371714+00:00
-- url     : https://prove2.me/theorems/b1f1b0a2-ba42-5e70-bc48-7e7292d84dea
-- title:
--   Lev True Pack Of Part
-- statement:
--   Definitions and structural lemmas for Lev True Pack Of Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevTruePackOfPart.lean

import Mathlib
import Definitions.hex_97.hex_11.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_cc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTypePlacesOfLevCh
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CornerCoordinateAutomatic
import Definitions.hex_4a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EZeroNe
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt GlobalTheory.MiS GlobalTheory.Fam GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Fam.ColTest
end GlobalTheory.Fam.ColTest
end


