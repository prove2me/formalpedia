-- Prove2me | Definitions.hex_d5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacedBesselPairIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacedBesselPairIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:57:50.958205+00:00
-- url     : https://prove2.me/theorems/d584b521-cae9-52ee-abb4-9a36a44348b7
-- title:
--   Placed Bessel Pair Identity
-- statement:
--   Definitions and structural lemmas for Placed Bessel Pair Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlacedBesselPairIdentity.lean

import Mathlib
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacedP
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterAdelicUnitaryGroupFinitePartScalarStatement
import Definitions.hex_d6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseMovesVectorZStatement
import Definitions.hex_9c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowLevelIntegralTwistStatement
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
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
noncomputable section
namespace GlobalTheory.MiTop
end GlobalTheory.MiTop
end


