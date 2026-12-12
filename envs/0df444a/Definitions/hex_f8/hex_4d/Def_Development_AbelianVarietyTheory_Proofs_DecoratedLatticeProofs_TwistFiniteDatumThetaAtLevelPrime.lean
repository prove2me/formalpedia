-- Prove2me | Definitions.hex_f8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistFiniteDatumThetaAtLevelPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistFiniteDatumThetaAtLevelPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:27:14.968929+00:00
-- url     : https://prove2.me/theorems/f84d784d-78c0-5bd8-9e6b-0a7d27383621
-- title:
--   Twist Finite Datum Theta At Level Prime
-- statement:
--   Definitions and structural lemmas for Twist Finite Datum Theta At Level Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistFiniteDatumThetaAtLevelPrime.lean

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_1a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PutInSplitPlacesDatumProductOnHalfStatement
import Definitions.hex_7a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartBasePointsLevelDatumEqLocalProdStatement
import Definitions.hex_de.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralCoordinateVectorsChainSpaceSelfDualStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
namespace GlobalTheory.AdForm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.AdForm
end


