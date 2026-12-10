-- Prove2me | Definitions.hex_e2.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOSplitPlacesSchrodingerModelSum
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOSplitPlacesSchrodingerModelSum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T16:02:14.695033+00:00
-- url     : https://prove2.me/theorems/e262a83b-8eb8-5e81-b7cf-b55052fef9c5
-- title:
--   Is Theta Fun OSplit Places Schrodinger Model Sum
-- statement:
--   Definitions and structural lemmas for Is Theta Fun OSplit Places Schrodinger Model Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsThetaFunOSplitPlacesSchrodingerModelSum.lean

import Mathlib
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ProdDat
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_f9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaFunOPlaceModelApply
import Definitions.hex_05.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunSplitPlaceSchroedingerModel
import Definitions.hex_5c.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsLatInd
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LocMod GlobalTheory.SplitWeil ValuativeRel
namespace GlobalTheory.PlaceSumTheta
end GlobalTheory.PlaceSumTheta


