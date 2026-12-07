-- Prove2me | Definitions.hex_58.hex_55.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FinLevel
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_FinLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:21.285891+00:00
-- url     : https://prove2.me/theorems/58552887-2136-5d0b-88f0-557fa3f8b957
-- title:
--   Fin Level
-- statement:
--   Definitions and structural lemmas for Fin Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FinLevel.lean

import Definitions.hex_5c.hex_60.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThetaBox
import Definitions.hex_ad.hex_c3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecondFromFirstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GroundTheory.Automorphic.GJMatrix GroundTheory.Global GlobalTheory.HeisSchA
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
variable (F) in

def epsF : AF F := mk 0 1
end GlobalTheory.ThK.Dbl
end


