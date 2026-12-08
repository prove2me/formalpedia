-- Prove2me | Definitions.hex_55.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorOPerm
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorOPerm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T03:07:51.063388+00:00
-- url     : https://prove2.me/theorems/555f0162-d660-5787-9cba-4329410561f2
-- title:
--   Pure Tensor OPerm
-- statement:
--   Definitions and structural lemmas for Pure Tensor OPerm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PureTensorOPerm.lean

import Mathlib
import Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsStepVecOfIff
import Definitions.hex_23.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaInnerFockProductEqProdRealPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.StepData (XIx Ix latOf box LatFrame)
open GlobalTheory.LocMod (GAt PinGBy ofSplit MovedTo)
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (CharUnramAt)
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastPair lastKer)
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedLocalFrameSequences (IsFockOver StepsAll vec atW IsMoved InAt InvOnUnits IsBesFrame IsJacFrame FrameMapsPrefix jacLat ptBF ptFB)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RouteCompare
noncomputable section
namespace GlobalTheory.FockOrder
variable {D : D7}
variable {V : HSp D} {S : D.what₂.Tau → SPar}
section Main
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
end Main
end GlobalTheory.FockOrder
end


