-- Prove2me | Definitions.hex_d8.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunFamiliesSameHeisenbergInnerEqSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunFamiliesSameHeisenbergInnerEqSmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:02:11.434585+00:00
-- url     : https://prove2.me/theorems/d889c667-9e4b-570d-aeb6-0ed7347240e7
-- title:
--   Theta Fun Families Same Heisenberg Inner Eq Smul
-- statement:
--   Definitions and structural lemmas for Theta Fun Families Same Heisenberg Inner Eq Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunFamiliesSameHeisenbergInnerEqSmul.lean

import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
open Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat GlobalTheory.SplitWeil.matrixMeasurableSpace
open MeasureTheory
noncomputable section
open MeasureTheory
namespace GlobalTheory.ThetaSchurFam
end GlobalTheory.ThetaSchurFam
end


