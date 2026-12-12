-- Prove2me | Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIntegralAdelesSplitPlacesIffHalvesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIntegralAdelesSplitPlacesIffHalvesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:36:26.780116+00:00
-- url     : https://prove2.me/theorems/67613b2c-968b-5f23-ada3-cc63ea665dd1
-- title:
--   Mem Integral Adeles Split Places Iff Halves Statement
-- statement:
--   Definitions and structural lemmas for Mem Integral Adeles Split Places Iff Halves Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemIntegralAdelesSplitPlacesIffHalvesStatement.lean

import Mathlib
import Definitions.hex_72.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIntegralAdelesSplitPlacesIffHalves
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar


