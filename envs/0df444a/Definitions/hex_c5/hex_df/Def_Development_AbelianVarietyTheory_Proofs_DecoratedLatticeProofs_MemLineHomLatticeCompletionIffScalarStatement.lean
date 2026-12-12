-- Prove2me | Definitions.hex_c5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLineHomLatticeCompletionIffScalarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLineHomLatticeCompletionIffScalarStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:41.425665+00:00
-- url     : https://prove2.me/theorems/c5df2725-e791-5f40-9ed1-7b9e49945071
-- title:
--   Mem Line Hom Lattice Completion Iff Scalar Statement
-- statement:
--   Definitions and structural lemmas for Mem Line Hom Lattice Completion Iff Scalar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemLineHomLatticeCompletionIffScalarStatement.lean

import Mathlib
import Definitions.hex_59.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLineHomLatticeCompletionIffScalar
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


