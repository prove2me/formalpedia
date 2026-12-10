-- Prove2me | Definitions.hex_00.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelTypePlaceThetaVectorLatticeFixedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelTypePlaceThetaVectorLatticeFixedStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T10:19:34.558629+00:00
-- url     : https://prove2.me/theorems/00d0eec0-13b0-55e5-bc4b-cadb2be20800
-- title:
--   Tame Kernel Type Place Theta Vector Lattice Fixed Statement
-- statement:
--   Definitions and structural lemmas for Tame Kernel Type Place Theta Vector Lattice Fixed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameKernelTypePlaceThetaVectorLatticeFixedStatement.lean

import Mathlib
import Definitions.hex_9e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelTypePlaceThetaVectorLatticeFixed
import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp GlobalTheory.BaseCmp
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


