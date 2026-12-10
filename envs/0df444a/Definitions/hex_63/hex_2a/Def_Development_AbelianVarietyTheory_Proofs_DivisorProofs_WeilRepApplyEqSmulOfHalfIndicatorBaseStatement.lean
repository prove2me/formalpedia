-- Prove2me | Definitions.hex_63.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepApplyEqSmulOfHalfIndicatorBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepApplyEqSmulOfHalfIndicatorBaseStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T09:37:25.259141+00:00
-- url     : https://prove2.me/theorems/632a7b5c-1681-56aa-91cc-07d6cb322ffb
-- title:
--   Weil Rep Apply Eq Smul Of Half Indicator Base Statement
-- statement:
--   Definitions and structural lemmas for Weil Rep Apply Eq Smul Of Half Indicator Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepApplyEqSmulOfHalfIndicatorBaseStatement.lean

import Mathlib
import Definitions.hex_cd.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepApplyEqSmulOfHalfIndicatorBase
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


