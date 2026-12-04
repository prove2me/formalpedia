-- Prove2me | Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LvTwDivDvSplit
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LvTwDivDvSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:23:40.943331+00:00
-- url     : https://prove2.me/theorems/1f28db17-6874-5f5b-aa28-03a6dfa75130
-- title:
--   Lv Tw Div Dv Split
-- statement:
--   Definitions and structural lemmas for Lv Tw Div Dv Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LvTwDivDvSplit.lean

import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Theorems.hex_56.hex_fe.Thm_GlobalTheory_LFun_LvTw_eq
import Theorems.hex_4a.hex_08.Thm_GlobalTheory_LFun_etaFam_of_unram
import Theorems.hex_f5.hex_44.Thm_GlobalTheory_LFun_eulerFac_eq_prod
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.PRep
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke ordL)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
open GlobalTheory.LFun (toCompl locMat locChar IsSplitChart IsInertChart IsFrameAt KGL IsSatVecGL IsSatVecU eulerFac UnrAt LvTw dv Fam)
namespace GlobalTheory.LocValSplit
open GlobalTheory.LFun (LvTw_eq eulerFac_eq_prod etaU locL etaFam_of_unram eulerFac_singleton mem_aboveF)
end GlobalTheory.LocValSplit


