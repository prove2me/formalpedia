-- Prove2me | Definitions.hex_af.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSumOfRank
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSumOfRank
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:22:27.63014+00:00
-- url     : https://prove2.me/theorems/af85ed95-9f79-50a8-8cae-93fb5d5327c2
-- title:
--   Index Sum Of Rank
-- statement:
--   Definitions and structural lemmas for Index Sum Of Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSumOfRank.lean

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_20.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneSubSumLeProdOneSubRange
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_1b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceLatticeIndexSumLeZetaSqSubOneStatement
import Definitions.hex_18.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertPlaceLatticeIndexSumBoundStatement
import Definitions.hex_0f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlaceSplitIdempotentOrInertStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
namespace GlobalTheory.IndexCount
end GlobalTheory.IndexCount
end


