-- Prove2me | Definitions.hex_35.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelFormsSpanDefiniteMultiplicitySpace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelFormsSpanDefiniteMultiplicitySpace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:02:02.844885+00:00
-- url     : https://prove2.me/theorems/354677f4-73f3-5161-8f52-18342920b5df
-- title:
--   Row Level Forms Span Definite Multiplicity Space
-- statement:
--   Definitions and structural lemmas for Row Level Forms Span Definite Multiplicity Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelFormsSpanDefiniteMultiplicitySpace.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_ce.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AvgLevel
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterSpaceCoordsIffLevelActsByCharStatement
import Definitions.hex_26.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalLevelFormMemFaceLevelMultiplicityStatement
import Definitions.hex_5a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrincipalLevelFormOfFaceLevelMultiplicityStatement
import Definitions.hex_ee.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalLevelFormMemSpanAdelicRationalFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
namespace GlobalTheory.TopSpan
end GlobalTheory.TopSpan


