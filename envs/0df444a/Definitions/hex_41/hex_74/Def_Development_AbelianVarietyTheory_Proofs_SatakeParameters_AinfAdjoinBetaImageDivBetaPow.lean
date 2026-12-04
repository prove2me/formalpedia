-- Prove2me | Definitions.hex_41.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AinfAdjoinBetaImageDivBetaPow
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AinfAdjoinBetaImageDivBetaPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:20.388298+00:00
-- url     : https://prove2.me/theorems/4174c778-278a-51bb-9238-668fa623696d
-- title:
--   Ainf Adjoin Beta Image Div Beta Pow
-- statement:
--   Definitions and structural lemmas for Ainf Adjoin Beta Image Div Beta Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AinfAdjoinBetaImageDivBetaPow.lean

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_b4.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_NonemptyAlgebra
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.Pst.StLat.BetaDiv
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.Pst.StLat.BetaDiv


