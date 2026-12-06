-- Prove2me | Definitions.hex_18.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRichRecordOverChoices
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRichRecordOverChoices
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:59:05.791945+00:00
-- url     : https://prove2.me/theorems/18520b33-3e2a-5a0e-8cc5-2d01773888a5
-- title:
--   Exists Rich Record Over Choices
-- statement:
--   Definitions and structural lemmas for Exists Rich Record Over Choices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRichRecordOverChoices.lean

import Mathlib
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TotientDvdCardUnitsQuot
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BigOn.Inhab
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory.FieldSize GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 Formalism.L2.Pj Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons GlobalTheory.RunJoin
open GlobalTheory.Mem
open GlobalTheory.EX.OB
def RichRec (D : D7) : Prop :=
  GlobalTheory.Mem.Chr.SplitsC D.host.E D.host.pde ∧ GlobalTheory.Mem.Chr.SplitsC D.host.E D.host.pde' ∧
    (∀ j : Fin D.R.m, UpperTheory.MUQ (fun τ => D.host.emb (D.eTau τ : D.R.GG)) (fun τ => (D.hc τ).e j)) ∧
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.zeta (15 * classNumber D.host.E) ∈ FO D
end GlobalTheory.BigOn.Inhab
end


