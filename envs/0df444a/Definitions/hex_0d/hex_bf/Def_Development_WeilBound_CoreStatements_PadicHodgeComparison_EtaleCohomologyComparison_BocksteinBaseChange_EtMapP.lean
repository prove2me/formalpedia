-- Prove2me | Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtMapP
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtMapP
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:22:07.298866+00:00
-- url     : https://prove2.me/theorems/0dbf78c6-03bc-5cd8-9fd7-e9464230df9f
-- title:
--   Et Map P
-- statement:
--   Definitions and structural lemmas for Et Map P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/EtMapP.lean

import Mathlib
import Definitions.hex_40.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOfEtSide
import Definitions.hex_e7.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsCrystallineChernClassLimit
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
def EtMapP : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (ζ : E.Roots l),
  ∃ e : E.EtFam l K, e.Good ∧ (∀ (M : Model l K) n, e M n 0 (GlobalTheory.EtC.one (l ^ n) _) = CH.oneH _) ∧
    (∀ (M : Model l K) D v, HT.IsEtaleFirstChernUntwisted ζ D v → E.IsFirstChernClassOfLineBundle M.p (okToOC l K) D (e.tMul M v)) ∧
    (∀ (M : Model l K) (D : E.LineData M.X), ∃ v, HT.IsEtaleFirstChernUntwisted ζ D v) ∧
    ∀ M : Model l K, ∃ v : M.T 0, ∀ k, v.lev k = GlobalTheory.EtC.one _ _
def GlueP : Prop := BcrisPeriodFacts → EtSideS → Chapters → EtMapP → FSeamP → CrysPhiP
end CrystallineSemistableComparison


