-- Prove2me | Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:04:56.869701+00:00
-- url     : https://prove2.me/theorems/cc9bb8a6-5b5a-54d8-b025-b3126016f701
-- title:
--   Casselman Wallach Of Hyp
-- statement:
--   Definitions and structural lemmas for Casselman Wallach Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CasselmanWallachOfHyp.lean

import Mathlib
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachAdm
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachLift
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_e7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactAverageKFiniteFiniteRank
import Definitions.hex_96.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAndHasSumKAvg
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobBdSeminorm
import Definitions.hex_9f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteApproximateIdentity
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KAverageSmoothFunctional
import Definitions.hex_96.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyGrpData
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix Filter GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped Topology
namespace GlobalTheory.CWGeneral
variable {n : ℕ} {ε : Fin n → Bool}
section Sub
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
open Classical in

def subOp (π : Mx n → (E →L[ℂ] E)) (S : Set (Mx n)) (F : Submodule ℂ E)
    (hinv : ∀ g ∈ S, ∀ x ∈ F, π g x ∈ F) (g : Mx n) : F →L[ℂ] F :=
  if hg : g ∈ S then ((π g).comp F.subtypeL).codRestrict F (fun x => hinv g hg x x.2) else 0
end Sub
section KFin
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Mx n → (H →L[ℂ] H)}
end KFin
end GlobalTheory.CWGeneral
end


