-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZcWords.aOrdered_of_isOrderedForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:13:12.05912+00:00
-- url     : https://prove2.me/submissions/f84a5004-8eaf-4352-94d8-96c011370433

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_57.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShuffleWeightAntisymmetricEqStatement
import Definitions.hex_b9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEq
import Theorems.hex_13.hex_ce.Thm_GlobalTheory_CompanionTheory_ZcWords_precedes_of_aPrecedes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZcWords
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ZcWords
theorem _root_.solution {h : ℕ} {Δ : Fin h → Segment k} {𝔪 : Multiset (Segment k)}
    (H : IsOrderedForm Δ 𝔪) : Comb.AOrdered sNu ((List.ofFn Δ).map toA) := by
  rw [Comb.AOrdered, List.pairwise_map, List.pairwise_ofFn]
  exact fun i j hij hp => H.2 i j hij (precedes_of_aPrecedes hp)
end GlobalTheory.CompanionTheory.ZcWords
