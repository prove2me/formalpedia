-- Prove2me | solution 1 for PositivityTheory.Mix.psiV_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:23:36.825488+00:00
-- url     : https://prove2.me/submissions/4dc20c9f-d487-41b1-a122-adb247837ef3

import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_70.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdeleCongruenceUnitCriterion
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_20.hex_91.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ExistsNhdsInvariant
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_b5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MCPure
import Theorems.hex_e4.hex_48.Thm_PositivityTheory_Mix_exists_triv
import Theorems.hex_17.hex_77.Thm_GlobalTheory_DescentPairing_exists_triv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.KCo
variable {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ} {κ : Type} [Fintype κ]
namespace PositivityTheory.Mix
theorem _root_.solution (hψ : IsStd ψ) : ∀ᶠ v : Pl F in cofinite, ∀ y ∈ v.adicCompletionIntegers F, psiV ψ v y = 1 := by
  obtain ⟨T, hT⟩ := exists_triv hψ
  filter_upwards [T.eventually_cofinite_notMem] with v hv y hy
  refine hT (singleFin v y) (fun u hu => evalV_singleFin_ne (fun e : u = v => hv (e ▸ hu)) y) fun u => ?_
  rcases eq_or_ne u v with rfl | e
  · rwa [evalV_singleFin_self]
  · rw [evalV_singleFin_ne e]; exact zero_mem _
end PositivityTheory.Mix
