-- Prove2me | solution 1 for GlobalTheory.T.levi_equiv_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:42:21.389341+00:00
-- url     : https://prove2.me/submissions/08fe1055-edbe-4373-83ef-29b73f3ffcea

import Mathlib
import Definitions.hex_dd.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEquivContinuous
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_7e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEquivContinuousStatement
import Theorems.hex_bd.hex_37.Thm_GlobalTheory_CompanionTheory_LeviCont_levi_iso_homeo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical leviPar normLeviParSqrtModular)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {α : Type} [Fintype α] {N : ℕ} {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (e : (Σ i, m i) ≃ Fin N) (β : Fin N → ℕ) (φ : Levi k m ≃* levi k N β), (∀ g, ((φ g : levi k N β) : GL (Fin N) k) = leviEmb k e g) → Continuous φ ∧ Continuous φ.symm := by
  first | exact @GlobalTheory.CompanionTheory.LeviCont.levi_iso_homeo | exact GlobalTheory.CompanionTheory.LeviCont.levi_iso_homeo | (intros; apply GlobalTheory.CompanionTheory.LeviCont.levi_iso_homeo <;> assumption)
end _root_.GlobalTheory.T
