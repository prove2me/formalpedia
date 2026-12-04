-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.serre_cech
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:04:47.369927+00:00
-- url     : https://prove2.me/submissions/711d737d-4205-44d6-9fd9-20f6a56c8f9a

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_65.hex_6f.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_of_equiv
import Theorems.hex_ec.hex_14.Thm_GlobalTheory_CompanionTheory_CechSerre_const_H
import Theorems.hex_24.hex_4d.Thm_GlobalTheory_CompanionTheory_CechSerre_serre_tot
import Theorems.hex_0b.hex_35.Thm_GlobalTheory_CompanionTheory_CechSerre_colCmp_bij
import Theorems.hex_c6.hex_0c.Thm_CrystallineSemistableComparison_P_cech_desc
import Theorems.hex_28.hex_2e.Thm_CrystallineSemistableComparison_P_mapH_bij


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
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {ι : Type}
    (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (hc : ∀ T, ∃ α, U α T) (𝒮 : Serre.{1} R) (n : ℕ),
    (∀ p q, p + q = n → 𝒮.P ((cechH F U q).cx.H p)) → 𝒮.P (CH.H F n) := by
  intro R _ C _ F ι U hU hc 𝒮 n h
  have hs : ∀ T, Function.Surjective ((idxπ U hU).app T) := by
    intro T x
    obtain ⟨α, hα⟩ := hc T
    exact ⟨⟨α, hα⟩, rfl⟩
  have htot : 𝒮.P ((dbl U hU F).tot.H n) := by
    refine serre_tot 𝒮 _ n fun p q hpq => ?_
    have hb := P.mapH_bij (colCmp U hU F q) (fun p => colCmp_bij U hU F p q) p
    exact serre_of_equiv 𝒮 (LinearEquiv.ofBijective _ hb).symm (h p q hpq)
  have hb := P.cech_desc (idxπ U hU) F hs n
  obtain ⟨e⟩ := const_H F n
  exact serre_of_equiv 𝒮 (e.trans (LinearEquiv.ofBijective _ hb)).symm htot
end GlobalTheory.CompanionTheory.CechSerre
