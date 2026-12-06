-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts.z_ex
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:41.309454+00:00
-- url     : https://prove2.me/submissions/5baacb6c-225c-4b41-ae2f-eeb329bb3b3e

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_ce.hex_b0.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_dlog_mem
import Theorems.hex_00.hex_bb.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_dlog_sub
import Theorems.hex_5d.hex_99.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_r_mem
import Theorems.hex_0e.hex_43.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_rep_of_closed
import Theorems.hex_a5.hex_0d.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_zarT
import Theorems.hex_4b.hex_0d.Thm_CrystallineSemistableComparison_HT_rep_congr
import Theorems.hex_4e.hex_f5.Thm_GlobalTheory_CompanionTheory_CocCls_closed
import Theorems.hex_c3.hex_00.Thm_GlobalTheory_CompanionTheory_CrystallineFirstChernTorsionFree_dpow_vanish
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens)
variable {γ q l s 𝒱}
theorem solution {D : E.LineData X} (h : sSup 𝒱 = ⊤) (hs : s ≠ 0) (Λ : Lf γ q l s 𝒱 D) :
    ∃ z : HG (TS γ q l s {⊤}) 1 2, Pb.Rep (sFil (TS γ q l s 𝒱) ((1 : ℕ) : ℤ)) (sFil _ (((1 : ℕ) : ℤ) + 1)) (zz Λ) (resG 𝒱 1 2 z) := by
  have hz := CocCls.closed Λ (RingHom.id A) s fun T k hk x hx => CrystallineFirstChernTorsionFree.dpow_vanish T.property.1 k hk x hx
  obtain ⟨c, hc⟩ := rep_of_closed (sFil (TS γ q l s 𝒱) ((1 : ℕ) : ℤ)) (sFil _ (((1 : ℕ) : ℤ) + 1)) (Λ.coc (RingHom.id A) s) hz
    fun t => dlog_mem (t.obj (Fin.last 2)).obj.δ s (r_mem Λ t)
  obtain ⟨z, rfl⟩ := ((zarT h 2).1 _ _).2 c
  exact ⟨z, rep_congr (fun t => dlog_sub (t.obj (Fin.last 2)).obj.δ hs (r_mem Λ t)) hc⟩
