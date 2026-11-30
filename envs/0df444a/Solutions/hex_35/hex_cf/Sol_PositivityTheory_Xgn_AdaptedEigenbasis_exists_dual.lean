-- Prove2me | solution 1 for PositivityTheory.Xgn.AdaptedEigenbasis.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:26:25.847481+00:00
-- url     : https://prove2.me/submissions/8e21f946-afa1-41a7-a450-c5d0324c834e

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_8a.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AdaptedEigenbasisExists
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.AdaptedEigenbasis
variable {E : Type} [Field E] [NumberField E] {K W : Type} [Field K] [AddCommGroup W] [Module K W]
namespace PositivityTheory.Xgn.AdaptedEigenbasis
theorem _root_.solution {q : ℕ} {w : Fin q → W} (hw : LinearIndependent K w) :
    ∃ f : Fin q → Module.Dual K W, ∀ j j', f j (w j') = if j = j' then 1 else 0 := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination K w).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c hc => funext (Fintype.linearIndependent_iff.1 hw c hc))
  refine ⟨fun j => LinearMap.proj j ∘ₗ g, fun j j' => ?_⟩
  have h := LinearMap.congr_fun hg (Pi.single j' 1)
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply] at h
  simp [h, Pi.single_apply]
end PositivityTheory.Xgn.AdaptedEigenbasis
