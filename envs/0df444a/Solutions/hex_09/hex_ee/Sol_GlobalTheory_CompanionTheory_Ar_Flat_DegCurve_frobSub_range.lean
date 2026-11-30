-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.frobSub_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:50:22.177124+00:00
-- url     : https://prove2.me/submissions/96f48164-9994-445b-b333-ad0577885940

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
import Theorems.hex_27.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_frobVec_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
theorem _root_.solution (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ)
    (M : Matrix (Fin d) (Fin d) K) :
    frobSub p (LinearMap.range (Matrix.toLin' M)) =
      LinearMap.range (Matrix.toLin' (M.map (· ^ p))) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨frobVec p u, by simp [Matrix.toLin'_apply, frobVec_mulVec]⟩
  · rintro _ ⟨u, rfl⟩
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hs : ∀ j : Fin d, frobVec p (Pi.single j (1 : K)) = Pi.single j 1 := fun j => by
      funext r
      by_cases h : r = j
      · subst h; simp [frobVec]
      · simp [frobVec, h, hp]
    have hu : u = ∑ j, u j • (Pi.single j (1 : K) : Fin d → K) := by
      funext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨M.mulVec (Pi.single j 1), ⟨_, rfl⟩, ?_⟩)
    rw [frobVec_mulVec, hs, Matrix.toLin'_apply]
end GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
