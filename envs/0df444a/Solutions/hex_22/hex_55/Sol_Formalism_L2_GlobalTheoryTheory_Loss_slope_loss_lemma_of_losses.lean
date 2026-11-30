-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.slope_loss_lemma_of_losses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:07.698916+00:00
-- url     : https://prove2.me/submissions/f7e3ec4a-d9c4-4993-b70a-33ce8b3d00e6

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_07.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_Loss_reads_nonempty
import Theorems.hex_7b.hex_fa.Thm_Formalism_MainNotions_Lnk_askIsF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
open Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.characterSumData
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (eL : ℝ) (h : Lnk.LossF Fm eL) : LocalQuadraticParts.SlopeLossFamily Fm eL := by
  classical
  obtain ⟨C, x0, -, h⟩ := h
  obtain ⟨xA, hAsk⟩ := Lnk.askIsF Fm
  refine ⟨C, max x0 xA, fun x hx hwin => ?_⟩
  obtain ⟨i0, av, bv, hadm, hl⟩ := h x (le_trans (le_max_left _ _) hx) hwin
  refine ⟨i0, av, bv, hadm, fun i u0 hr => ?_⟩
  obtain ⟨h1, h2⟩ := hl i hr.2
  obtain ⟨TT, a, w, hrd⟩ := reads_nonempty (Fm.L x i)
  obtain ⟨M, hM⟩ := (Finset.univ.image (fun z : Fin (Fm.D x i).R.m × (Fm.D x i).R.A × (E0 × (Fm.D x i).R.A) =>
    a z.2.1 / w z.1 z.2.2)).exists_le
  have hcut : ∀ j t ρ, t ∈ TT → InPhi ρ → a t / w j ρ ≤ (⌈M⌉₊ : ℕ) := fun j t ρ _ _ =>
    le_trans (hM _ (Finset.mem_image.mpr ⟨(j, t, ρ), Finset.mem_univ _, rfl⟩)) (Nat.le_ceil M)
  have h3 := h2 _ _ _ ⌈M⌉₊ TT a w hrd HEq.rfl hcut
  rw [hAsk x (le_trans (le_max_right _ _) hx) i _ _ _ ⌈M⌉₊ TT a w hrd HEq.rfl hcut] at h3
  rw [Fm.L_eps x i] at h1 h3
  exact ⟨h3, h1⟩
end Formalism.L2.GlobalTheoryTheory.Loss
