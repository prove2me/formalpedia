-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.mCl_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:11:34.87749+00:00
-- url     : https://prove2.me/submissions/6e51c4fc-c623-43b3-ae1f-32845ff1e801

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
open Classical
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (rz ry : Fin X.s → Fin (X.r + 1) → ℕ) (hrz : rz ∈ digSet C0 CE1 CE2 X)
    (hry : ry ∈ digSet C0 CE1 CE2 X) (aTop : Fin X.s → ℕ) :
    (if Compat C0 CE1 CE2 X (rz, ry) aTop then mCl C0 CE1 CE2 X (rz, ry) aTop else 0) =
      Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) ((X.S C0 CE1 CE2).A0 X.p) *
        Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) ((X.S C0 CE1 CE2).bPlus : ℤ) *
        ((∏ i, fA C0 CE1 CE2 X i (rz i)) * ∏ i, fC C0 CE1 CE2 X i (aTop i) (ry i)) := by
  by_cases hc : Compat C0 CE1 CE2 X (rz, ry) aTop
  · rw [if_pos hc]
    obtain ⟨-, hA, hC⟩ := hc
    have e1 : (∏ i, fA C0 CE1 CE2 X i (rz i)) = ∏ i, Formalism.MainNotions.ColumnSystems.symDim (X.r + 1)
        ((coarseA X.p (X.S C0 CE1 CE2) (Formalism.MainNotions.ColumnSystems.digitBlock rz ry) i : ℕ) : ℤ) :=
      Finset.prod_congr rfl fun i _ => by unfold fA; exact if_pos (hA i)
    have e2 : (∏ i, fC C0 CE1 CE2 X i (aTop i) (ry i)) = ∏ i, Formalism.MainNotions.ColumnSystems.symDim (X.r + 1)
        ((coarseC X.p (X.S C0 CE1 CE2) aTop (Formalism.MainNotions.ColumnSystems.digitBlock rz ry) i : ℕ) : ℤ) :=
      Finset.prod_congr rfl fun i _ => by unfold fC; exact if_pos (hC i)
    rw [e1, e2, ← Finset.prod_mul_distrib]
    unfold mCl Formalism.MainNotions.ColumnSystems.dimMM
    ring
  · rw [if_neg hc]
    have hd : ∀ i c, rz i c < (X.S C0 CE1 CE2).P X.p i ∧ ry i c < (X.S C0 CE1 CE2).P X.p i := by
      intro i c
      unfold digSet at hrz hry
      exact ⟨Finset.mem_range.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hrz i) c),
        Finset.mem_range.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hry i) c)⟩
    have hz : (∏ i, fA C0 CE1 CE2 X i (rz i)) * ∏ i, fC C0 CE1 CE2 X i (aTop i) (ry i) = 0 := by
      by_contra hne
      apply hc
      have h1 : (∏ i, fA C0 CE1 CE2 X i (rz i)) ≠ 0 := left_ne_zero_of_mul hne
      have h2 : (∏ i, fC C0 CE1 CE2 X i (aTop i) (ry i)) ≠ 0 := right_ne_zero_of_mul hne
      rw [Finset.prod_ne_zero_iff] at h1 h2
      refine ⟨hd, fun i => ?_, fun i => ?_⟩
      · by_contra hn
        exact h1 i (Finset.mem_univ i) (by unfold fA; exact if_neg hn)
      · by_contra hn
        exact h2 i (Finset.mem_univ i) (by unfold fC; exact if_neg hn)
    rw [hz, mul_zero]
end Formalism.MainNotions.G.CountingStatementReduction
