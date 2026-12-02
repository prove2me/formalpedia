-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.restFlat_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:15:55.882166+00:00
-- url     : https://prove2.me/submissions/920634bd-9362-4fb2-acc3-83c43bd6b6a3

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_36.hex_3a.Thm_Formalism_MainNotions_G_CountingStatementReduction_symDim_choose
import Theorems.hex_66.hex_4f.Thm_Formalism_MainNotions_G_CountingStatementReduction_choose_ratio
import Theorems.hex_2c.hex_20.Thm_Formalism_MainNotions_G_CountingStatementReduction_MCl_eq
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (hp : 0 < X.p) (ha : 1 ≤ X.L.a) :
    RestFlat C0 CE1 CE2 X
      (((((⌊(X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa⌋₊ : ℕ) : ℝ) / X.L.a) ^ X.r) ^ X.s) := by
  intro aTop hT aTop' hT'
  rw [MCl_eq hp, MCl_eq hp]
  set hi : ℕ := ⌊(X.L.a : ℝ) + X.L.a / (X.L.k * X.L.Y) + X.xa⌋₊ with hhi
  have hw : ∀ (f : Fin X.s → ℕ), f ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA) → ∀ i, X.L.a ≤ f i ∧ f i ≤ hi := by
    intro f hf i
    have := Fintype.mem_piFinset.1 hf i
    unfold flipOneThree.Inst.winA at this
    exact Finset.mem_Icc.1 this
  have hone : ∀ i, (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop i : ℤ) : ℝ) ≤
      ((hi : ℝ) / X.L.a) ^ X.r * (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop' i : ℤ) : ℝ) := by
    intro i
    rw [symDim_choose, symDim_choose]
    have h1 : (((aTop i + X.r).choose X.r : ℕ) : ℝ) ≤ (((hi + X.r).choose X.r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose X.r (Nat.add_le_add_right (hw aTop hT i).2 _)
    have h2 := choose_ratio X.r X.L.a hi ha ((hw aTop hT i).1.trans (hw aTop hT i).2)
    have h3 : (((X.L.a + X.r).choose X.r : ℕ) : ℝ) ≤ (((aTop' i + X.r).choose X.r : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose X.r (Nat.add_le_add_right (hw aTop' hT' i).1 _)
    have hq : (0 : ℝ) ≤ ((hi : ℝ) / X.L.a) ^ X.r := by positivity
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hq))
  have hprod : (∏ i, (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop i : ℤ) : ℝ)) ≤
      (((hi : ℝ) / X.L.a) ^ X.r) ^ X.s * ∏ i, (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop' i : ℤ) : ℝ) := by
    calc (∏ i, (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop i : ℤ) : ℝ))
        ≤ ∏ i : Fin X.s, (((hi : ℝ) / X.L.a) ^ X.r * (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop' i : ℤ) : ℝ)) :=
          Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hone i)
      _ = (((hi : ℝ) / X.L.a) ^ X.r) ^ X.s * ∏ i, (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop' i : ℤ) : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  have hc : (0 : ℝ) ≤ (cstM C0 CE1 CE2 X : ℝ) := Nat.cast_nonneg _
  calc (cstM C0 CE1 CE2 X : ℝ) * ∏ i, (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop i : ℤ) : ℝ)
      ≤ (cstM C0 CE1 CE2 X : ℝ) * ((((hi : ℝ) / X.L.a) ^ X.r) ^ X.s *
          ∏ i, (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop' i : ℤ) : ℝ)) := mul_le_mul_of_nonneg_left hprod hc
    _ = (((hi : ℝ) / X.L.a) ^ X.r) ^ X.s * ((cstM C0 CE1 CE2 X : ℝ) *
          ∏ i, (Formalism.MainNotions.ColumnSystems.symDim (X.r + 1) (aTop' i : ℤ) : ℝ)) := by ring
end Formalism.MainNotions.G.CountingStatementReduction
