-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.gapM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:04:50.360369+00:00
-- url     : https://prove2.me/submissions/89558a46-f45d-4cfe-b177-24ae768f282e

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_7e.hex_14.Thm_GlobalTheory_FinalJoin_RecordRun_G_le
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_5f.hex_4e.Thm_Formalism_MainNotions_DIV_Cons_even_nV
import Theorems.hex_e3.hex_ac.Thm_Formalism_MainNotions_DIV_Cons_kaWt_small
import Theorems.hex_d7.hex_5f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh GlobalTheory.RunJoin.InhAll GlobalTheory.FinalJoin
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} {j : ℕ}
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution (T : ParamsT D L P) (hK : DV.KapDef D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau)
    (i : Fin (D.R.sigW j).2) (h : i.1 + 1 < (D.R.sigW j).2) :
    ((Tp D j T.TO * (Tp D j T.TO + 2 * D.R.r) : ℕ) : ℤ) ≤ gapZ ((kaR T hK j).aM τ) i + 2 := by
  obtain ⟨g1, -⟩ := G_le T h1 h2
  have hs : (D.R.sigW j).2 = D.R.m - j := rfl
  have key : ∀ (c : Fin (D.R.sigW j).2) (n : ℕ) (hn : j + n < D.R.m), c.1 + 1 + n = D.R.m - j →
      ((kaR T hK j).aM τ c : ℝ) = (((D.hc τ).b ⟨j + n, hn⟩ : ℚ) : ℝ) - ((DV.eQ D j τ : ℚ) : ℝ) -
        ((D.R.t : ℝ) + 1 + 2 * n) / 2 := by
    intro c n hn hc
    have e1 := kaWt_small D hK (even_nV T) j h1 h2 τ c
    have e2 := (hK j h1 h2 τ).2 (Fin.rev c)
    have e0 : ((Fin.rev c : Fin _) : ℕ) = n := by rw [Fin.val_rev]; omega
    rw [e0] at e2
    unfold DV.aMinusQ at e2
    rw [dif_pos hn] at e2
    have e3 := congrArg (fun q : ℚ => (q : ℝ)) e2
    have e4 := congrArg (fun q : ℤ => (q : ℝ)) e1
    push_cast at e3 e4
    unfold kaR
    linarith
  obtain ⟨n, hn⟩ : ∃ n, i.1 + 1 + 1 + n = D.R.m - j := ⟨D.R.m - j - (i.1 + 2), by omega⟩
  have e1 := key i (n + 1) (by omega) (by omega)
  have e2 := key ⟨i.1 + 1, h⟩ n (by omega) hn
  have a : LevelStarExponents.h0 L ≤ (((D.hc τ).b ⟨j + (n + 1), by omega⟩ - (D.hc τ).b ⟨j + n, by omega⟩ : ℚ) : ℝ) :=
    (P.nodes_gap τ (j + n) (by omega)).1
  unfold gapZ
  rw [dif_pos h]
  generalize Tp D j T.TO * (Tp D j T.TO + 2 * D.R.r) = G at g1 ⊢
  push_cast at e1 a
  have : (G : ℝ) ≤ ((kaR T hK j).aM τ i : ℝ) - ((kaR T hK j).aM τ ⟨i.1 + 1, h⟩ : ℝ) + 2 := by linarith
  exact_mod_cast this
end GlobalTheory.FinalJoin.RecordRun
