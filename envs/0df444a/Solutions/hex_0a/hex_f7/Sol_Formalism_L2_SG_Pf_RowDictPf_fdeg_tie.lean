-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowDictPf.fdeg_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:38:31.718278+00:00
-- url     : https://prove2.me/submissions/a71a3f0a-885f-47e6-8c71-6b7e03cc4f12

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_10.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictCore
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GoodRecipPf
import Definitions.hex_b8.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ReductionConjugacy
import Definitions.hex_d4.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ReductionExists
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RConvFExistsPf
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_3a.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_BesselDiscreteSeries_CoefLocG
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Theorems.hex_f7.hex_f8.Thm_Formalism_L2_SG_Pf_RowDictPf_isFdeg_smul
import Theorems.hex_1b.hex_d7.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_isFdeg_smul
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowDictPf
open Formalism.MainNotions.S
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.RowDictPf
theorem _root_.solution (hT : Formalism.BasicNotions.dsigTie D) (τ : D.what₂.Tau) {n : ℕ} (e : n = 2 * D.R.rS + D.R.k + 1)
    {ε : Fin n → Bool} {lam : Fin n → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {d : ℝ}
    (hε : ∀ i, ε i = epsSH D.R (Fin.cast e i)) (hl : ∀ i, lam i = lamSH D.R (D.hc τ) (Fin.cast e i))
    (hds : IsDS ε lam σ) (hd : IsFdeg (Formalism.REAL.muG ε) σ d) :
    d = (D.s.cdScale _ (epsSH D.R) : ℝ) * D.dsig τ := by
  subst e
  have hε' : ε = epsSH D.R := funext fun i => by rw [hε i]; rfl
  have hl' : lam = lamSH D.R (D.hc τ) := funext fun i => by rw [hl i]; rfl
  subst hε' hl'
  have h2 := isFdeg_smul (D.s.cdScale_pos _ (epsSH D.R)) hd
  have h3 := hT τ H σ (d / D.s.cdScale _ (epsSH D.R)) hds h2
  have hc0 : (D.s.cdScale _ (epsSH D.R) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast D.s.cdScale_pos _ _)
  rw [← h3]
  field_simp
end Formalism.L2.SG.Pf.RowDictPf
