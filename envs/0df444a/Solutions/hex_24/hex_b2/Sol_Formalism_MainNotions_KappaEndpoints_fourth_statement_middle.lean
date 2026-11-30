-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.fourth_statement_middle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:45:52.641383+00:00
-- url     : https://prove2.me/submissions/c54773fb-e10a-449e-a775-ae49d973d6b5

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (u : D.what₂.Word) (C' Cl Cg cb Cu cT CT C0 A C c : ℝ)
    (hH : Cnt.Hyp D large₂ u u C' Cl Cg cb Cu cT CT C0 A)
    (h1 : UnitaryVolumeMass.congruence_at_split_frobenius_holds D large₂ u u C' Cl Cg cb Cu cT CT C0 A C)
    (hX : UnitaryVolumeMass.stX D large₂ u u C' Cl Cg cb Cu cT CT C0 A C c)
    (hC : 0 ≤ C) (hc0 : 0 ≤ c) (hc : c ≤ D.R.k * D.host.v) (hkv : 0 < (D.R.k : ℝ) * D.host.v)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
    (Λ : LatV D) (hΛ : IsRowLat D F0 Λ)
    (reps : Finset (Submodule (𝓞 D.host.E) (D.sp.X 0).V))
    (hr : Formalism.ThetaLiftIndependence.IsClassReps (D.sp.X 0).hT (L0X D Λ (lf D F0)) reps)
    (hMass : Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (L0X D Λ (lf D F0)) =
      ∑ L' ∈ reps, ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℕ) : ℝ)⁻¹)
    (s : ℕ) (hs2 : 2 ≤ s) (hsk : s ≤ D.R.k - 2) (de : ℕ) (hde : 1 ≤ de) :
    (∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹ *
        (cntPrim (D.sp.X 0).hT L' (D.R.k - s) de : ℝ≥0∞)) ≤
      (∑ L' ∈ reps, ENNReal.ofReal ((Nat.card (Formalism.ThetaLiftIndependence.autL (D.sp.X 0).hT L') : ℝ))⁻¹) *
        ENNReal.ofReal (C ^ (s * D.R.k * D.R.f) * Hb large₂.sc.b C D.R.m D.R.f ^ C *
          ((de : ℝ) / NT D u) ^ D.R.k * ((de : ℝ) * NT D u) ^ (C * s + C * Real.log D.R.f)) := by
  have hb0 : 0 ≤ large₂.sc.b := (Real.exp_pos _).le
  have hNT : 0 ≤ NT D u := by unfold NT; positivity
  have hHb : 0 ≤ Hb large₂.sc.b C D.R.m D.R.f := Real.rpow_nonneg hb0 _
  have k1 := h1 hH F0 he hz Λ hΛ reps hr s hs2 (by omega) de hde (Hb large₂.sc.b C D.R.m D.R.f) le_rfl
  have k2 := (hX hH).2 s hs2 hsk (Hb large₂.sc.b C D.R.m D.R.f)
  refine le_trans k1 ?_
  have hm0 : 0 ≤ Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (L0X D Λ (lf D F0)) := by
    rw [hMass]; exact Finset.sum_nonneg (fun _ _ => by positivity)
  rw [ENNReal.ofReal_mul hm0, hMass, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  have hq : (c / (D.R.k * D.host.v)) ^ (D.R.k * D.R.f) ≤ 1 :=
    pow_le_one₀ (div_nonneg hc0 hkv.le) ((div_le_one hkv).2 hc)
  have hP : 0 ≤ Hb large₂.sc.b C D.R.m D.R.f ^ C * C ^ (s * D.R.k * D.R.f) :=
    mul_nonneg (Real.rpow_nonneg hHb _) (pow_nonneg hC _)
  have k3 : XiS D u (Hb large₂.sc.b C D.R.m D.R.f) C s ≤ Hb large₂.sc.b C D.R.m D.R.f ^ C * C ^ (s * D.R.k * D.R.f) :=
    le_trans k2 (mul_le_of_le_one_right hP hq)
  have hQ : 0 ≤ ((de : ℝ) / NT D u) ^ D.R.k * ((de : ℝ) * NT D u) ^ (C * s + C * Real.log D.R.f) :=
    mul_nonneg (pow_nonneg (div_nonneg (by positivity) hNT) _) (Real.rpow_nonneg (mul_nonneg (by positivity) hNT) _)
  calc ((de : ℝ) / NT D u) ^ D.R.k * ((de : ℝ) * NT D u) ^ (C * s + C * Real.log D.R.f) *
        XiS D u (Hb large₂.sc.b C D.R.m D.R.f) C s
      ≤ ((de : ℝ) / NT D u) ^ D.R.k * ((de : ℝ) * NT D u) ^ (C * s + C * Real.log D.R.f) *
        (Hb large₂.sc.b C D.R.m D.R.f ^ C * C ^ (s * D.R.k * D.R.f)) := mul_le_mul_of_nonneg_left k3 hQ
    _ = _ := by ring
end Formalism.MainNotions.KappaEndpoints
