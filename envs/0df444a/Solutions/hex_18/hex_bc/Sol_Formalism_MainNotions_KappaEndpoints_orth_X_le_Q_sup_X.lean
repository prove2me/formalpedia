-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.orth_X_le_Q_sup_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:49:44.724406+00:00
-- url     : https://prove2.me/submissions/72b7d51c-5964-476a-8dca-b99898b3c432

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
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_88.hex_df.Thm_Formalism_MainNotions_LatticeGluingRadicals_b_X_X
import Theorems.hex_42.hex_d0.Thm_Formalism_MainNotions_LatticeGluingRadicals_flag_span_orth_normal
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (F : LFlag S r T) (F' : LFlag S r T') (hT : T ≠ 0) (c : E) (hc : c ≠ 0)
    (hzc : F'.fl.z - c • F.fl.z ∈ Xsp F ⊔ Xsp F')
    (hs : perpS S (Xplus F ⊔ Xplus F') ⊔ Xsp F = F.fl.XplusPerp) : orth S (Xsp F) ≤ t3Q F F' ⊔ Xsp F := by
  intro y hy
  have hy' := (a_mem_orth _ _).1 hy
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hzc
  have e1 : F.fl.z + c⁻¹ • a = c⁻¹ • (F'.fl.z - a') := by
    have e2 : F'.fl.z - a' = c • F.fl.z + a := by rw [← sub_eq_iff_eq_add'.2 e.symm]; abel
    rw [e2, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hzQ : F.fl.z + c⁻¹ • a ∈ t3Q F F' := by
    rw [t3Q, a_mem_orth]
    intro w hw
    obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hw
    have h1 : S.hT v (F.fl.z + c⁻¹ • a) = 0 := by
      rw [map_add, map_smul, (flag_span_orth_normal F hv).1, b_X_X F hv ha, smul_zero, add_zero]
    have h2 : S.hT v' (F.fl.z + c⁻¹ • a) = 0 := by
      rw [e1, map_smul, map_sub, (flag_span_orth_normal F' hv').1, b_X_X F' hv' ha', sub_zero, smul_zero]
    rw [LinearMap.map_add₂, h1, h2, add_zero]
  set α : E := -(S.hT F.fl.z y) / T with hα
  have hw : y - α • F.fl.z ∈ F.fl.XplusPerp := by
    have hle : F.fl.X ⊔ Submodule.span E {F.fl.z} ≤ LinearMap.ker (S.hT.flip (y - α • F.fl.z)) := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · intro v hv
        refine LinearMap.mem_ker.2 ?_
        show S.hT v (y - α • F.fl.z) = 0
        rw [map_sub, map_smul, hy' v hv, (flag_span_orth_normal F hv).1, smul_zero, sub_zero]
      · rintro _ rfl
        refine LinearMap.mem_ker.2 ?_
        show S.hT F.fl.z (y - α • F.fl.z) = 0
        rw [map_sub, map_smul, F.fl.z_norm, hα, smul_eq_mul]
        field_simp
        ring
    exact fun v hv => LinearMap.mem_ker.1 (hle hv)
  rw [← hs] at hw
  obtain ⟨p, hp, x, hx, e3⟩ := Submodule.mem_sup.1 hw
  have hpQ : p ∈ t3Q F F' := by
    rw [t3Q, a_mem_orth]
    intro w hw
    refine hp w ?_
    obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.1 hw
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hv))
      (Submodule.mem_sup_right (Submodule.mem_sup_left hv'))
  have e4 : y = (p + α • (F.fl.z + c⁻¹ • a)) + (x - α • c⁻¹ • a) := by
    have : y = p + x + α • F.fl.z := by rw [e3]; abel
    rw [this, smul_add]; abel
  rw [e4]
  exact Submodule.add_mem_sup (Submodule.add_mem _ hpQ (Submodule.smul_mem _ _ hzQ))
    (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ha)))
end Formalism.MainNotions.KappaEndpoints
