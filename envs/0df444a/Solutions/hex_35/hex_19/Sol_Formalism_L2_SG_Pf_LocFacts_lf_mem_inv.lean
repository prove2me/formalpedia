-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocFacts.lf_mem_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:23:52.728551+00:00
-- url     : https://prove2.me/submissions/30fa664b-f5e3-4143-b3a9-bf68c908d9f8

import Mathlib
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
import Definitions.hex_d6.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_TrDual
import Definitions.hex_3f.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGSmall
import Definitions.hex_31.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_T2SpaceOfNonarchimedeanLocalField
import Definitions.hex_7c.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_DApprox
import Definitions.hex_e4.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatSat
import Definitions.hex_fa.hex_96.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocLatEq
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Definitions.hex_be.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TrDualLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Theorems.hex_e1.hex_7e.Thm_Formalism_L2_SG_Pf_LocFacts_lf_dual_le
import Theorems.hex_dd.hex_88.Thm_P2M_Formalism_L2_SG_Pf_LocFacts_unitPart_mem__529dbb2f6d28
import Theorems.hex_2e.hex_44.Thm_Formalism_L2_SG_Pf_LocFacts_lf_ddS_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b2.hex_83.Thm_PI_CntNotIntW_algMap_mem_O
import Theorems.hex_a2.hex_98.Thm_PI_CntNotIntW_iE_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LocFacts
open PI.CntNotIntW
open scoped nonZeroDivisors
variable {D : D7}
attribute [local instance] LocCP.factRes
variable (p : PlF D)
namespace Formalism.L2.SG.Pf.LocFacts
theorem _root_.solution (hDL : DualLoc) (Z : LocDat D) (y : D.host.E) (hy : y ∈ (ddS D)⁻¹) :
    (D.s.atP p).ιE y * cP p Z ∈ (D.s.atP p).O := by
  rw [lf_ddS_inv, ← FractionalIdeal.mem_coe, FractionalIdeal.coe_extendedHom_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    have htr : ∀ a : 𝓞 D.host.F, ∃ n : ℤ, Algebra.trace ℚ D.host.F (t * a) = n := by
      rw [SetLike.mem_coe, FractionalIdeal.mem_dual
        (one_ne_zero : (1 : FractionalIdeal (𝓞 D.host.F)⁰ D.host.F) ≠ 0)] at ht
      intro a
      obtain ⟨n, hn⟩ := ht (algebraMap _ _ a) ((FractionalIdeal.mem_one_iff _).2 ⟨a, rfl⟩)
      exact ⟨n, by rw [Algebra.traceForm_apply] at hn; rw [← hn]; rfl⟩
    haveI := (D.s.atP p).lf
    have hz := hDL D.host.F p (D.s.atP p).Fp (D.s.atP p).qlCont (D.s.atP p).qlFin (D.s.atP p).ιF
      (D.s.atP p).dense (D.s.atP p).val t htr
    have hm := LocFacts.lf_dual_le p Z _ hz
    have e : (D.s.atP p).ιE (algebraMap D.host.F D.host.E t) * cP p Z =
        algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF t * Z.δ p) * (D.s.atP p).ιE (uP p : D.host.E) := by
      rw [(D.s.atP p).compat, map_mul, cP, mul_assoc]
    rw [e]
    exact mul_mem (algMap_mem_O D p _ hm) (unitPart_mem₂ p)
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, mul_assoc]
    exact mul_mem (iE_mem_O D p a) hx
end Formalism.L2.SG.Pf.LocFacts
