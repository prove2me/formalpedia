-- Prove2me | solution 1 for GlobalTheory.DualSplitRel.exists_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:05:48.272577+00:00
-- url     : https://prove2.me/submissions/e46d9021-4afd-4fa8-ba58-d7c7a9c9a136

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_b1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ElementaryDivisorsInvHeckeElementSplitPlace
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_ef.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoordField
import Definitions.hex_c3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixOfIsLattice
import Definitions.hex_7b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualSplitLabelOperatorMulScalarOperator
import Theorems.hex_d4.hex_b9.Thm_GlobalTheory_DualSplitRel_eq_scalar
import Theorems.hex_2d.hex_e2.Thm_GlobalTheory_DualSplitRel_scalar_parts
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_ed.hex_c0.Thm_GlobalTheory_LatDual_lamHat_selfDual_and_module
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_89.hex_cb.Thm_GlobalTheory_SphLabelOps_exists_basis
import Theorems.hex_7a.hex_08.Thm_GlobalTheory_SplitCoord_exists_coord
import Theorems.hex_b3.hex_18.Thm_GlobalTheory_SplitHecke_suppAt_mul
import Theorems.hex_0b.hex_81.Thm_GlobalTheory_SplitLatBasis_exists_basis
import Theorems.hex_44.hex_05.Thm_GlobalTheory_SplitPlace_comp_bij
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_SplitPlace_comp_val
import Theorems.hex_b0.hex_d7.Thm_GlobalTheory_SplitPlace_suppAt_mul
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_VacuumLine_exists_coord
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSplitRel
open Formalism.L2.NTheta GlobalTheory.SplitPlace
variable {D : D7}
namespace GlobalTheory.DualSplitRel
theorem _root_.solution {e : AE D} (he : IsSplitIdem D e) (V : HSp D) {ϖ : D.host.E} (h0 : ϖ ≠ 0) :
    ∃ z : GA D V, SuppAt e V z ∧ (∀ k, SuppAt e V k → k * z = z * k) ∧
      finPart D e • fm V z = (finPart D e * finPart D (incA D ϖ⁻¹)) • (1 : Matrix (Fin V.rank) (Fin V.rank) (RF D)) := by
  obtain ⟨v, π, s, h1, h2, h3, h4, -⟩ := GlobalTheory.SplitCoord.exists_coord e he
  obtain ⟨B, hB⟩ := GlobalTheory.SplitLatBasis.exists_basis V e v π s he.1 h2 h3 h4 (GlobalTheory.LatDual.lamHat_selfDual_and_module V).2
  obtain ⟨hex, hinj⟩ := comp_bij (V := V) (B := B) he h1 h2
  have hu : ∀ x : D.host.E, x ≠ 0 → π (finPart D (incA D x)) ≠ 0 := fun x hx h => by
    have := congrArg π (congrArg (finPart D) (congrArg (incA D) (mul_inv_cancel₀ hx)))
    rw [map_mul, map_mul, map_mul, h, zero_mul, map_one, map_one, map_one] at this
    exact zero_ne_one this
  let t : (Fv D.host.F v)ˣ := Units.mk0 _ (hu _ (inv_ne_zero h0))
  let a : GL (Fin V.rank) (Fv D.host.F v) := Units.map (Matrix.scalar (Fin V.rank)).toMonoidHom t
  have ha : a.1 = Matrix.scalar (Fin V.rank) (π (finPart D (incA D ϖ⁻¹))) := rfl
  obtain ⟨z, hs, hz⟩ := hex a
  refine ⟨z, hs, fun k hk => hinj _ _ (suppAt_mul hk hs) (suppAt_mul hs hk) ?_, ?_⟩
  · rw [map_mul, map_mul, hz]
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, ha]
    exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).eq.symm
  · have h6 := comp_val (V := V) (π := π) (B := B) z
    rw [hz, ha] at h6
    exact scalar_parts π (fun w => finPart D (s w)) _ _ h3 _ (eq_scalar B h6.symm)
end GlobalTheory.DualSplitRel
