-- Prove2me | solution 1 for GlobalTheory.UT.IndComp.exists_twist_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:49:52.398785+00:00
-- url     : https://prove2.me/submissions/3d1ee181-c9b3-4940-b508-d501cbdc24af

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaOperatorsProjectiveRepresentation
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EndoEqOfSections
import Definitions.hex_32.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InducedFrobeniusCompUniqueOrigin
import Theorems.hex_f5.hex_d6.Thm_GlobalTheory_VVRank_isTwistPull_of_sv
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_VVRank_sv_of_isTwistPull
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.IndComp
variable {S : Scheme.{0}} {A T : Over S} [GrpObj A] {L : LB A.left}
namespace GlobalTheory.UT.IndComp
theorem _root_.solution (hL : L.IsLB) (ψ ψ' : T ⊗ A ⟶ T ⊗ A) (n : ℤ)
    (α : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, (ψ ≫ snd _ _).left] ![n, -n]))
    (α' : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, (ψ' ≫ snd _ _).left] ![n, -n]))
    (hα : α.IsGen) (hα' : α'.IsGen) :
    ∃ β : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, ((ψ ≫ ψ') ≫ snd _ _).left] ![n, -n]), β.IsGen ∧
      ∀ t u v : LB.Sec (LPow A L n T), IsTwistPull A L ψ' (ψ' ≫ snd _ _) rfl n n α' t u →
        IsTwistPull A L ψ (ψ ≫ snd _ _) rfl n n α u v →
        IsTwistPull A L (ψ ≫ ψ') ((ψ ≫ ψ') ≫ snd _ _) rfl n n β t v := by
  obtain ⟨β, hβ, hv⟩ := exists_gen hL (φ' := ![(snd T A).left, ((ψ ≫ ψ') ≫ snd _ _).left]) (ε' := ![n, -n])
    (fun U _ h => by
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, zpow_neg, Over.comp_left, Category.assoc]
      rw [_root_.mul_assoc, inv_mul_cancel_left])
    (LB.mulGen L _ _ _ _ α (LB.pullGen L _ _ α' ψ.left))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hα (DVR.pullGen_isGen _ _ _ _ hα' _))
  refine ⟨β, hβ, fun t u v hu hv' => VVRank.isTwistPull_of_sv A hL hβ fun y J hJ => ?_⟩
  rw [VVRank.sv_of_isTwistPull A hv' (𝟙 _) y hJ, VVRank.sv_of_isTwistPull A hu _ y hJ, hv _ _ y J hJ, val_mul hJ,
    val_pull hJ, Units.val_mul, _root_.mul_assoc, Over.comp_left _ _ _ ψ ψ', Category.assoc]
end GlobalTheory.UT.IndComp
