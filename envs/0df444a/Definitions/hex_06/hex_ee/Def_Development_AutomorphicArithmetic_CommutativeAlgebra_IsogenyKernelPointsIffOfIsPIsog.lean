-- Prove2me | Definitions.hex_06.hex_ee.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsogenyKernelPointsIffOfIsPIsog
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_IsogenyKernelPointsIffOfIsPIsog
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T04:32:37.879123+00:00
-- url     : https://prove2.me/theorems/06eea8c7-d78a-5135-8edd-48f8ff323a55
-- title:
--   Isogeny Kernel Points Iff Of Is PIsog
-- statement:
--   Definitions and structural lemmas for Isogeny Kernel Points Iff Of Is PIsog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsogenyKernelPointsIffOfIsPIsog.lean

import Definitions.hex_e8.hex_88.Def_Development_AutomorphicArithmetic_SpecialMaps_QuotObjDefs
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_cd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomTorsionFree
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_fd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedPullbackMulPairIsoTensorPowSq
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughIsogenyOfKillsKernelStatement
import Definitions.hex_70.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntCastSmulIsogenyDegreeStatement
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFieldSmoothOfRelativeDimensionExistStatement
import Definitions.hex_17.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsDualPairStatement
import Definitions.hex_eb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiadditiveClassEqPoincarePullbackUniqueHomStatement
import Definitions.hex_0e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointUpToIntegerStatement
import Definitions.hex_90.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointUniqueAdditiveScalar
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointCancelNonzeroMultiple
import Definitions.hex_f8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvExp
import Definitions.hex_a4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsTypeTjPIsogeny
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeTorsionPointLocallyConstantGeomPoinStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_42.hex_ed.Thm_GlobalTheory_AbelianDim_connectedSpace_spec_of_isLocalRing
import Theorems.hex_6a.hex_bc.Thm_GlobalTheory_AbelianDim_exists_relDim_of_connected
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_c8.Thm_GlobalTheory_T_abelianScheme_field_smoothOfRelativeDimension_exists
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel UpperTheory.QO
namespace UpperTheory.KEq
section
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
end
section
open GlobalTheory.AV GlobalTheory.AV.AbVar
end
namespace AdjointAveraging
open GlobalTheory.BirigidPow
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
  {Ω : Type} [Field Ω] {σ : Sp Ω ⟶ Sp R}
noncomputable def av (o : Obj b N σ) : GlobalTheory.AV.AbVar Ω :=
  haveI : ConnectedSpace (Sp Ω) := GlobalTheory.AbelianDim.connectedSpace_spec_of_isLocalRing Ω
  { X := o.A
    ab := o.ab
    dim := (GlobalTheory.AbelianDim.exists_relDim_of_connected o.A o.ab).choose
    smooth := (GlobalTheory.AbelianDim.exists_relDim_of_connected o.A o.ab).choose_spec }
noncomputable def dg (o : Obj b N σ) : GlobalTheory.CechPic.Pic o.A.left :=
  val o.isLB (𝟙 o.A) (𝟙 o.A)
end AdjointAveraging
noncomputable def avOf {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
    {Ω : Type} [Field Ω] {σ : Sp Ω ⟶ Sp R} (o : Obj b N σ) : GlobalTheory.AV.AbVar Ω :=
  { X := o.A
    ab := o.ab
    dim := (GlobalTheory.T.abelianScheme_field_smoothOfRelativeDimension_exists Ω o.A o.ab).choose
    smooth := (GlobalTheory.T.abelianScheme_field_smoothOfRelativeDimension_exists Ω o.A o.ab).choose_spec }
section
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {Ω : Type} [Field Ω]
  {σ : Sp Ω ⟶ Sp R}
end
section
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ} {Ω : Type} [Field Ω]
  {σ : Sp Ω ⟶ Sp R}
def homSub (A B : Over (Sp Ω)) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B] :
    Subgroup (A ⟶ B) where
  carrier := {f | IsMonHom f}
  mul_mem' := fun {f g} hf hg => by
    have : IsMonHom f := hf
    have : IsMonHom g := hg
    exact inferInstanceAs (IsMonHom (lift f g ≫ μ[B]))
  one_mem' := by
    change IsMonHom (1 : A ⟶ B)
    rw [CategoryTheory.Hom.one_def]
    infer_instance
  inv_mem' := fun {f} hf => by
    have : IsMonHom f := hf
    change IsMonHom (f⁻¹)
    infer_instance
end
end UpperTheory.KEq
namespace UpperTheory.KEq
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
end UpperTheory.KEq
namespace UpperTheory.KEq
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
end UpperTheory.KEq


