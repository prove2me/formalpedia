-- Prove2me | Definitions.hex_85.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisPullbackMatrixInvariantFieldsRaynaud
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisPullbackMatrixInvariantFieldsRaynaud
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:45:34.227108+00:00
-- url     : https://prove2.me/theorems/85520702-a092-58b9-b159-3b9b533fee87
-- title:
--   Exists Basis Pullback Matrix Invariant Fields Raynaud
-- statement:
--   Definitions and structural lemmas for Exists Basis Pullback Matrix Invariant Fields Raynaud, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisPullbackMatrixInvariantFieldsRaynaud.lean

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_76.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisRaynaudTangentInvariantFields
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_b8.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCommGroupSchemeHomTangentAtOriginSurjectivStatement
import Definitions.hex_95.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldOfTangentVectorLinearCombinaStatement
import Definitions.hex_08.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldPullbackAlongGroupHomStatement
import Theorems.hex_ae.hex_ac.Thm_Formalism_L2_Pj_smT_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5a.hex_11.Thm_GlobalTheory_SiegelDescent_one_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_f7.hex_bf.Thm_GlobalTheory_TanMod_smT_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.InvFactor
section Lie
variable {R : Type} [CommRing R] {G B : Over (Sp R)} [GrpObj G] [GrpObj B] [IsCommMonObj G] [IsCommMonObj B]
theorem smT_comp (a : R) (v : overAt (𝟙 (Sp R)) (DualNumber R) ⟶ G) (φ : G ⟶ B) :
    smT (𝟙 (Sp R)) a (v ≫ φ) = smT (𝟙 (Sp R)) a v ≫ φ := (Category.assoc _ _ _).symm
def lieMap (q : G ⟶ B) [IsMonHom q] : TanM (𝟙 (Sp R)) G →ₗ[R] TanM (𝟙 (Sp R)) B where
  toFun v := ReciprocityTheory.ChartRestriction.G.PullbackSections.mkT (tv v ≫ q) (by rw [smT_comp, ReciprocityTheory.ChartRestriction.G.PullbackSections.tv_mem, MonObj.one_comp])
  map_add' u v := ReciprocityTheory.ChartRestriction.G.PullbackSections.tanM_ext (MonObj.mul_comp (tv u) (tv v) q)
  map_smul' a v := ReciprocityTheory.ChartRestriction.G.PullbackSections.tanM_ext (smT_comp a (tv v) q).symm
end Lie
end GlobalTheory.InvFactor


