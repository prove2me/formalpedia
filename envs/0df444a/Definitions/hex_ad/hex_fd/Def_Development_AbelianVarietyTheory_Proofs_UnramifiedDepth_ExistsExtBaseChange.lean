-- Prove2me | Definitions.hex_ad.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsExtBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsExtBaseChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:21:05.434256+00:00
-- url     : https://prove2.me/theorems/adfd1c3e-f91e-5b89-89db-eaf9f243ae6f
-- title:
--   Exists Ext Base Change
-- statement:
--   Definitions and structural lemmas for Exists Ext Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsExtBaseChange.lean

import Mathlib
import Definitions.hex_16.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_PsJetEqToJetOfNonempty
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_74.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsoIffAt
import Definitions.hex_b2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleOfGenericIso
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_d7.hex_13.Thm_GlobalTheory_UnifPullRig_eSec_fstG
import Theorems.hex_79.hex_54.Thm_GlobalTheory_UnifPullRig_eSec_pG
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d9.hex_37.Thm_P2M_GlobalTheory_WCub_tri_th__d2b9dc26ad83
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_bb.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_eSec_pG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.Pj Formalism.L2.FormalSeriesBounds
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SpecialFibreExt
section Groups
variable {S S' : Scheme.{0}} {f : S' ⟶ S}
end Groups
section Cube
variable {S S' S'' : Scheme.{0}} {G : Over S} {G' : Over S'} {G'' : Over S''} [GrpObj G] [IsCommMonObj G] [GrpObj G']
  [IsCommMonObj G'] [GrpObj G''] [IsCommMonObj G'']
def comp (m' : CubeMap G'' G') (m : CubeMap G' G) : CubeMap G'' G where
  F := m'.F ≫ m.F
  F3 := m'.F3 ≫ m.F3
  e := m'.e ≫ m.e
  e_comm := by rw [← Category.assoc, m'.e_comm, Category.assoc, m.e_comm, Category.assoc]
  psum_comm I := by rw [← Category.assoc, m'.psum_comm, Category.assoc, m.psum_comm, Category.assoc]
end Cube
section Level
open GlobalTheory.WCub GlobalTheory.UnifPullRig
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable (I G) in

def cubeFst (e : ℕ) : CubeMap (thickObj R I e G) G where
  F := (fstG I e G).left
  F3 := tri (thick R I e) (fstG I e G) (x3 _)
  e := thick R I e
  e_comm := eSec_fstG I e G
  psum_comm J := (tri_thφ (thick R I e) (fstG I e G) (x3 _) (𝟙 _) (Category.id_comp _).symm (⟨J⟩ : thK.{0})).symm
def cubeAb {D : DegPre R} {e : ℕ} (g : GtCoord I D e G) : CubeMap (thickObj R I e G) D.P.A where
  F := g.pG.left
  F3 := tri (thick R I e) g.pG (x3 _)
  e := thick R I e
  e_comm := eSec_pG I g
  psum_comm J := by
    have := g.q_hom
    exact (tri_thφ (thick R I e) g.pG (x3 _) g.q rfl (⟨J⟩ : thK.{0})).symm
end Level
end GlobalTheory.SpecialFibreExt


