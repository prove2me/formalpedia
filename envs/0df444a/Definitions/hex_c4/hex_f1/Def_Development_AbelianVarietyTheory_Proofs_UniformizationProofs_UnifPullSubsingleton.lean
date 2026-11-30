-- Prove2me | Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPullSubsingleton
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPullSubsingleton
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:42:53.434416+00:00
-- url     : https://prove2.me/theorems/c4f142b0-c905-5352-b084-4565bb686d11
-- title:
--   Unif Pull Subsingleton
-- statement:
--   Definitions and structural lemmas for Unif Pull Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UnifPullSubsingleton.lean

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ef.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_UniformizationBaseChange
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_04.hex_59.Thm_GlobalTheory_PullDegCompare_isPullDegEquiv_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PullDegCompare.isPullDegEquiv_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifPullCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification (CarriesAt PullIdent)
open GlobalTheory.IndefiniteRowSideFullHecke.UniformizationBaseChange (CarriesFam GrpPull RigPull UnifPull GenericInPsiLocus UnifBaseChange)
open GlobalTheory.PullDegCompare
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
section Bundle
end Bundle
section Main
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G']
omit [IsDomain R] [IsDomain R'] in
theorem isGrpPullback_of_bc (bc : G' ≅ (Over.pullback (specOf φ)).obj G) (hbc : IsMonHom bc.hom) :
    IsGrpPullback G' G (specOf φ) (bc.hom.left ≫ pullback.fst G.hom (specOf φ)) :=
  ((isGrpPullback_of_iso bc).comp (isGrpPullback_pullback G (specOf φ))).congr (Category.id_comp _) rfl
def toGrpPull (bc : G' ≅ (Over.pullback (specOf φ)).obj G) (hbc : IsMonHom bc.hom) : GrpPull φ G G' where
  F := bc.hom.left ≫ pullback.fst G.hom (specOf φ)
  cart := (isGrpPullback_of_bc bc hbc).1
  F_one := PolBaseChange.eSec_comm (isGrpPullback_of_bc bc hbc)
  F_mul := (isGrpPullback_iff (isGrpPullback_of_bc bc hbc).1).1 (isGrpPullback_of_bc bc hbc)
omit [IsDomain R] [IsDomain R'] in
theorem exists_toGrpPull_eq (p : GrpPull φ G G') :
    ∃ (bc : G' ≅ (Over.pullback (specOf φ)).obj G) (hbc : IsMonHom bc.hom), toGrpPull bc hbc = p := by
  obtain ⟨e, me, he⟩ := grpPullback_iso ((isGrpPullback_iff p.cart).2 p.F_mul)
    (isGrpPullback_pullback G (specOf φ))
  obtain ⟨F, cart, F₁, Fm⟩ := p
  dsimp only at he
  subst he
  exact ⟨e, me, rfl⟩
def grpPullEquiv (φ : R →+* R') (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
    (G' : Over (Spec (CommRingCat.of R'))) [GrpObj G'] :
    {bc : G' ≅ (Over.pullback (specOf φ)).obj G // IsMonHom bc.hom} ≃ GrpPull φ G G' :=
  Equiv.ofBijective (fun b => toGrpPull b.1 b.2)
    ⟨fun b b' H => Subtype.ext (Iso.ext (Over.OverMorphism.ext (pullback.hom_ext (congrArg GrpPull.F H)
      ((Over.w b.1.hom).trans (Over.w b'.1.hom).symm)))),
     fun p => let ⟨bc, hbc, e⟩ := exists_toGrpPull_eq p; ⟨⟨bc, hbc⟩, e⟩⟩
variable [IsCommMonObj G] [IsCommMonObj G']
def rigPullEquiv (p : GrpPull φ G G') (L : RigLB G) (L' : RigLB G') :
    {w : LB.Iso L'.L (L.L.pull p.F) // w.IsGen ∧
      LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec G') (fun _ => 1)) L'.rig
        (rigPullOf p.F (specOf φ) p.F_one L.L L.rig)} ≃ RigPull p L L' where
  toFun w := ⟨w.1, w.2.1, (rig_iff _ _ p.F_one _ _ w.1 L.rig L'.rig).1 w.2.2⟩
  invFun r := ⟨r.w, r.w_gen, (rig_iff _ _ p.F_one _ _ r.w L.rig L'.rig).2 r.w_rig⟩
  left_inv _ := rfl
  right_inv _ := rfl
variable {I : Ideal R} {I' : Ideal R'}
variable {D : DegData R I} {D' : DegData R' I'} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {A' : PolAV (Spec (CommRingCat.of (FractionRing R')))}
end Main
end GlobalTheory.UnifPullCompare


