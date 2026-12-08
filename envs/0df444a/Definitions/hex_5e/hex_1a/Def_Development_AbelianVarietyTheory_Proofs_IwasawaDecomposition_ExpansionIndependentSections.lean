-- Prove2me | Definitions.hex_5e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSections
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionIndependentSections
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:45:38.236712+00:00
-- url     : https://prove2.me/theorems/5e1abce8-ccbc-595c-92e4-799c66327a73
-- title:
--   Expansion Independent Sections
-- statement:
--   Definitions and structural lemmas for Expansion Independent Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionIndependentSections.lean

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_43.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ScalCompSpecMap
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GenBasis
section Expansion
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
abbrev SecKM (U : UnifPre I D A G) (N : ℕ) : Type :=
  SecOver (pullback.snd G.hom (jK R))
    (LB.LinComb U.LG.L (K := Fin 1) (fun _ => pullback.fst G.hom (jK R)) (fun _ => (N : ℤ)))
def resK (U : UnifPre I D A G) (N : ℕ) : SecG U N →ₛₗ[algebraMap R (FractionRing R)] SecKM U N :=
  pullOver U.LG.L _ (pullback.condition (f := G.hom) (g := jK R)) (fun _ => (Category.comp_id _).symm)
end Expansion
section Basis
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] [GeometricallyConnected G.hom] (hR : AdmBase R I) (U : Unif I D A G) {N : ℕ} (hN : 1 ≤ N)
  {n : ℕ} (b : Fin n → SecKM U.toUnifPre N) (Φ : Fin n → Fam D.toPre (FractionRing R) N)
  (hb : ∀ i, U.Expands N (b i) (Φ i))
include hR hN hb
end Basis
section Transfer
variable {R : Type} [CommRing R] [IsDomain R] (G : Over (Sp R))
abbrev genO : Over (Sp R) := Over.mk (pullback.snd G.hom (jK R) ≫ jK R)
abbrev baseK (R : Type) [CommRing R] [IsDomain R] : Over (Sp R) := Over.mk (spMap (algebraMap R (FractionRing R)))
def toGen : pullback G.hom (jK R) ⟶ (baseK R ⊗ G).left :=
  (lift (Over.homMk (pullback.snd G.hom (jK R)) rfl : genO G ⟶ baseK R)
    (Over.homMk (pullback.fst G.hom (jK R)) pullback.condition : genO G ⟶ G)).left
def fromGen : (baseK R ⊗ G).left ⟶ pullback G.hom (jK R) :=
  pullback.lift (snd (baseK R) G).left (fst (baseK R) G).left
    ((Over.w (snd (baseK R) G)).trans (Over.w (fst (baseK R) G)).symm)
theorem toGen_snd : toGen G ≫ (snd (baseK R) G).left = pullback.fst G.hom (jK R) := by
  rw [toGen, ← Over.comp_left, lift_snd]; rfl
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} [GrpObj G]
  [IsCommMonObj G] (U : Unif I D A G) {N n : ℕ} (σ : Fin n → H0 U.LG.L N)
abbrev toK (s : LB.Sec (LPow G U.LG.L (N : ℤ) (baseK R))) : SecKM U.toUnifPre N :=
  VVRank.pullTo (φ := fun _ : Fin 1 => (snd (baseK R) G).left) (ε := fun _ => (N : ℤ)) s (toGen G)
    (fun _ => toGen_snd G)
end Transfer
end GlobalTheory.GenBasis


