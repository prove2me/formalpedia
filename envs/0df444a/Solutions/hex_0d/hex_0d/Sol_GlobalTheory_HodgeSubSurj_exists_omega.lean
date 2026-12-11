-- Prove2me | solution 1 for GlobalTheory.HodgeSubSurj.exists_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T20:58:47.943133+00:00
-- url     : https://prove2.me/submissions/f4c371a8-f620-4e8c-bdce-5cab460ea77f

import Mathlib
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjectiveImports
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceSurjective
import Theorems.hex_5a.hex_ae.Thm_GlobalTheory_HodgeSubSurj_isTangent_iff_ptMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_fd.hex_81.Thm_GlobalTheory_LieVB_TangentSurj_tangent_surjective
import Theorems.hex_3a.hex_01.Thm_GlobalTheory_LieVB_tangent_injective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_9d.hex_9d.Thm_GlobalTheory_OmegaGlobal_toOmega_bijective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.LieVB MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory GlobalTheory.HodgeSubSurj
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.HodgeSubSurj
theorem _root_.solution [QuasiSeparated G.hom] [Smooth G.hom] (f : Cris.Form (G.hom ≫ 𝟙 _)) :
    ∃ w : Γ(omega G, ⊤), ∀ x : Pdiv.LieG G, tanVal (A := G) x.1 f =
      (Scheme.ΓSpecIso (.of R)).hom (VB.dualApp (tangent x) le_top w) := by
  obtain ⟨w, hw⟩ := (OmegaGlobal.toOmega_bijective R G
    ⟨tangent_injective _ _, TangentSurj.tangent_surjective _ _⟩).2
    ⟨fun x => tanVal (A := G) x.1 f,
      fun x y _ => tanVal_mul ((isTangent_iff_ptMap _).2 x.2) ((isTangent_iff_ptMap _).2 y.2) f,
      fun a x _ => tanVal_epsScale a x.1 f⟩
  exact ⟨w, fun x => (congrArg (fun u => u.1 x) hw).symm⟩
end GlobalTheory.HodgeSubSurj
