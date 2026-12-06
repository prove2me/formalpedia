-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.PSupp.isQuasicoherent_of_secs_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:05.728111+00:00
-- url     : https://prove2.me/submissions/7c487d5d-9e7a-42a2-9991-84cd94731d10

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_e0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuasicoherentOfSecsImage
import Theorems.hex_c6.hex_a0.Thm_GlobalTheory_CompanionTheory_GE_PSupp_secs_mk
import Theorems.hex_55.hex_ad.Thm_GlobalTheory_CompanionTheory_GE_PSupp_restrict_map_app
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_87.hex_f4.Thm_GlobalTheory_T_subobject_le_iff_affine_sections
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_0e.hex_2c.Thm_P2M_GroundTheory_Arith_SchemeCoh_range_kernel___cokernel___app_b5955bd6202c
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp
namespace GlobalTheory.CompanionTheory.GE.PSupp
theorem _root_.solution {X : Scheme.{0}} (O : X.Opens) {P : X.Modules}
    {E : (O : Scheme.{0}).Modules} (hP : P.IsQuasicoherent) (hE : E.IsQuasicoherent)
    (f : P.restrict O.ι ⟶ E) (Bb : Subobject P) (hBb : (Bb : X.Modules).IsQuasicoherent)
    (B : Subobject E)
    (hB : ∀ (W : (O : Scheme.{0}).Opens), IsAffineOpen W → secs B W =
      (fun x => f.app W ((P.restrictAppIso O.ι W).inv x)) '' secs Bb (O.ι ''ᵁ W)) :
    (B : (O : Scheme.{0}).Modules).IsQuasicoherent := by
  let g : (Bb : X.Modules).restrict O.ι ⟶ E := (Scheme.Modules.restrictFunctor O.ι).map Bb.arrow ≫ f
  have hBr : ((Bb : X.Modules).restrict O.ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor O.ι _
  have hs : ∀ U : (O : Scheme.{0}).affineOpens,
      secs B (U : (O : Scheme.{0}).Opens) =
        secs (Subobject.mk (kernel.ι (cokernel.π g))) (U : (O : Scheme.{0}).Opens) := by
    intro U
    rw [secs_mk, range_kernel_ι_cokernel_π_app g U.2, hB _ U.2]
    ext m
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨((Bb : X.Modules).restrictAppIso O.ι (U : (O : Scheme.{0}).Opens)).inv y, ?_⟩
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, restrict_map_app, Iso.inv_hom_id_apply]
    · rintro ⟨y, rfl⟩
      refine ⟨_, ⟨((Bb : X.Modules).restrictAppIso O.ι (U : (O : Scheme.{0}).Opens)).hom y, rfl⟩, ?_⟩
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, restrict_map_app]
  have hEq : B = Subobject.mk (kernel.ι (cokernel.π g)) :=
    le_antisymm ((GlobalTheory.T.subobject_le_iff_affine_sections _ _).2 fun U => (hs U).subset)
      ((GlobalTheory.T.subobject_le_iff_affine_sections _ _).2 fun U => (hs U).symm.subset)
  have hK : (kernel (cokernel.π g)).IsQuasicoherent := inferInstance
  rw [hEq]
  exact GlobalTheory.QCoh.isQuasicoherent_of_iso (Subobject.underlyingIso (kernel.ι (cokernel.π g))).symm
end GlobalTheory.CompanionTheory.GE.PSupp
