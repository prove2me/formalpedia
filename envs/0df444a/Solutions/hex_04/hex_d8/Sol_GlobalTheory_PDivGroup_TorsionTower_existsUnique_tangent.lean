-- Prove2me | solution 1 for GlobalTheory.PDivGroup.TorsionTower.existsUnique_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:25:55.704105+00:00
-- url     : https://prove2.me/submissions/5f2a73c3-c0ec-415b-889a-5b669fb6c010

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_30.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturalityStatement
import Definitions.hex_f1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSmulStatement
import Definitions.hex_90.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqZeroPointEqOfCotangentFormEqStatement
import Definitions.hex_bd.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSurjectiveOntoDualStatement
import Definitions.hex_50.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupScheStatement
import Definitions.hex_07.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCotangentFrameSmoothGroupSchemeStatement
import Definitions.hex_69.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityModuleStatement
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityLinearStatement
import Definitions.hex_75.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiInjectiveCriterionStatement
import Definitions.hex_07.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityFamilyStatement
import Definitions.hex_2c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityPairStatement
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentInverseLimitCompatibleStatement
import Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTangent
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_33.hex_82.Thm_GlobalTheory_OmegaGlobal_isQuasicoherent_of_frames
import Theorems.hex_89.hex_f9.Thm_GlobalTheory_T_cotangent_inverse_limit_compatible
import Theorems.hex_a6.hex_8b.Thm_GlobalTheory_T_exists_cotangent_frame_smooth_groupScheme
import Theorems.hex_e7.hex_10.Thm_GlobalTheory_T_finite_projective_cotangentGlobalSections_groupScheme
import Theorems.hex_99.hex_08.Thm_GlobalTheory_T_sqZeroPoint_eq_of_cotangentForm_eq
import Theorems.hex_6e.hex_8b.Thm_GlobalTheory_T_tangent_Phi_injective_criterion
import Theorems.hex_96.hex_c2.Thm_GlobalTheory_T_tangent_Phi_naturality_family
import Theorems.hex_c8.hex_0b.Thm_GlobalTheory_T_tangent_Phi_naturality_linear
import Theorems.hex_32.hex_a8.Thm_GlobalTheory_T_tangent_Phi_naturality_module
import Theorems.hex_72.hex_cb.Thm_GlobalTheory_T_tangent_Phi_naturality_pair
import Theorems.hex_9b.hex_9e.Thm_GlobalTheory_T_tangent_Phi_smul
import Theorems.hex_d1.hex_64.Thm_GlobalTheory_T_tangent_Phi_sqZero_naturality
import Theorems.hex_35.hex_0d.Thm_GlobalTheory_T_tangent_Phi_surjective_onto_dual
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (mulN)
open GlobalTheory.SqZeroPt GlobalTheory.PDivGroup GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PDiv
namespace GlobalTheory.PDivGroup.TorsionTower
theorem _root_.solution : ∀ (p : ℕ) (O : Type) [CommRing O]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (G : GlobalTheory.PDivGroup p O) (A : Over (Sp O))
    [GrpObj A] [Smooth A.hom] (t : G.TorsionTower A) (x : G.Lie), ∃! v : epsR O ⟶ A, t.LieCorr x v := by
  intro p O _ _ G A _ _ t x
  have hfr := GlobalTheory.T.exists_cotangent_frame_smooth_groupScheme O A
  haveI hq : (GlobalTheory.LieVB.omega A).IsQuasicoherent := GlobalTheory.OmegaGlobal.isQuasicoherent_of_frames hfr
  obtain ⟨hfin, hproj⟩ := GlobalTheory.T.finite_projective_cotangentGlobalSections_groupScheme O A hfr
  have hnat := GlobalTheory.T.tangent_Phi_sqZero_naturality O
  have hinj := GlobalTheory.T.sqZeroPoint_eq_of_cotangentForm_eq O A hq
  have hsurj := GlobalTheory.T.tangent_Phi_surjective_onto_dual O A hq
  have hspec := GlobalTheory.T.tangent_Phi_naturality_module p O G A t (hnat · · A)
  have hl : ∀ n (c : O) w, cn t n (c • w) = c • cn t n w := fun n c w => GlobalTheory.T.tangent_Phi_smul O _ A _ _ c w
  have hres := GlobalTheory.T.tangent_Phi_naturality_linear p O G A t (hnat · · A)
  have hon := GlobalTheory.T.cotangent_inverse_limit_compatible p O G A t hfin (GlobalTheory.T.tangent_Phi_injective_criterion p O G A t hinj hspec)
    (GlobalTheory.T.tangent_Phi_naturality_family p O G A t hfin hproj (hnat · · A) hsurj hspec) hres hl
  have htan := GlobalTheory.T.tangent_Phi_naturality_pair p O G A t (hnat · · A) hspec
  let c : Wmod A →ₗ[O] G.omega :=
    { toFun := fun w => ⟨fun n => cn t n w, fun n => hres n w⟩
      map_add' := fun w w' => Subtype.ext (funext fun n => map_add (cn t n) w w')
      map_smul' := fun a w => Subtype.ext (funext fun n => hl n a w) }
  have hmk : ∀ (n : ℕ) (a b : O), a ≡ b [SMOD (Ideal.span {(p : O)} ^ n • ⊤ : Submodule O O)] ↔
      (Ideal.Quotient.mk _ a : ModPow p O n) = Ideal.Quotient.mk _ b := fun n a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.Quotient.eq]
  have hu : ∀ a b : O, (∀ n, (Ideal.Quotient.mk _ a : ModPow p O n) = Ideal.Quotient.mk _ b) →
      a = b := fun a b h => sub_eq_zero.1 <| IsHausdorff.haus' (I := Ideal.span {(p : O)}) _
        fun n => SModEq.zero.2 (SModEq.sub_mem.1 ((hmk n a b).2 (h n)))
  obtain ⟨v, hv0, hvμ⟩ := hsurj (x ∘ₗ c)
  have hv : IsTangent v := congrArg Over.Hom.left hv0
  refine ⟨v, (t.lieCorr_iff hv x).2 fun n u => ?_, fun y hy => ?_⟩
  · obtain ⟨w, hw⟩ := hon u
    have e : u = c w := Subtype.ext (funext fun n => (hw n).symm)
    rw [← hw n, htan v hv hv0 n w, hvμ, e]
    rfl
  · have hy' : IsTangent y := hy.1
    have hy0 : zeroSec O O ≫ y = η[A] := Over.OverMorphism.ext hy'
    refine hinj O y v hy0 hv0 fun w => ?_
    rw [hvμ]
    refine hu _ _ fun n => ?_
    rw [← htan y hy' hy0 n w]
    exact ((t.lieCorr_iff hy' x).1 hy n (c w)).symm
end GlobalTheory.PDivGroup.TorsionTower
