-- Prove2me | Definitions.hex_b3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyPositivePolarizationProjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyPositivePolarizationProjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:31:13.62547+00:00
-- url     : https://prove2.me/theorems/b3b7b5e1-bd6e-5ecc-9bac-9e10bac9e1a5
-- title:
--   Totally Positive Polarization Projective
-- statement:
--   Definitions and structural lemmas for Totally Positive Polarization Projective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotallyPositivePolarizationProjective.lean

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_a9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformizationStatement
import Definitions.hex_cc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertLineBundleStatement
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverBaseChangeOfProperQuasiProjective
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProperAndExistsIsAmpleLB
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_89.hex_c5.Thm_GlobalTheory_RelAmpleQProj_isQProjOver_of_relAmple
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_ad.hex_3e.Thm_GlobalTheory_isProjOver_of_isProper_of_isImmersion
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RealMult.ProjOverC
theorem isProjOver_A : ∀ (F : Type) [Field F] [NumberField F] (𝔠 : FracId F) (X : Obj F 𝔠 (Sp ℂ)) (c : 𝔠.elt),
    IsTotPos (c : F) → IsProjOver X.A.hom := by
  intro F _ _ 𝔠 X c hc
  have hL : (X.diag c).IsLB := LB.isLB_pull (X.isLB c) _
  have hq : IsQProjOver (X.A.hom ≫ 𝟙 (Sp ℂ)) :=
    GlobalTheory.RelAmpleQProj.isQProjOver_of_relAmple ℂ (Sp ℂ) (𝟙 _) X.A (X.diag c)
      (GlobalTheory.ZM.OnePoint.isQProjOver_id ℂ) hL (X.pos c hc)
  rw [Category.comp_id] at hq
  have hp : IsProper X.A.hom := X.ab.proper
  have : IsProper (𝟙 X.A.left ≫ X.A.hom) := by rw [Category.id_comp]; exact hp
  have h := GlobalTheory.isProjOver_of_isProper_of_isImmersion (𝟙 X.A.left) hq
  rwa [Category.id_comp] at h
example : ∀ (F : Type) [Field F] [NumberField F] (𝔠 : FracId F) (X : Obj F 𝔠 (Sp ℂ)) (c : 𝔠.elt),
    IsTotPos (c : F) → IsProjOver X.A.hom := isProjOver_A
end GlobalTheory.RealMult.ProjOverC


