-- Prove2me | solution 1 for GlobalTheory.EmbPull.exists_pow_extend_secM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:56.080293+00:00
-- url     : https://prove2.me/submissions/901b7b87-167c-4c87-81a3-480357e6155b

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Theorems.hex_4a.hex_b7.Thm_GlobalTheory_EmbPull_exists_pow_extend
import Theorems.hex_2a.hex_7c.Thm_GlobalTheory_EmbPull_qcqs
import Theorems.hex_2c.hex_e7.Thm_GlobalTheory_EmbPull_opensRange_whisker
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_MulFinite_gs_pow
import Theorems.hex_dc.hex_5c.Thm_GlobalTheory_PushInv_gs_smul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbPull
open ReciprocityTheory.ChartRestriction.G.Out VVRank TopologicalSpace
variable {S : Scheme.{0}} (P : PolAV S) {T T' : Over S}
namespace GlobalTheory.EmbPull
theorem _root_.solution [IsAffine T.left] (a : ℤ) (f : Γ(T.left, ⊤))
    (x : SecM P.A P.L a (overRes (T.left.basicOpen f))) :
    ∃ (n : ℕ) (u : SecM P.A P.L a T), pullM P.A P.L a (overResι (T.left.basicOpen f)) u =
      (overResι (T.left.basicOpen f)).left.appTop.hom (f ^ n) • x := by
  obtain ⟨_, _⟩ := qcqs P (T := T)
  have := isOpenImmersion_whisker P (T.left.basicOpen f)
  obtain ⟨n, u, hu⟩ := exists_pow_extend P.isLB (φ := fun _ : Fin 1 => (snd T P.A).left) (ε := fun _ => a)
    (overResι (T.left.basicOpen f) ▷ P.A).left (fun _ => whisker_snd_left P.A _) _ (opensRange_whisker P f)
    (SecM.toSec P.A x)
  refine ⟨n, SecM.ofSec P.A u, Subtype.ext (funext fun j => fn_ext fun z hz => (hu j z hz).trans ?_)⟩
  refine Eq.trans (congrArg (· * _) ?_) (PushInv.gs_smul P.A P.L _ a _ x j z hz).symm
  refine Eq.trans ?_ (gs_pull _ (overResι (T.left.basicOpen f)).left z ⊤ trivial _).symm
  rw [LBGerm.gs_pow _ z ⊤ trivial, ← (isPullback_whisker P.A (overResι (T.left.basicOpen f))).w]
  exact congrArg (· ^ n) (gs_pull _ (fst T P.A).left z ⊤ trivial f)
end GlobalTheory.EmbPull
