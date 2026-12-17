-- Prove2me | solution 1 for GlobalTheory.SiegelAway.isIso_of_dim_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:48:26.954382+00:00
-- url     : https://prove2.me/submissions/97d93116-c4fc-4cff-8ada-1d5086b825bc

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
import Definitions.hex_0b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNumberFieldPointSiegelFamilyKnownValue
import Definitions.hex_82.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundle
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLevelOfIsAlgClosed
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_6b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelAfterExtension
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_10.hex_48.Thm_GlobalTheory_OpenSubgroupScheme_range_eq_univ
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_a5.hex_ce.Thm_GlobalTheory_isOpenImmersion_of_section_of_etale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SiegelAway
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw GlobalTheory.SiegelTor
namespace GlobalTheory.SiegelAway
theorem _root_.solution {K : Type} [Field K] (P : Out.PolAV (Sp K)) (hg : P.g = 0) : IsIso P.A.hom := by
  have := P.isAb.proper
  have := P.isAb.geomConnected
  have : Etale P.A.hom := (Etale.iff_smoothOfRelativeDimension_zero _).2 (hg ▸ P.smoothDim)
  let e : Sp K ⟶ P.A.left := (1 : Out.baseOver (Sp K) ⟶ P.A).left
  have he : e ≫ P.A.hom = 𝟙 _ := Over.w _
  have := isOpenImmersion_of_section_of_etale P.A.hom e he
  have : IsClosedImmersion (e ≫ P.A.hom) := by rw [he]; infer_instance
  have : IsClosedImmersion e := IsClosedImmersion.of_comp e P.A.hom
  have : ConnectedSpace P.A.left := GeometricallyConnected.connectedSpace_of_subsingleton P.A.hom
  have hs : Function.Surjective e := by
    rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨e.isClosedEmbedding.isClosed_range, e.isOpenEmbedding.isOpen_range⟩
      ⟨_, (default : PrimeSpectrum K), rfl⟩
  have : IsIso e := (isIso_iff_isOpenImmersion_and_surjective e).2 ⟨inferInstance, ⟨hs⟩⟩
  have : IsIso (e ≫ P.A.hom) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_left e P.A.hom
end GlobalTheory.SiegelAway
