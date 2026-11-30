-- Prove2me | solution 1 for GlobalTheory.HkFam.isFinite_and_etale_of_comp_of_finite_etale_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:28:39.288155+00:00
-- url     : https://prove2.me/submissions/1efa7230-34ce-4adf-a02f-b413b1bec43a

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FormallyUnramifiedOfCompOfEtaleOfSurjective
import Definitions.hex_53.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteAndEtaleOfCompOfFiniteEtaleCover
import Theorems.hex_93.hex_6d.Thm_GlobalTheory_etale_of_comp_of_etale_of_surjective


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
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory GlobalTheory.HkFam
namespace GlobalTheory.HkFam
theorem _root_.solution :
    ∀ (X Y Z : Scheme.{0}) (q : X ⟶ Y) (π : Y ⟶ Z), IsFinite q → Etale q → Surjective q → IsFinite (q ≫ π) → Etale (q ≫ π) → IsSeparated π → LocallyOfFinitePresentation π → IsFinite π ∧ Etale π := by
  intro X Y Z q π _ _ _ _ _ _ _
  have he : Etale π := GlobalTheory.etale_of_comp_of_etale_of_surjective q π
  have : UniversallyClosed π := UniversallyClosed.of_comp_surjective q π
  have : IsProper π := {}
  have : LocallyQuasiFinite π := by
    refine ⟨fun {U} hU {V} hV e => ?_⟩
    have h₁ := π.formallyUnramified_appLE hU hV e
    have h₂ := π.finiteType_appLE hU hV e
    algebraize [(π.appLE U V e).hom]
    exact inferInstanceAs (Algebra.QuasiFinite _ _)
  exact ⟨.of_isProper_of_locallyQuasiFinite _, he⟩
end GlobalTheory.HkFam
