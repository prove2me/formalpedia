-- Prove2me | solution 1 for GlobalTheory.T.family_identities_descend_field_to_dedekind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:07:53.907204+00:00
-- url     : https://prove2.me/submissions/3f24e4f0-f4f9-4814-8002-c0b02314675f

import Mathlib
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyIdentitiesDescendFieldToDedekind
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyIdentitiesDescendFieldToDedekindStatement
import Theorems.hex_c9.hex_5e.Thm_GlobalTheory_FamDescent_isFam_descend


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDedekindDomain R] (ω : R) (C : Ell H R ω) (D : Datum H) (h : D.La → D.La → OK H) (T : PAT H (Sp R)) (L : Submodule (𝓞 E) D.La) (ψ : L → (C.P.A ⟶ T.t.G)) (k : Type) [Field k] (ω' : k) (C' : Ell H k ω') (f : R →+* k) (φ : C'.P.A.left ⟶ C.P.A.left) (T' : PAT H (Sp k)) (m : SABMap T'.t T.t (spMap f)) (ψ' : L → (C'.P.A ⟶ T'.t.G)), Function.Injective f → EllMap C' C f φ → (∀ a, (ψ' a).left ≫ m.φ = φ ≫ (ψ a).left) → IsFam C' T' h L ψ' → IsFam C T h L ψ := by
  first | exact @GlobalTheory.FamDescent.isFam_descend | exact GlobalTheory.FamDescent.isFam_descend | (intros; apply GlobalTheory.FamDescent.isFam_descend <;> assumption)
end _root_.GlobalTheory.T
