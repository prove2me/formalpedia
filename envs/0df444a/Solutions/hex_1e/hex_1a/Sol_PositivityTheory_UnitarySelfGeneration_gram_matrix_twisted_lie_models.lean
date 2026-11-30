-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.gram_matrix_twisted_lie_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:17:43.127031+00:00
-- url     : https://prove2.me/submissions/877f0deb-f9fd-4580-9651-e7c64ae39d73

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
import Definitions.hex_0a.hex_2b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GramMatrixTwistedLieModels
import Theorems.hex_96.hex_50.Thm_PositivityTheory_UnitarySelfGeneration_gr_half
import Theorems.hex_6b.hex_ce.Thm_PositivityTheory_UnitarySelfGeneration_gr_ip
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (g : HostAut H) (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (p : Cpt ξ) (t t' : SAB H X) (tp : SAB H (Spec (X.presheaf.stalk p.1))) (m : SABMap tp t (X.fromSpecStalk p.1)) (m' : SABMap (twistSAB tp g) t' (X.fromSpecStalk p.1)) (V : Type) [AddCommGroup V] [Module Ω V] (M : LieModel t.G ξ V) (M' : LieModel t'.G ξ V), (∀ e, ∃ v : Sp (DualNumber Ω) ⟶ tp.G.left, v ≫ m.φ = (M.pt e).left ∧ v ≫ m'.φ = (M'.pt e).left) → ∀ (z : Sp ℂ ⟶ X), centre z = p.1 → ∀ (r : ℕ) (b : Fin r → V) (Γ : Matrix (Fin r) (Fin r) ℂ), M.GramAt t.PP.L z b Γ ↔ M'.GramAt t'.PP.L z b Γ := by
  rintro E _ _ _ H g X Ω _ ξ ⟨q, hq⟩ t t' tp m m' V _ _ M M' tie z (rfl : centre z = q) r b Γ
  have hz : Spec.map (Scheme.stalkClosedPointTo z) ≫ X.fromSpecStalk (centre z) = z :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk z
  constructor
  · refine gr_half z m.cart m'.cart M M' tie (fun v₀ w₀ v w v' w' c a1 a2 a3 a4 hh => ?_) b Γ
    exact (gr_ip m' _ z hz v₀ w₀ v' w' c a3 a4).1 ((gr_ip m _ z hz v₀ w₀ v w c a1 a2).2 hh)
  · refine gr_half z m'.cart m.cart M' M (fun e => (tie e).imp fun _ h => h.symm)
      (fun v₀ w₀ v w v' w' c a1 a2 a3 a4 hh => ?_) b Γ
    exact (gr_ip m _ z hz v₀ w₀ v' w' c a3 a4).1 ((gr_ip m' _ z hz v₀ w₀ v w c a1 a2).2 hh)
end PositivityTheory.UnitarySelfGeneration
