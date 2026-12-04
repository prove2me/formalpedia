-- Prove2me | solution 1 for GlobalTheory.T.projective_bundle_points_of_rational_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:21:07.006166+00:00
-- url     : https://prove2.me/submissions/ca9e4619-cb36-40a7-88bc-ffa650aa229d

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModel
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_f9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModelStatement
import Theorems.hex_3c.hex_8d.Thm_GlobalTheory_FlagBundle_projPoints_of_projBundle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F Ω Ω' : Type) [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω'] (M : RatModel F Ω) (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (J : Type) [Fintype J] [DecidableEq J] (EE : M.Lat J) (s : J → Ω'), ProjBundle M EE M' φ f s → ProjPoints M EE M' φ f s := by
  first | exact @GlobalTheory.FlagBundle.projPoints_of_projBundle | exact GlobalTheory.FlagBundle.projPoints_of_projBundle | (intros; apply GlobalTheory.FlagBundle.projPoints_of_projBundle <;> assumption)
end _root_.GlobalTheory.T
