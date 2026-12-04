-- Prove2me | solution 1 for GlobalTheory.FlagBundle.projPoints_of_projBundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:45:00.766819+00:00
-- url     : https://prove2.me/submissions/9ddb820f-2d07-4dc8-9d22-1c94a538d9b1

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_0a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModel
import Theorems.hex_bc.hex_63.Thm_GlobalTheory_FlagBundle_ProjPts_projPoints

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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
namespace GlobalTheory.FlagBundle
theorem _root_.solution : ∀ (F Ω Ω' : Type) [Field F] [Field Ω] [Algebra F Ω] [Field Ω']
    [Algebra F Ω'] (M : RatModel F Ω) (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (J : Type) [Fintype J]
    [DecidableEq J] (EE : M.Lat J) (s : J → Ω'), ProjBundle M EE M' φ f s → ProjPoints M EE M' φ f s :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H => GlobalTheory.FlagBundle.ProjPts.projPoints H
end GlobalTheory.FlagBundle
