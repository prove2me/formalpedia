-- Prove2me | solution 1 for GlobalTheory.T.cmLinearHomCoordinateLattice_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:30:25.049314+00:00
-- url     : https://prove2.me/submissions/c736ea8e-906a-40a2-9fa0-e6386e74836e

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLinearHomCoordinateLatticeFg
import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_19.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLinearHomCoordinateLatticeFgStatement
import Theorems.hex_cb.hex_02.Thm_GlobalTheory_FlatCM_HomLat_lat_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0),
    (GlobalTheory.FlatCM.HomLat.lat X).FG := by
  first | exact @GlobalTheory.FlatCM.HomLat.lat_fg | exact GlobalTheory.FlatCM.HomLat.lat_fg | (intros; apply GlobalTheory.FlatCM.HomLat.lat_fg <;> assumption)
end _root_.GlobalTheory.T
