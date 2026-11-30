-- Prove2me | solution 1 for Formalism.L2.Pj.herm_mulVec_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:49.415786+00:00
-- url     : https://prove2.me/submissions/3e370104-239d-47c3-881d-215646a97451

import Definitions.hex_84.hex_5c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PerFrLact
import Definitions.hex_27.hex_b4.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace Formalism.L2.Pj
theorem _root_.solution (G : Matrix (Fin r) (Fin r) E) (γ : Matrix (Fin r) (Fin r) E) (c : 𝓞 E) (u : Fin r → E) :
    γ *ᵥ (c • u) = c • (γ *ᵥ u) := Matrix.mulVec_smul γ c u
end Formalism.L2.Pj
