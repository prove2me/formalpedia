-- Prove2me | solution 1 for Formalism.L2.link_eta_of_hecke_standard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:00:11.782725+00:00
-- url     : https://prove2.me/submissions/bf1780f3-085f-4f7d-87aa-6a9df4cfdb16

import Definitions.hex_d6.hex_6b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverMain
import Definitions.hex_6d.hex_ed.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HostConj
import Theorems.hex_6e.hex_33.Thm_Formalism_L2_locs_cover_twists_of_hecke
import Theorems.hex_44.hex_36.Thm_Formalism_L2_linkEta_iff_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : ReciprocityTheory.ChartRestriction.L3H.HeckeStdStatement)
    (hfam : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ (M : MtFam (Fm.D x i)) (_ : NormalizedLocalCompatibility (Fm.D x i) M),
      HeckeTied (Fm.D x i) M) :
    Formalism.MainNotions.LinkEta Fm :=
  (linkEta_iff_tw Fm).2 (locs_cover_twists_of_hecke Fm h hfam)
end Formalism.L2
