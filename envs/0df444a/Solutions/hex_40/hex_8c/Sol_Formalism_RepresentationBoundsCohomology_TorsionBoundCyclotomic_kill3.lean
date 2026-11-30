-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.kill3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:28:36.236362+00:00
-- url     : https://prove2.me/submissions/af74699f-5912-42bd-9e37-f50353005ec3

import Definitions.hex_8c.hex_59.Def_Formalism_WachLatticeTwists_HodgeTateChains_XiAdicFiltrationData
import Definitions.hex_ca.hex_79.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Imports
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Theorems.hex_c3.hex_f1.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_twistKill
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_ad.hex_48.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_killSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatKill3 := by
  intro ℓ _ u s hs h2 hu e K ⟨h0, hex, htw⟩ x
  refine killSum ℓ (fun k => K.H k) (fun k => K.Gr k) K.f K.p
    (fun k => 1 + s + padicValNat ℓ (e - k)) e h0 hex (fun k hk y => ?_) x
  obtain ⟨hI, hT4, hT3⟩ := htw k hk
  have h := twistKill ℓ u s hs h2 hu ((k : ℤ) - e) (by omega) (K.Gr k) (K.tw k) hI hT4 hT3 y
  have hv : padicValInt ℓ ((k : ℤ) - e) = padicValNat ℓ (e - k) := by
    unfold padicValInt
    congr 1
    omega
  rw [hv] at h
  exact h
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
