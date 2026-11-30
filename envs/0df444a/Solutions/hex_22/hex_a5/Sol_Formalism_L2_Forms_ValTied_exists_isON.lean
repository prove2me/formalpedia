-- Prove2me | solution 1 for Formalism.L2.Forms.ValTied.exists_isON
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:35:32.734698+00:00
-- url     : https://prove2.me/submissions/61a023af-e36e-4d15-979c-d2bc9ca780af

import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Theorems.hex_96.hex_03.Thm_Formalism_L2_Forms_exists_isON_of_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
namespace Formalism.L2.Forms
namespace ValTied
theorem _root_.solution {D : D7} {u : D.what₂.Word} {eV : (D.mem u).A.vT ≃ PlT D u} {i : ℕ} {hi : i ≤ D.R.m}
    {K : ClsTied u i hi} (W : ValTied u eV i hi K)
    (hc : ∀ τ x, embT D τ (sigD D x) = starRingEnd ℂ (embT D τ x)) : ∃ o : Fr D i hi, o.IsON := by
  obtain ⟨C, hC, -, -⟩ := W.de
  exact exists_isON_of_gram (sigD D : D.host.E →+* D.host.E) (embT D) hc _ C hC
end ValTied
end Formalism.L2.Forms
