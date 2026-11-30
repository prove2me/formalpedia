-- Prove2me | solution 1 for GlobalTheory.Published.dsExists_of_discreteSeriesExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:20:14.919236+00:00
-- url     : https://prove2.me/submissions/adf6e214-a306-4b4e-b783-598414564c60

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Theorems.hex_0f.hex_53.Thm_GlobalTheory_Published_discreteSeriesExists_iff
import Theorems.hex_30.hex_64.Thm_GlobalTheory_Published_exists_frame_of_hasSignature

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta
noncomputable section
open GlobalTheory GlobalTheory.Published
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published
theorem _root_.solution (h : DiscreteSeriesExists) :
    ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar), Formalism.IndefR.Mult.DSExists V S := by
  intro D V S hV hS
  choose lam ε hE hP hp hq using hS
  choose H i1 i2 σ hσ using fun τ => discreteSeriesExists_iff.1 h V.rank (ε τ) (lam τ) (hP τ)
  choose A hA hG using fun τ => exists_frame_of_hasSignature (hV (tauE D τ)) (ε τ) (hp τ) (hq τ)
  exact ⟨@Formalism.IndefR.Mult.DSModel.mk D V S H i1 i2 σ lam ε A hE hσ hA hG⟩
end GlobalTheory.Published
