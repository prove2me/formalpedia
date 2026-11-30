-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.brRen_ddiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:31:45.293224+00:00
-- url     : https://prove2.me/submissions/e77ba758-b251-4f46-9a38-076a52ff24b4

import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial
import Theorems.hex_e3.hex_4d.Thm_Formalism_MainNotions_PlaneGram_brRen_monomial
import Theorems.hex_91.hex_a0.Thm_Formalism_MainNotions_PlaneGram_br_ddiv_monomial
import Theorems.hex_22.hex_db.Thm_Formalism_MainNotions_G_Joints_divDer_monoL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {K : Type} [Field K] {r : ℕ}
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution (M α : Fin r →₀ ℕ) :
    brRen K r (ddiv M (monomial α (1 : K))) =
      divDer (atLetter () (fun a => M a)) (monoL (K := K) (fun a => α a)) := by
  rw [br_ddiv_monomial, brRen_monomial, Formalism.MainNotions.G.Joints.divDer_monoL]
  congr 2
end Formalism.MainNotions.PlaneGram
