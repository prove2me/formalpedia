-- Prove2me | solution 1 for Formalism.L2.G.Model.map_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:12.139288+00:00
-- url     : https://prove2.me/submissions/5c0678a7-1fcd-42ba-b204-10d363acd924

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_55.hex_06.Thm_Formalism_L2_G_Model_mem_Pol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.L2.G.Model
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {k : ℕ} {d : S → ℕ}
    (P : MvPolynomial (S × Fin k) R) (hP : P ∈ Pol R k d) : map f P ∈ Pol R' k d := by
  rw [mem_Pol] at hP ⊢
  intro μ hμ
  exact hP μ (MvPolynomial.support_map_subset f P hμ)
end Formalism.L2.G.Model
