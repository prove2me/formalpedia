-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.mna_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:43.09558+00:00
-- url     : https://prove2.me/submissions/cf9e059f-d137-45ce-9200-fca32b4c1e9b

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_be.hex_72.Thm_Formalism_MainNotions_G_LatticeSystems_fn_torsion
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) [Module.Finite G.O G.Mna] : Module.Free G.O G.Mna := by
  have : Module.IsTorsionFree G.O ↥G.Mna := ⟨fun c hc x y hxy => by
    have h0 : c • (x - y) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.2 hxy
    have h1 : x - y = 0 := Subtype.ext (fn_torsion G v c hc.ne_zero (x - y).1 (congrArg Subtype.val h0))
    exact sub_eq_zero.1 h1⟩
  exact Module.free_of_finite_type_torsion_free'
end Formalism.MainNotions.G.LatticeSystems
