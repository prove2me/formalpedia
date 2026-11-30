-- Prove2me | solution 1 for Formalism.L2.G.Model.sw_applyWord_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:21:37.182369+00:00
-- url     : https://prove2.me/submissions/6720d778-fde8-429c-9018-79aa7182f301

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Theorems.hex_ca.hex_92.Thm_Formalism_GradedWeylDivisibility_applyWord_cons
import Theorems.hex_67.hex_e4.Thm_Formalism_GradedWeylDivisibility_applyWord_nil
import Theorems.hex_48.hex_a4.Thm_Formalism_GradedWeylDivisibility_rowDivStable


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (k : ℕ) (ν : Fin k → ℕ)
namespace Formalism.L2.G.Model
theorem _root_.solution (R : Type) [CommRing R] {r n : ℕ} (ν : Fin n → ℕ) (w : List (Fin r × Fin r × ℕ))
    (f : MvPolynomial (Fin r × Fin n) R) (hf : f ∈ dualWeyl R r n ν) : applyWord R w f ∈ dualWeyl R r n ν := by
  induction w with
  | nil => rwa [applyWord_nil]
  | cons x w ih =>
    rw [applyWord_cons]
    exact rowDivStable R r n ν x.1 x.2.1 x.2.2 _ ih
end Formalism.L2.G.Model
