-- Prove2me | solution 1 for GlobalTheory.T.lie_basis_card_eq_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:45:46.275859+00:00
-- url     : https://prove2.me/submissions/39a06551-c271-4c75-b245-6ee0aec3d682

import Mathlib
import Definitions.hex_21.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisCardEqDim
import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_30.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisCardEqDimStatement
import Theorems.hex_e9.hex_83.Thm_GlobalTheory_LieDim_dim_eq_length


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (P : ReciprocityTheory.ChartRestriction.G.Out.PolAV (ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp K)) (n : ℕ) (v : Fin n → (ReciprocityTheory.ChartRestriction.G.Geo.Tor.epsR K ⟶ P.A)), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsLieBasis v → P.g = n := by
  first | exact @GlobalTheory.LieDim.dim_eq_length | exact GlobalTheory.LieDim.dim_eq_length | (intros; apply GlobalTheory.LieDim.dim_eq_length <;> assumption)
end _root_.GlobalTheory.T
