-- Prove2me | solution 3 for Formalism.MainNotions.G.GramWindowAlt.zsmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:33:50.208047+00:00
-- url     : https://prove2.me/submissions/d5802b8b-9a13-4ff3-9a4a-efa4f7964ff2

import Definitions.hex_38.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2
import Definitions.hex_f5.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2Proved
import Theorems.hex_45.hex_ff.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_zsmul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type}
theorem solution (c : ℤ_[p]) (x : MvPolynomial σ ℚ_[p]) : c • x = (c : ℚ_[p]) • x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
