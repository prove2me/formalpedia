-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_padM_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:16:48.214652+00:00
-- url     : https://prove2.me/submissions/d110f2e6-1129-4c30-a4a4-bf72669ea9e7

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Theorems.hex_87.hex_ea.Thm_Formalism_L2_Col_til_tmv_cT_padM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {R : Type} [CommRing R] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (σ : R →+* R) {y : GL (Fin n) R} (hy : y ∈ UJ σ (1 : Matrix (Fin n) (Fin n) R)) :
    Units.map (padM R n) y ∈ UJ σ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  have h : cT σ (y : Matrix (Fin n) (Fin n) R) * 1 * (y : Matrix (Fin n) (Fin n) R) = 1 := hy
  show cT σ ((Units.map (padM R n) y : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * 1 *
      ((Units.map (padM R n) y : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1
  rw [Matrix.mul_one] at h
  rw [Units.coe_map, Matrix.mul_one, til_tmv_cT_padM, ← map_mul, h, map_one]
end Formalism.L2.Col
