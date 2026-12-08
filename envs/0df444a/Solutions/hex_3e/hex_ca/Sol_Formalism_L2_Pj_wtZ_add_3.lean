-- Prove2me | solution 3 for Formalism.L2.Pj.wtZ_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:11:02.583749+00:00
-- url     : https://prove2.me/submissions/6c57ab07-14a3-4156-9e0f-62c6c53f9862

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_d0.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem solution {E : Type} [Field E] (a a' : (E →+* ℂ) × ℕ → ℕ) (n n' : ℕ) :
    wtZ (a + a') (n + n') = wtZ a n + wtZ a' n' := by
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
  | (try unfold wtZ; first | rfl | omega | ring | norm_num | simp_all | grind)
