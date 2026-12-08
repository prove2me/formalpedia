-- Prove2me | solution 3 for UpperTheory.P2.map_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:26.917793+00:00
-- url     : https://prove2.me/submissions/d3307f97-6fd8-48d2-9b6c-c66d14efd71f

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E E' : Spc} {p r : ℕ} {T V : Scheme.{0}}
theorem solution {E'' : Spc} (f : E ⟶ E') (f' : E' ⟶ E'') (x : Sx E p T) : x.map (f ≫ f') = (x.map f).map f' := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold x.map; try unfold map; first | rfl | ring | abel | norm_num | simp_all | grind)
