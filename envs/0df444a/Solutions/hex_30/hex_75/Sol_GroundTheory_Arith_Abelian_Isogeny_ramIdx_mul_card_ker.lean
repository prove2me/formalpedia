-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.ramIdx_mul_card_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:06:02.789977+00:00
-- url     : https://prove2.me/submissions/2c0c965d-dd33-4837-a730-d3ae473bb5f0

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_27.hex_7a.Thm_GroundTheory_Arith_Abelian_Isogeny_ramIdx_eq_insepDeg
import Theorems.hex_aa.hex_cc.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_eq_insepDeg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') : φ.ramIdx * Nat.card φ.pointHom.ker = φ.degree := by
  rw [ramIdx_eq_insepDeg, degree_eq_insepDeg_mul]
end GroundTheory.Arith.Abelian.Isogeny
