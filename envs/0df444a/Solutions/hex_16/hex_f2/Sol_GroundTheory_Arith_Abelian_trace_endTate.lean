-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.trace_endTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:34.917734+00:00
-- url     : https://prove2.me/submissions/15e05041-5c29-4a4e-ac83-80ed865c9157

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Theorems.hex_85.hex_d1.Thm_GroundTheory_Arith_Abelian_det_endTate
import Theorems.hex_af.hex_61.Thm_GroundTheory_Arith_Abelian_TateCharpoly_det_one_sub_fin_two
import Theorems.hex_23.hex_52.Thm_GroundTheory_Arith_Abelian_tateModule_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable {ℓ}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (hℓF : (ℓ : F) ≠ 0) (a : isogEnd E) :
    LinearMap.trace ℤ_[ℓ] _ (endTate ℓ a) = ((1 + homDeg a - homDeg (1 - a) : ℤ) : ℤ_[ℓ]) := by
  classical
  obtain ⟨b⟩ := tateModule_basis E ℓ hℓF
  have h1 := det_endTate hℓF a
  have h2 := det_endTate hℓF (1 - a)
  rw [← LinearMap.det_toMatrix b] at h1 h2
  rw [map_sub, map_one, map_sub, LinearMap.toMatrix_one, det_one_sub_fin_two, h1] at h2
  rw [LinearMap.trace_eq_matrix_trace ℤ_[ℓ] b]
  push_cast
  linear_combination -h2
end GroundTheory.Arith.Abelian
