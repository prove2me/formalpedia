-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.map_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:34:05.346133+00:00
-- url     : https://prove2.me/submissions/782a234d-b937-46ae-9f06-b721a60bd5bc

import Mathlib
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Theorems.hex_19.hex_e6.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_map
import Theorems.hex_b6.hex_64.Thm_GroundTheory_Arith_Abelian_Isogeny_dual_comp
import Theorems.hex_af.hex_50.Thm_GroundTheory_Arith_Abelian_Isogeny_eq_dual_of_comp
import Theorems.hex_91.hex_b3.Thm_GroundTheory_Arith_Abelian_Isogeny_map_comp
import Theorems.hex_25.hex_b8.Thm_GroundTheory_Arith_Abelian_Isogeny_map_mulIsogeny


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
open scoped Polynomial.Bivariate
universe u
variable {F F' : Type u} [Field F] [Field F'] (σ : F →+* F')
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
namespace GroundTheory.Global
namespace _root_.GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution [IsAlgClosed F] [DecidableEq F]
    [IsAlgClosed F'] [DecidableEq F'] (φ : Isogeny E E') : (φ.map σ).dual = φ.dual.map σ := by
  symm
  apply (φ.map σ).eq_dual_of_comp
  rw [← Isogeny.map_comp, Isogeny.dual_comp, Isogeny.map_mulIsogeny]
  exact mulIsogeny_congr (by rw [Isogeny.degree_map]) _ _
end _root_.GroundTheory.Arith.Abelian.Isogeny
end GroundTheory.Global
