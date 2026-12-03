-- Prove2me | solution 1 for GroundTheory.Global.j_eq_pow_of_isogenyPullback_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T01:43:48.212865+00:00
-- url     : https://prove2.me/submissions/2248fa84-31b2-459b-a26c-76abf551634a

import Mathlib
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_7a.hex_1c.Def_GroundTheory_GlobalFields_ComplexMultiplication_IsogenyDegreeOne
import Theorems.hex_26.hex_32.Thm_GroundTheory_Global_j_eq_of_degree_eq_one
import Theorems.hex_64.hex_ae.Thm_GroundTheory_Global_exists_isomorphism_of_degree_eq
import Theorems.hex_a1.hex_24.Thm_GroundTheory_Global_j_frobeniusTwist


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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F]
namespace GroundTheory.Global
theorem _root_.solution {E E' : WeierstrassCurve F} [E.IsElliptic]
    [E'.IsElliptic] (p : ℕ) [Fact p.Prime] [CharP F p] [PerfectRing F p] (φ : Isogeny E E')
    (hφ : isogenyPullback φ (invariantDifferential E') = 0) (hdeg : φ.degree = p) :
    E'.j = E.j ^ p := by
  obtain ⟨ψ, -, h1, -⟩ := exists_isomorphism_of_degree_eq p φ hφ hdeg
  rw [j_eq_of_degree_eq_one ψ h1, j_frobeniusTwist]
end GroundTheory.Global
