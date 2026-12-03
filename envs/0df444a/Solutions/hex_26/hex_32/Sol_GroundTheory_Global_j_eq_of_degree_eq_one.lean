-- Prove2me | solution 1 for GroundTheory.Global.j_eq_of_degree_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:42:16.793088+00:00
-- url     : https://prove2.me/submissions/def4309b-b52f-4837-85d0-98aa4d8e8b20

import Mathlib
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_7a.hex_1c.Def_GroundTheory_GlobalFields_ComplexMultiplication_IsogenyDegreeOne
import Theorems.hex_87.hex_0a.Thm_GroundTheory_Global_exists_variableChange_of_degree_eq_one_of_isAlgClosed
import Theorems.hex_d7.hex_3d.Thm_GroundTheory_Global_j_eq_of_variableChange_eq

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
theorem _root_.solution {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (ψ : Isogeny A B) (h : ψ.degree = 1) : B.j = A.j := by
  classical
  have hd : (isogBaseChange (F' := AlgebraicClosure F) ψ).degree = 1 := by
    rw [degree_isogBaseChange, h]
  obtain ⟨C, hC⟩ := exists_variableChange_of_degree_eq_one_of_isAlgClosed _ hd
  have hj : (A.baseChange (AlgebraicClosure F)).j = (B.baseChange (AlgebraicClosure F)).j :=
    j_eq_of_variableChange_eq C hC
  have eA : (A.baseChange (AlgebraicClosure F)).j = algebraMap F (AlgebraicClosure F) A.j :=
    map_j _ _
  have eB : (B.baseChange (AlgebraicClosure F)).j = algebraMap F (AlgebraicClosure F) B.j :=
    map_j _ _
  rw [eA, eB] at hj
  exact ((algebraMap F (AlgebraicClosure F)).injective hj).symm
end GroundTheory.Global
