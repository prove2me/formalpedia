-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.det_mul_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:09:29.932772+00:00
-- url     : https://prove2.me/submissions/ef424168-235b-4d90-8c24-67f896bd6e59

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam.Pad
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {K : Matrix (m ⊕ n) m ℂ} {C : Matrix n (m ⊕ n) ℂ} {R : Matrix m (m ⊕ n) ℂ} {S : Matrix (m ⊕ n) n ℂ}
namespace GlobalTheory.ShFam.Hor
theorem _root_.solution (h : C * K = 0) (hR : R * K = 1) (hS : C * S = 1) :
    (Matrix.fromRows R C).det * (Matrix.fromCols K S).det = 1 := by
  rw [← Matrix.det_mul, Matrix.fromRows_mul_fromCols, hR, hS, h, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_one, _root_.one_mul]
end GlobalTheory.ShFam.Hor
