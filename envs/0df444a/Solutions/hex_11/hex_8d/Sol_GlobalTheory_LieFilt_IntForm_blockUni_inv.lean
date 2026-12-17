-- Prove2me | solution 1 for GlobalTheory.LieFilt.IntForm.blockUni_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:38:23.060149+00:00
-- url     : https://prove2.me/submissions/a72da3c3-b255-4c30-8ded-e9570c886bda

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_e6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocal
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
open GlobalTheory GlobalTheory.LieFilt GlobalTheory.LieFilt.IntForm
variable {κ : Type} [Fintype κ] (bl : κ → ℕ)
namespace GlobalTheory.LieFilt.IntForm
theorem _root_.solution {R : Type} [CommRing R] {M N : Matrix κ κ R} (hN : BlockUni bl N) (h : M * N = 1) :
    BlockUni bl M := by
  have ht : N.BlockTriangular bl := by
    intro i j hij
    rw [hN i j (by omega), Matrix.one_apply_ne]
    rintro rfl
    exact lt_irrefl _ hij
  letI := invertibleOfLeftInverse N M h
  have hM : M.BlockTriangular bl := by
    rw [← Matrix.inv_eq_left_inv h]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  intro z z' hz
  have : ∀ y, M z y * N y z' = M z y * (1 : Matrix κ κ R) y z' := by
    intro y
    by_cases h1 : bl y < bl z'
    · rw [hM (show bl y < bl z by omega), zero_mul, zero_mul]
    · rw [hN y z' h1]
  rw [← h, Matrix.mul_apply, Finset.sum_congr rfl fun y _ => this y, ← Matrix.mul_apply, Matrix.mul_one]
end GlobalTheory.LieFilt.IntForm
