-- Prove2me | solution 1 for Gleason.ProjectionPackage.isFrameFunction_realRestrict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:10:26.770233+00:00
-- url     : https://prove2.me/submissions/bc963fab-449a-4c80-8ce5-25f3166df13d

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_df.hex_27.Thm_Gleason_ProjectionPackage_p_sum_rankOne
public import Theorems.hex_c5.hex_69.Thm_Gleason_ProjectionPackage_orthonormal_realCombination
public import Theorems.hex_af.hex_2f.Thm_Gleason_ProjectionPackage_sum_rankOne_realCombination

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) :
    IsFrameFunction ℝ (OP.realRestrict e) (OP.p (∑ i, rankOne (e i))) := by
  intro b
  rw [← sum_rankOne_realCombination e b, OP.p_sum_rankOne (orthonormal_realCombination he
    b.orthonormal)]
  rfl
end Gleason.ProjectionPackage
