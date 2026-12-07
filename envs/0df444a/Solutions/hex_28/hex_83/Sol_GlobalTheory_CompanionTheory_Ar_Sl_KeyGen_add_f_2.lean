-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Sl.KeyGen.add_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:33.259786+00:00
-- url     : https://prove2.me/submissions/6b470f5f-5268-4da2-b59c-4a5cf022b5f2

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
variable {R : Type} [CommRing R] {Y : Scheme.{0}}
variable {p : Y ⟶ Sp R} {M : LB Y}
theorem solution (s t : SecMod p M) (i : M.ι) : LB.Sec.f (s + t : SecMod p M) i = LB.Sec.f s i + LB.Sec.f t i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
