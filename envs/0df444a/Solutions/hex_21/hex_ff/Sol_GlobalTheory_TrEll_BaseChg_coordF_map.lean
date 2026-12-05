-- Prove2me | solution 1 for GlobalTheory.TrEll.BaseChg.coordF_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:52.255106+00:00
-- url     : https://prove2.me/submissions/55e2eb30-042b-4c00-a299-01a7303101c8

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_af.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianIsometryBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.BaseChg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
variable {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k'] (ψ : k →ₐ[F] k')
theorem solution (y : k ⊗[F] Fld P) : coordF P k' (mapL P ψ y) = fun i => mapE ψ (coordF P k y i) := by
  have portHelper (k : Type) [CommRing k] [Algebra F k] (a : k) (l : Fld P) (i : Fin (dimL P)) :
      coordF P k (a ⊗ₜ l) i = a ⊗ₜ (Module.finBasis E (Fld P)).repr l i := by
    simp [coordF]
  induction y using TensorProduct.induction_on with
  | zero => funext i; simp
  | add y y' hy hy' => funext i; simp only [map_add, hy, hy', Pi.add_apply]
  | tmul a l => funext i; simp [portHelper]
