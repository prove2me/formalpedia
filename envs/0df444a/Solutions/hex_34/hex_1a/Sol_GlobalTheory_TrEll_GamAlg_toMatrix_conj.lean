-- Prove2me | solution 1 for GlobalTheory.TrEll.GamAlg.toMatrix_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:08:12.502592+00:00
-- url     : https://prove2.me/submissions/71302dd1-4751-4980-93bb-16ceff377b90

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_32.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizer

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
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.GamAlg
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} (P : PPol σ r)
  (k : Type) [CommRing k] [Algebra F k]
variable {k} {n : ℕ}
theorem solution (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (f : k ⊗[F] Fld P →ₗ[k ⊗[F] E] k ⊗[F] Fld P) :
    LinearMap.toMatrix ((Pi.basisFun (k ⊗[F] E) (Fin n)).map φ.symm) ((Pi.basisFun (k ⊗[F] E) (Fin n)).map φ.symm) f =
      LinearMap.toMatrix' (φ.conj f) := by
  ext i j
  simp [LinearMap.toMatrix_apply, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
