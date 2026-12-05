-- Prove2me | solution 1 for P2M_GlobalTheory_TrEll_BaseChg_mapH_diagH__9122a1f04be4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:55:27.0843+00:00
-- url     : https://prove2.me/submissions/5027cd53-b1f2-4e9f-9187-90e303c4d46f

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
variable {F : Type} [Field F] {k k' : Type} [CommRing k] [Algebra F k] [CommRing k'] [Algebra F k']
  (ψ : k →ₐ[F] k')
theorem solution {A : Type} [Field A] [Algebra F A] (τ : A →ₐ[F] A) {m : ℕ} (G : Matrix (Fin m) (Fin m) A)
    (g : Formalism.UG.UJ (τ : A →+* A) G) : mapH τ G ψ (diagH τ G k g) = diagH τ G k' g := by
  apply Subtype.ext; apply Units.ext; ext i j
  show Algebra.TensorProduct.map ψ (AlgHom.id F A) (inclR k _) = inclR k' _
  simp [inclR]
