-- Prove2me | solution 1 for GlobalTheory.T.exists_normClass_of_rationalIsometry_traceForm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:34.456661+00:00
-- url     : https://prove2.me/submissions/cd0cc131-6b28-4600-a16e-b4838e3e382f

import Mathlib
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormClassOfRationalIsometryTraceForm
import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_d8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormClassOfRationalIsometryTraceFormStatement
import Theorems.hex_2d.hex_19.Thm_GlobalTheory_RatCls_hasCls_of_ratIsom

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
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (P : PPol σ n) (J : Matrix (Fin n) (Fin n) E) (φ : Fld P ≃ₗ[E] (Fin n → E)) (x : Fld P), x ≠ 0 → star' P x = x → (∀ y y', Formalism.UG.hform (σ : E →+* E) J (φ y') (φ y) = Algebra.trace E (Fld P) (x * y * star' P y')) → ∀ γ : GRat σ J, (∀ y, γ.1.1 *ᵥ φ y = φ (alpha P * y)) → ∃ q, HasCls P F J (diagH σ J F γ) q := by
  first | exact @GlobalTheory.RatCls.hasCls_of_ratIsom | exact GlobalTheory.RatCls.hasCls_of_ratIsom | (intros; apply GlobalTheory.RatCls.hasCls_of_ratIsom <;> assumption)
