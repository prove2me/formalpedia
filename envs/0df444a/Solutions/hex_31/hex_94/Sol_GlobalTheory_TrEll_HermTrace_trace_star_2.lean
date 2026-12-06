-- Prove2me | solution 2 for GlobalTheory.TrEll.HermTrace.trace_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:24:47.943617+00:00
-- url     : https://prove2.me/submissions/e93f79c5-960b-4688-8989-10199db480d1

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryTorusTraceFormOfHermitian
import Theorems.hex_d7.hex_23.Thm_GlobalTheory_TrEll_HermTrace_star_star
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45
import Theorems.hex_2c.hex_a2.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_star__algebraMap_672790dfa340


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
open GlobalTheory GlobalTheory.TrEll GlobalTheory.TrEll.HermTrace
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
namespace GlobalTheory.TrEll.HermTrace
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (P : PPol σ n) (l : Fld P) :
    Algebra.trace E (Fld P) (star' P l) = σ (Algebra.trace E (Fld P) l) := by
  let e₁ : E ≃+* E := RingEquiv.ofRingHom (σ : E →+* E) (σ : E →+* E) (RingHom.ext hσ) (RingHom.ext hσ)
  let e₂ : Fld P ≃+* Fld P := RingEquiv.ofRingHom (star' P : Fld P →+* Fld P) (star' P : Fld P →+* Fld P)
    (RingHom.ext (star_star hσ P)) (RingHom.ext (star_star hσ P))
  have h := Algebra.trace_eq_of_equiv_equiv e₁ e₂ (RingHom.ext fun e => (star'_algebraMap P e).symm) l
  have h' : Algebra.trace E (Fld P) l = σ (Algebra.trace E (Fld P) (star' P l)) := h
  rw [h', hσ]
end GlobalTheory.TrEll.HermTrace
