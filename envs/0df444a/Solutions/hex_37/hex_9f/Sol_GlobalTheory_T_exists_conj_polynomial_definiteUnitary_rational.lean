-- Prove2me | solution 1 for GlobalTheory.T.exists_conj_polynomial_definiteUnitary_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:21:19.59663+00:00
-- url     : https://prove2.me/submissions/fe237e86-e8f4-4263-9228-cbd64cd5e9cd

import Mathlib
import Definitions.hex_59.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjPolynomialDefiniteUnitaryRational
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_1b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjPolynomialDefiniteUnitaryRationalStatement
import Theorems.hex_39.hex_8c.Thm_P2M_RH_GlobalTheory_UnitaryBC_exists_conj_polyFun_3cae034050da4432


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (σ : ℂ ≃+* ℂ), ∀ p ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, ∃ p' ∈ Algebra.adjoin ℂ {f : infU E n → ℂ | ∃ (τ : E →+* ℂ) (i j : Fin n), f = fun x => (cEmb τ x.1).val i j}, ∀ γ ∈ ratU E n, ∀ k : infU E n, cInf k.1 = cInf γ → p' k = σ (p k) := by
  first | exact @GlobalTheory.UnitaryBC.exists_conj_polyFun | exact GlobalTheory.UnitaryBC.exists_conj_polyFun | (intros; apply GlobalTheory.UnitaryBC.exists_conj_polyFun <;> assumption)
end _root_.GlobalTheory.T
