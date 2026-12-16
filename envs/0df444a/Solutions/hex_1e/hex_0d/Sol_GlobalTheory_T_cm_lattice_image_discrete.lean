-- Prove2me | solution 1 for GlobalTheory.T.cm_lattice_image_discrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:10:34.923473+00:00
-- url     : https://prove2.me/submissions/b2585d6e-8f2c-4734-9813-dc35df6b1adc

import Mathlib
import Definitions.hex_c8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageDiscrete
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_09.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageDiscreteStatement
import Theorems.hex_31.hex_c0.Thm_GlobalTheory_CMLatticeDiscrete_cmLattice_discrete
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ →
    ∀ (n : ℕ) (e : Fin n ≃ I) (L : Submodule (OF E) E), (∃ N : ℕ, 0 < N ∧ ∀ x ∈ L, IsIntegral ℤ ((N : E) * x)) →
    ∀ (Λ : Submodule ℤ (Fin n → ℂ)), (∀ w, w ∈ Λ ↔ ∃ x ∈ L, w = fun j ↦ φ (e j) x) → DiscreteTopology Λ := by
  first | exact @GlobalTheory.CMLatticeDiscrete.cmLattice_discrete | exact GlobalTheory.CMLatticeDiscrete.cmLattice_discrete | (intros; apply GlobalTheory.CMLatticeDiscrete.cmLattice_discrete <;> assumption)
end _root_.GlobalTheory.T
