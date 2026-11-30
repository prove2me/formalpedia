-- Prove2me | solution 1 for GlobalTheory.RealWeil.blk_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:15:30.459132+00:00
-- url     : https://prove2.me/submissions/a283baf4-deca-4c7d-8afd-0b441f0cda41

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFourierGau
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Theorems.hex_69.hex_c2.Thm_GlobalTheory_RealWeil_blockDiagonal_mulVec
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
open GlobalTheory GlobalTheory.RealWeil
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
namespace GlobalTheory.RealWeil
theorem _root_.solution {b : O → Matrix (Fin m) (Fin m) ℂ} {a : O → Matrix (Fin n) (Fin n) ℂ} (hb : ∀ τ, (b τ).PosDef)
    (ha : ∀ τ, (a τ).PosDef) : (blk b a).PosDef := by
  have hk : ∀ τ, (b τ ⊗ₖ (a τ)ᵀ).PosDef := fun τ => (hb τ).kronecker (ha τ).transpose
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold IsHermitian blk
    rw [blockDiagonal_conjTranspose]
    congr 1
    funext τ
    exact (hk τ).1
  · have e : star x ⬝ᵥ blk b a *ᵥ x = ∑ τ, star (fun j => x (j, τ)) ⬝ᵥ (b τ ⊗ₖ (a τ)ᵀ) *ᵥ fun j => x (j, τ) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => ?_
      rw [blk, blockDiagonal_mulVec]
      rfl
    rw [e]
    obtain ⟨⟨i, τ⟩, h⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun τ _ => (hk τ).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨τ, Finset.mem_univ _, (hk τ).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, h⟩)⟩
end GlobalTheory.RealWeil
