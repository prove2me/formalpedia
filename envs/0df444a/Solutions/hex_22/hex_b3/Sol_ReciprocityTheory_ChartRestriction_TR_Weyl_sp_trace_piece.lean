-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_trace_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:36.045771+00:00
-- url     : https://prove2.me/submissions/2e847df5-95fc-4481-91aa-0167ed9075e1

import Definitions.hex_60.hex_9d.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitB
import Definitions.hex_de.hex_39.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitC
import Definitions.hex_2f.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepCompRed
import Definitions.hex_b0.hex_7e.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitD
import Theorems.hex_ac.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {Λ' μ : Fin n → ℝ} (T : KType ε Λ') (T' : KType ε μ) (hμ : μ = Λ') (R : KRep ε)
    (S : Submodule ℂ R.V) (hS : S = ⊤) (φ : T'.V ≃ₗᵢ[ℂ] S)
    (hφ : ∀ (k : KG ε) (v : T'.V), (φ (T'.op k v) : R.V) = R.op k (φ v)) (k : KG ε) :
    LinearMap.trace ℂ T.V (T.op k : T.V →ₗ[ℂ] T.V) = LinearMap.trace ℂ R.V (R.op k : R.V →ₗ[ℂ] R.V) := by
  subst hμ hS
  obtain ⟨ψ, hψ, -, -⟩ := kType_unique T T'
  let Θ : T.V ≃ₗ[ℂ] R.V := ψ.toLinearEquiv ≪≫ₗ φ.toLinearEquiv ≪≫ₗ LinearEquiv.ofTop ⊤ rfl
  have hΘ : ∀ v, Θ (T.op k v) = R.op k (Θ v) := by
    intro v
    show ((φ (ψ (T.op k v)) : R.V)) = R.op k (φ (ψ v))
    rw [hψ, hφ]
  have e : (R.op k : R.V →ₗ[ℂ] R.V) = Θ.conj (T.op k : T.V →ₗ[ℂ] T.V) := by
    ext v
    rw [LinearEquiv.conj_apply_apply]
    show R.op k v = Θ (T.op k (Θ.symm v))
    rw [hΘ, LinearEquiv.apply_symm_apply]
  rw [e, LinearMap.trace_conj']
end ReciprocityTheory.ChartRestriction.TR.Weyl
