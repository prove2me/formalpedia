-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.frame_gram
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:26.638476+00:00
-- url     : https://prove2.me/submissions/5f8acbaa-5776-4f8f-8e25-ab9c29e60efd

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddCharHalfTraceTensorLatticeHeisenbergCocycle
import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Theorems.hex_f6.hex_b9.Thm_PositivityTheory_Mix_Adapt_conj_conj
import Theorems.hex_fb.hex_60.Thm_PositivityTheory_Mix_Adapt_conj_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {κ₀ : Type} [Fintype κ₀]
  (ε : Fin n × Fin d ≃ κ₀ ⊕ Fin n₁ × Fin d₁)
variable {m m₁ i₀ i₁ : ℕ} {Y : Spc F E m} {Y₁ : Spc F E m₁} {B : Base F E} {H : Plane E m m₁}
theorem solution (hB : B.IsGood σ) (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) {η : E} (hη : η * η = 1)
    (hJ : ∀ i j, σ (Y.J j i) = η * Y.J i j) :
    (frame H)ᵀ * Y.J * (frame H).map σ = Matrix.fromBlocks Y₁.J 0 0 !![0, 1; η, 0] := by
  have hf : ∀ u w, form σ Y.J u w = ∑ i, ∑ k, u i * Y.J i k * σ (w k) := fun u w => by
    simp [form, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hs : ∀ u w, form σ Y.J w u = η * σ (form σ Y.J u w) := fun u w => by
    rw [hf u w, conj_pair σ (conj_conj hB) hJ, ← mul_assoc, hη, one_mul, hf]
  have he : ∀ a b, ((frame H)ᵀ * Y.J * (frame H).map σ) a b = form σ Y.J (fun i => frame H i a) fun i => frame H i b :=
    fun a b => by
      simp only [hf, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
      exact Finset.sum_comm
  have hi : ∀ j, (fun i => frame H i (.inl j)) = H.ι *ᵥ Pi.single j 1 := fun j => by
    funext i; simp [frame]
  have hx : (fun i => frame H i (.inr 0)) = H.x := rfl
  have hy : (fun i => frame H i (.inr 1)) = H.y := rfl
  ext (a | a) (b | b)
  · rw [Matrix.fromBlocks_apply₁₁, ← hH.gram]; rfl
  · rw [he, hi]
    fin_cases b
    · exact (hH.orth _).1
    · exact (hH.orth _).2
  · rw [he, hi, hs]
    fin_cases a
    · exact (congrArg (fun t => η * σ t) (hH.orth _).1).trans (by simp)
    · exact (congrArg (fun t => η * σ t) (hH.orth _).2).trans (by simp)
  · rw [he]
    fin_cases a <;> fin_cases b
    · exact hH.xx
    · exact hH.xy
    · exact (hs H.x H.y).trans (by simp [hH.xy])
    · exact hH.yy
