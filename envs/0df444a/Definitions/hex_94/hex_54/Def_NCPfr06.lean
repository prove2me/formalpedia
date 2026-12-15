-- Prove2me | Definitions.hex_94.hex_54.Def_NCPfr06
-- name    : NCPfr06
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:12:51.744405+00:00
-- url     : https://prove2.me/theorems/94543b5a-ebb8-5ed5-a1fd-fd39552dbc55
-- title:
--   Entropy under addition and subtraction
-- statement:
--   For group-valued variables the entropies of sums and differences control the distance between distributions. The kernel versions allow these comparisons after conditioning.
-- source:
--   Anderson, Bakšys, Bayer and collaborators, Polynomial Freiman–Ruzsa, https://github.com/teorth/pfr/tree/3c3c721ae15f22320769ddb146ac86992cd2d035 (Apache-2.0), adapted to Lean 4.33.1. PFR.ForMathlib.Entropy.Kernel.Group, PFR.ForMathlib.Entropy.Group, PFR.ForMathlib.Entropy.Kernel.RuzsaDist, PFR.ForMathlib.FiniteRange.IdentDistrib, PFR.Mathlib.MeasureTheory.Measure.ProbabilityMeasure.

import Definitions.hex_4a.hex_fe.Def_NCPfr05
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- PFR.ForMathlib.Entropy.Kernel.Group -/
section
/-!
# Kernel entropy and mutual information in a commutative group

## Main definitions

## Main results

-/

section

open MeasureTheory ProbabilityTheory

variable {Ω Ω' Ω'' Ω''' G T : Type*}
  [MeasurableSpace T]
  [MeasurableSpace G] [MeasurableSingletonClass G] [Group G] [Countable G]
  {κ : Kernel T G} {μ : Measure T}

@[to_additive (attr := simp)]
lemma measureEntropy_inv (μ : Measure G) : Hm[μ.map (·⁻¹)] = Hm[μ] :=
  measureEntropy_map_of_injective μ _ measurable_inv inv_injective

@[to_additive]
lemma measureEntropy_div_comm (μ : Measure (G × G)) :
    Hm[μ.map fun p ↦ p.1 / p.2] = Hm[μ.map fun p ↦ p.2 / p.1] := by
  rw [← measureEntropy_inv, Measure.map_map measurable_inv measurable_div]
  congr with x
  simp

namespace ProbabilityTheory.Kernel

@[to_additive]
lemma entropy_inv (κ : Kernel T G) (μ : Measure T) : Hk[map κ (·⁻¹), μ] = Hk[κ, μ] :=
  entropy_map_of_injective κ μ inv_injective measurable_inv

@[to_additive]
lemma entropy_div_comm (κ : Kernel T (G × G)) (μ : Measure T) :
    Hk[map κ (fun p ↦ p.1 / p.2), μ]
      = Hk[map κ (fun p ↦ p.2 / p.1), μ] := by
  rw [← entropy_inv, Kernel.map_map _ (by fun_prop) (by fun_prop)]
  congr with x
  simp

variable [Countable T] [MeasurableSingletonClass T]

@[to_additive]
lemma entropy_snd_sub_mutualInfo_le_entropy_map_mul
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    Hk[snd κ, μ] - Ik[κ, μ] ≤ Hk[map κ (fun p ↦ p.1 * p.2), μ] :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ mul_right_injective hκ

@[to_additive]
lemma entropy_snd_sub_mutualInfo_le_entropy_map_mul'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    Hk[snd κ, μ] - Ik[κ, μ] ≤ Hk[map κ (fun p ↦ p.2 * p.1), μ] :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ mul_left_injective hκ

@[to_additive]
lemma entropy_fst_sub_mutualInfo_le_entropy_map_mul
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    Hk[fst κ, μ] - Ik[κ, μ] ≤ Hk[map κ (fun p ↦ p.1 * p.2), μ] := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_mul' (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.2 * p.1) ∘ Prod.swap = (fun p ↦ p.1 * p.2) := rfl
    simp_rw [this]

@[to_additive]
lemma entropy_fst_sub_mutualInfo_le_entropy_map_mul'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    Hk[fst κ, μ] - Ik[κ, μ] ≤ Hk[map κ (fun p ↦ p.2 * p.1), μ] := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_mul (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.1 * p.2) ∘ Prod.swap = (fun p ↦ p.2 * p.1) := rfl
    simp_rw [this]

@[to_additive]
lemma entropy_snd_sub_mutualInfo_le_entropy_map_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    Hk[snd κ, μ] - Ik[κ, μ] ≤ Hk[map κ (fun p ↦ p.1 / p.2), μ] :=
  entropy_snd_sub_mutualInfo_le_entropy_map_of_injective κ μ _ (fun _ ↦ div_right_injective) hκ

@[to_additive]
lemma entropy_fst_sub_mutualInfo_le_entropy_map_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    Hk[fst κ, μ] - Ik[κ, μ] ≤ Hk[map κ (fun p ↦ p.1 / p.2), μ] := by
    have h := entropy_snd_sub_mutualInfo_le_entropy_map_div (swapRight κ) μ hκ.swapRight
    simp only [snd_swapRight, mutualInfo_swapRight, map_swapRight] at h
    refine h.trans_eq ?_
    have : (fun p : G × G ↦ p.1 / p.2) ∘ Prod.swap = (fun p ↦ p.2 / p.1) := rfl
    simp_rw [this]
    rw [← entropy_div_comm]

@[to_additive]
lemma max_entropy_sub_mutualInfo_le_entropy_mul
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max (Hk[fst κ, μ]) (Hk[snd κ, μ]) - Ik[κ, μ]
      ≤ Hk[map κ (fun p ↦ p.1 * p.2), μ] := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_mul _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_mul _ _ hκ⟩

@[to_additive]
lemma max_entropy_sub_mutualInfo_le_entropy_mul'
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max (Hk[fst κ, μ]) (Hk[snd κ, μ]) - Ik[κ, μ]
      ≤ Hk[map κ (fun p ↦ p.2 * p.1), μ] := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_mul' _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_mul' _ _ hκ⟩

@[to_additive]
lemma max_entropy_sub_mutualInfo_le_entropy_div
    (κ : Kernel T (G × G)) [IsZeroOrMarkovKernel κ] (μ : Measure T) [IsZeroOrProbabilityMeasure μ]
    [FiniteSupport μ] (hκ : AEFiniteKernelSupport κ μ) :
    max (Hk[fst κ, μ]) (Hk[snd κ, μ]) - Ik[κ, μ]
      ≤ Hk[map κ (fun p ↦ p.1 / p.2), μ] := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_fst_sub_mutualInfo_le_entropy_map_div _ _ hκ,
    entropy_snd_sub_mutualInfo_le_entropy_map_div _ _ hκ⟩

@[to_additive]
lemma max_entropy_le_entropy_mul_prod
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max (Hk[κ, μ]) (Hk[η, μ]) ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1 * p.2), μ] := by
  calc max (Hk[κ, μ]) (Hk[η, μ])
    = max (Hk[κ, μ]) (Hk[η, μ]) - Ik[κ ×ₖ η, μ] := by
        rw [mutualInfo_prod _ hκ hη, sub_zero]
  _ ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1 * p.2), μ] := by
        convert max_entropy_sub_mutualInfo_le_entropy_mul (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        · simp

@[to_additive max_entropy_le_entropy_sub_prod]
lemma max_entropy_le_entropy_div_prod
    (κ : Kernel T G) [IsMarkovKernel κ] (η : Kernel T G) [IsMarkovKernel η]
    (μ : Measure T) [IsZeroOrProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η μ) :
    max (Hk[κ, μ]) (Hk[η, μ]) ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1 / p.2), μ] := by
  calc max (Hk[κ, μ]) (Hk[η, μ])
    = max (Hk[κ, μ]) (Hk[η, μ]) - Ik[κ ×ₖ η, μ] := by
        rw [mutualInfo_prod _ hκ hη, sub_zero]
  _ ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1 / p.2), μ] := by
        convert max_entropy_sub_mutualInfo_le_entropy_div (κ ×ₖ η) μ (hκ.prod hη)
        · simp
        · simp

end ProbabilityTheory.Kernel
end
end

/- PFR.ForMathlib.Entropy.Group -/
section
section

open Function MeasureTheory Measure Real
open scoped ENNReal NNReal Topology ProbabilityTheory

universe uΩ uS uT uU
variable {Ω : Type uΩ} {G : Type uS} {T : Type uT} {U : Type uU} [mΩ : MeasurableSpace Ω]
  [Countable G] [Countable T] [Countable U]
  [hG : MeasurableSpace G] [MeasurableSpace T] [MeasurableSpace U]
  [MeasurableSingletonClass G] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
  [Group G] {X Y : Ω → G} {μ : Measure Ω}

namespace ProbabilityTheory
section entropy

@[to_additive (attr := simp)]
lemma entropy_mul_const (hX : Measurable X) (c : G) :
    H[X * fun _ ↦ c; μ] = H[X ; μ] := by
  apply entropy_comp_of_injective μ hX _ <| mul_left_injective c

/-- `H[X, X * Y] = H[X, Y]`. -/
@[to_additive /-- `H[X, X + Y] = H[X, Y]` -/]
lemma entropy_mul_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨X, X * Y⟩; μ] = H[⟨X, Y⟩ ; μ] := by
  change H[(Equiv.refl _).prodShear Equiv.mulLeft ∘ ⟨X, Y⟩ ; μ] = H[⟨X, Y⟩ ; μ]
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ <| Equiv.injective _

/-- `H[X, Y * X] = H[X, Y]` -/
@[to_additive /-- `H[X, Y + X] = H[X, Y]` -/]
lemma entropy_mul_right' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨X, Y * X⟩; μ] = H[⟨X, Y⟩ ; μ] := by
  change H[(Equiv.refl _).prodShear Equiv.mulRight ∘ ⟨X, Y⟩ ; μ] = H[⟨X, Y⟩ ; μ]
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ <| Equiv.injective _

/-- `H[Y * X, Y] = H[X, Y]` -/
@[to_additive /-- `H[Y + X, Y] = H[X, Y]` -/]
lemma entropy_mul_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨Y * X, Y⟩; μ] = H[⟨X, Y⟩ ; μ] :=
  (entropy_comm (hY.mul hX) hY _).trans <| (entropy_mul_right hY hX _).trans <| entropy_comm hY hX _

/-- `H[X * Y, Y] = H[X, Y]` -/
@[to_additive /-- `H[X + Y, Y] = H[X, Y]` -/]
lemma entropy_mul_left' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨X * Y, Y⟩; μ] = H[⟨X, Y⟩ ; μ] :=
  (entropy_comm (hX.mul hY) hY _).trans <| (entropy_mul_right' hY hX _).trans <|
    entropy_comm hY hX _

/-- `H[X, Y⁻¹] = H[X, Y]` -/
@[to_additive /-- `H[X, -Y] = H[X, Y]` -/]
lemma entropy_inv_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨X, Y⁻¹⟩; μ] = H[⟨X, Y⟩ ; μ] := by
  change H[(Equiv.refl _).prodCongr (Equiv.inv _) ∘ ⟨X, Y⟩ ; μ] = H[⟨X, Y⟩ ; μ]
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

/-- `H[X⁻¹, Y] = H[X, Y]` -/
@[to_additive /-- `H[-X, Y] = H[X, Y]` -/]
lemma entropy_inv_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨X⁻¹, Y⟩; μ] = H[⟨X, Y⟩ ; μ] := by
  change H[(Equiv.inv _).prodCongr (Equiv.refl _) ∘ ⟨X, Y⟩ ; μ] = H[⟨X, Y⟩ ; μ]
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

/-- `H[X, X / Y] = H[X, Y]` -/
@[to_additive /-- `H[X, X - Y] = H[X, Y]` -/]
lemma entropy_div_right (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨X, X / Y⟩; μ] = H[⟨X, Y⟩ ; μ] := by
  change H[(Equiv.refl _).prodShear Equiv.divLeft ∘ ⟨X, Y⟩ ; μ] = H[⟨X, Y⟩ ; μ]
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

/-- `H[X, Y / X] = H[X, Y]` -/
@[to_additive /-- `H[X, Y - X] = H[X, Y]` -/]
lemma entropy_div_right' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨X, Y / X⟩; μ] = H[⟨X, Y⟩ ; μ] := by
  change H[(Equiv.refl _).prodShear Equiv.divRight ∘ ⟨X, Y⟩ ; μ] = H[⟨X, Y⟩ ; μ]
  exact entropy_comp_of_injective μ (hX.prodMk hY) _ (Equiv.injective _)

/-- `H[Y / X, Y] = H[X, Y]` -/
@[to_additive /-- `H[Y - X, Y] = H[X, Y]` -/]
lemma entropy_div_left (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨Y / X, Y⟩; μ] = H[⟨X, Y⟩ ; μ] :=
  (entropy_comm (hY.div hX) hY _).trans <| (entropy_div_right hY hX _).trans <| entropy_comm hY hX _

/-- `H[X / Y, Y] = H[X, Y]` -/
@[to_additive /-- `H[X - Y, Y] = H[X, Y]` -/]
lemma entropy_div_left' (hX : Measurable X) (hY : Measurable Y) (μ : Measure Ω) :
    H[⟨X / Y, Y⟩; μ] = H[⟨X, Y⟩ ; μ] :=
  (entropy_comm (hX.div hY) hY _).trans <| (entropy_div_right' hY hX _).trans <|
    entropy_comm hY hX _

/-- If `X` is `G`-valued, then `H[X⁻¹]=H[X]`. -/
@[to_additive /-- If `X` is `G`-valued, then `H[-X]=H[X]`. -/]
lemma entropy_inv (hX : Measurable X) : H[X⁻¹ ; μ] = H[X ; μ] :=
  entropy_comp_of_injective μ hX (·⁻¹) inv_injective

/-- `H[X / Y] = H[Y / X]` -/
@[to_additive /-- `H[X - Y] = H[Y - X]` -/]
lemma entropy_div_comm {Y : Ω → G} (hX : Measurable X) (hY : Measurable Y) :
    H[X / Y ; μ] = H[Y / X ; μ] := by rw [← inv_div]; exact entropy_inv (hY.div hX)


/-- `max(H[X | Z], H[Y | Z]) - I[X : Y | Z] ≤ H[X / Y | Z]` -/
@[to_additive /-- `max(H[X | Z], H[Y | Z]) - I[X : Y | Z] ≤ H[X - Y | Z]` -/]
lemma max_condEntropy_sub_condMutualInfo_le_condEntropy_div [FiniteRange X] [FiniteRange Y]
    {Z : Ω → T} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    [IsProbabilityMeasure μ] [FiniteRange Z] :
    (max H[X | Z ; μ] H[Y | Z ; μ]) - I[X : Y | Z ; μ] ≤ H[X / Y | Z ; μ] := by
  rw [condMutualInfo_comm hX hY, condEntropy_eq_kernel_entropy hX hZ,
    condEntropy_eq_kernel_entropy hY hZ, condMutualInfo_eq_kernel_mutualInfo hY hX hZ,
    condEntropy_eq_kernel_entropy ?_ hZ]
  swap ; · exact hX.div hY
  rw [Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ μ).symm,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hY hX hZ μ).symm, max_comm]
  refine (Kernel.max_entropy_sub_mutualInfo_le_entropy_div _ _ ?_).trans_eq ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ (hY.prodMk hX) hZ
  rw [Kernel.entropy_div_comm]
  have h := condDistrib_comp Z (hY.prodMk hX).aemeasurable
    (f := fun x ↦ x.2 / x.1) (by fun_prop) (μ := μ) (mβ := inferInstance)
  rw [Kernel.entropy_congr h.symm]
  rfl

end entropy

section condEntropy
variable [IsFiniteMeasure μ] [FiniteRange Y]

/-- `H[Y * X | Y] = H[X | Y]` -/
@[to_additive /-- `H[Y + X | Y] = H[X | Y]` -/]
lemma condEntropy_mul_left (hX : Measurable X) (hY : Measurable Y) :
     H[Y * X | Y ; μ] = H[X | Y ; μ] :=
  condEntropy_of_injective μ hX hY (fun y x ↦ y * x) mul_right_injective

/-- `H[X * Y | Y] = H[X | Y]` -/
@[to_additive /-- `H[X + Y | Y] = H[X | Y]` -/]
lemma condEntropy_mul_right (hX : Measurable X) (hY : Measurable Y) :
    H[X * Y | Y ; μ] = H[X | Y ; μ] :=
  condEntropy_of_injective μ hX hY (fun y x ↦ x * y) mul_left_injective

/-- `H[Y / X | Y] = H[X | Y]` -/
@[to_additive /-- `H[Y - X | Y] = H[X | Y]` -/]
lemma condEntropy_div_left (hX : Measurable X) (hY : Measurable Y) :
    H[Y / X | Y ; μ] = H[X | Y ; μ] :=
  condEntropy_of_injective μ hX hY (fun y x ↦ y / x) fun _ ↦ div_right_injective

/-- `H[X / Y | Y] = H[X | Y]` -/
@[to_additive /-- `H[X - Y | Y] = H[X | Y]` -/]
lemma condEntropy_div_right (hX : Measurable X) (hY : Measurable Y) :
    H[X / Y | Y ; μ] = H[X | Y ; μ] :=
  condEntropy_of_injective μ hX hY (fun y x ↦ x / y) fun _ ↦ div_left_injective

end condEntropy

section mutualInfo

variable [FiniteRange X] [FiniteRange Y]

/-- `I[X : X * Y] = H[X * Y] - H[Y]` iff `X, Y` are independent. -/
@[to_additive /-- `I[X : X + Y] = H[X + Y] - H[Y]` iff `X, Y` are independent. -/]
lemma mutualInfo_mul_right (hX : Measurable X) (hY : Measurable Y) {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : IndepFun X Y μ) :
    I[X : X * Y ; μ] = H[X * Y ; μ] - H[Y ; μ] := by
  rw [mutualInfo_def, entropy_mul_right hX hY, h.entropy_pair_eq_add hX hY]
  abel

end mutualInfo

section IsProbabilityMeasure
variable [IsProbabilityMeasure μ] {Y : Ω → G} [FiniteRange X] [FiniteRange Y]

/-- `H[X] - I[X : Y] ≤ H[X * Y]` -/
@[to_additive /-- `H[X] - I[X : Y] ≤ H[X + Y]` -/]
lemma entropy_sub_mutualInfo_le_entropy_mul (hX : Measurable X) (hY : Measurable Y) :
    H[X ; μ] - I[X : Y ; μ] ≤ H[X * Y ; μ] := by
  rw [entropy_sub_mutualInfo_eq_condEntropy hX hY, ← condEntropy_mul_right hX hY]
  exact condEntropy_le_entropy _ (hX.mul hY) hY

/-- `H[Y] - I[X : Y] ≤ H[X * Y]` -/
@[to_additive /-- `H[Y] - I[X : Y] ≤ H[X + Y]` -/]
lemma entropy_sub_mutualInfo_le_entropy_mul' (hX : Measurable X) (hY : Measurable Y) :
    H[Y ; μ] - I[X : Y ; μ] ≤ H[X * Y ; μ] := by
  rw [entropy_sub_mutualInfo_eq_condEntropy' hX hY, ← condEntropy_mul_left hY hX]
  exact condEntropy_le_entropy _ (hX.mul hY) hX

/-- `H[X] - I[X : Y] ≤ H[X / Y]` -/
@[to_additive /-- `H[X] - I[X : Y] ≤ H[X - Y]` -/]
lemma entropy_sub_mutualInfo_le_entropy_div (hX : Measurable X) (hY : Measurable Y) :
    H[X ; μ] - I[X : Y ; μ] ≤ H[X / Y ; μ] := by
  rw [entropy_sub_mutualInfo_eq_condEntropy hX hY, ← condEntropy_div_right hX hY]
  exact condEntropy_le_entropy _ (hX.div hY) hY

/-- `H[Y] - I[X : Y] ≤ H[X / Y]` -/
@[to_additive /-- `H[Y] - I[X : Y] ≤ H[X - Y]` -/]
lemma entropy_sub_mutualInfo_le_entropy_div' (hX : Measurable X) (hY : Measurable Y) :
    H[Y ; μ] - I[X : Y ; μ] ≤ H[X / Y ; μ] := by
  rw [mutualInfo_comm hX hY, entropy_sub_mutualInfo_eq_condEntropy hY hX,
    ← condEntropy_div_left hY hX]
  exact condEntropy_le_entropy _ (hX.div hY) hX

/-- `max(H[X], H[Y]) - I[X : Y] ≤ H[X * Y]` -/
@[to_additive /-- `max(H[X], H[Y]) - I[X : Y] ≤ H[X + Y]` -/]
lemma max_entropy_sub_mutualInfo_le_entropy_mul (hX : Measurable X) (hY : Measurable Y) :
    max H[X ; μ] H[Y ; μ] - I[X : Y ; μ] ≤ H[X * Y ; μ] := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_sub_mutualInfo_le_entropy_mul hX hY, entropy_sub_mutualInfo_le_entropy_mul' hX hY⟩

/-- `max(H[X], H[Y]) - I[X : Y] ≤ H[X / Y]` -/
@[to_additive /-- `max(H[X], H[Y]) - I[X : Y] ≤ H[X - Y]` -/]
lemma max_entropy_sub_mutualInfo_le_entropy_div (hX : Measurable X) (hY : Measurable Y) :
    max H[X ; μ] H[Y ; μ] - I[X : Y ; μ] ≤ H[X / Y ; μ] := by
  rw [← max_sub_sub_right, max_le_iff]
  exact ⟨entropy_sub_mutualInfo_le_entropy_div hX hY, entropy_sub_mutualInfo_le_entropy_div' hX hY⟩

/-- `max(H[X | Z], H[Y | Z]) - I[X : Y | Z] ≤ H[X * Y | Z]` -/
@[to_additive /-- `max(H[X | Z], H[Y | Z]) - I[X : Y | Z] ≤ H[X + Y | Z]` -/]
lemma max_condEntropy_sub_condMutualInfo_le_condEntropy_mul {Z : Ω → T} [FiniteRange Z]
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    max H[X | Z ; μ] H[Y | Z ; μ] - I[X : Y | Z ; μ] ≤ H[X * Y | Z ; μ] := by
  rw [condMutualInfo_comm hX hY, condEntropy_eq_kernel_entropy hX hZ,
    condEntropy_eq_kernel_entropy hY hZ, condMutualInfo_eq_kernel_mutualInfo hY hX hZ,
    condEntropy_eq_kernel_entropy (show Measurable (X * Y) from hX.mul hY) hZ]
  rw [Kernel.entropy_congr (condDistrib_snd_ae_eq hY hX hZ μ).symm,
    Kernel.entropy_congr (condDistrib_fst_ae_eq hY hX hZ μ).symm,
    max_comm]
  refine (Kernel.max_entropy_sub_mutualInfo_le_entropy_mul' _ _ ?_).trans_eq ?_
  · exact Kernel.aefiniteKernelSupport_condDistrib _ _ _ (hY.prodMk hX) hZ
  have h := condDistrib_comp Z (hY.prodMk hX).aemeasurable
    (f := fun x ↦ x.2 * x.1) (by fun_prop) (μ := μ) (mβ := inferInstance)
  rw [Kernel.entropy_congr h.symm]
  rfl

/-- If `X, Y` are independent, then `max(H[X], H[Y]) ≤ H[X * Y]`. -/
@[to_additive /-- If `X, Y` are independent, then `max(H[X], H[Y]) ≤ H[X + Y]` -/]
lemma max_entropy_le_entropy_mul (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    max H[X ; μ] H[Y ; μ] ≤ H[X * Y ; μ] := by
  simpa [h.mutualInfo_eq_zero hX hY] using max_entropy_sub_mutualInfo_le_entropy_mul hX hY (μ := μ)

/-- If `X, Y` are independent, then `max(H[X], H[Y]) ≤ H[X / Y]`. -/
@[to_additive /-- If `X, Y` are independent, then `max(H[X], H[Y]) ≤ H[X - Y]`. -/]
lemma max_entropy_le_entropy_div (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    max H[X ; μ] H[Y ; μ] ≤ H[X / Y ; μ] := by
  simpa [h.mutualInfo_eq_zero hX hY] using max_entropy_sub_mutualInfo_le_entropy_div hX hY (μ := μ)

/-- If `X₁, ..., Xₙ` are independent and `s ⊆ {1, ..., n}`, then for all `i ∈ s`,
`H[Xᵢ] ≤ H[∏ j ∈ s, Xⱼ]`. -/
@[to_additive /-- If `X₁, ..., Xₙ` are independent and `s ⊆ {1, ..., n}`, then for all `i ∈ s`,
`H[Xᵢ] ≤ H[∑ j ∈ s, Xⱼ]`. -/]
lemma max_entropy_le_entropy_prod {G : Type*} [Countable G] [hG : MeasurableSpace G]
    [MeasurableSingletonClass G] [CommGroup G] [MeasurableMul₂ G]
    {I : Type*} {s : Finset I} {i₀ : I} (hi₀ : i₀ ∈ s) {X : I → Ω → G} [∀ i, FiniteRange (X i)]
    (hX : (i : I) → Measurable (X i)) (h_indep : iIndepFun X μ) :
    H[X i₀ ; μ] ≤ H[∏ i ∈ s, X i ; μ] := by
  have hs : s.Nonempty := ⟨i₀, hi₀⟩
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp_all
  | cons j s Hnot _ Hind =>
  rw [Finset.prod_cons]
  rcases Finset.mem_cons.mp hi₀ with rfl | hi₀
  · calc
      _ ≤ max H[X i₀ ; μ] H[∏ i ∈ s, X i ; μ] := le_max_left _ _
      _ ≤ H[X i₀ * ∏ i ∈ s, X i ; μ] := by
        refine max_entropy_le_entropy_mul (hX i₀) (by fun_prop) ?_
        exact iIndepFun.indepFun_finsetProd_of_notMem h_indep hX Hnot |>.symm
  · calc
      _ ≤ H[∏ i ∈ s, X i ; μ] := Hind hi₀
      _ ≤ max H[X j ; μ] H[∏ i ∈ s, X i ; μ] := le_max_right _ _
      _ ≤ H[X j * ∏ x ∈ s, X x ; μ] := by
        refine max_entropy_le_entropy_mul (hX j) (by fun_prop) ?_
        exact iIndepFun.indepFun_finsetProd_of_notMem h_indep hX Hnot |>.symm

end IsProbabilityMeasure
end ProbabilityTheory
end
end

/- PFR.ForMathlib.Entropy.Kernel.RuzsaDist -/
section
/-!
# Ruzsa distance between kernels

## Notations

* `dk[κ ; μ # η ; ν] = `
-/

section

open Real MeasureTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {T T' T'' G : Type*} [MeasurableSpace T] [MeasurableSpace T'] [MeasurableSpace T'']
  [MeasurableSpace G] [AddCommGroup G]

/-- The Rusza distance between two measures, defined as `H[X - Y] - H[X]/2 - H[Y]/2` where `X`
and `Y` are independent variables distributed according to the two measures. -/
noncomputable
def rdistm (μ ν : Measure G) : ℝ := Hm[(μ.prod ν).map (fun x ↦ x.1 - x.2)] - Hm[μ]/2 - Hm[ν]/2

/-- The Rusza distance between two kernels taking values in the same space, defined as the average
Rusza distance between the image measures. -/
noncomputable
def rdist (κ : Kernel T G) (η : Kernel T' G) (μ : Measure T) (ν : Measure T') : ℝ :=
  (μ.prod ν)[fun p ↦ rdistm (κ p.1) (η p.2)]

/-- The Rusza distance between two kernels taking values in the same space, defined as the average
Rusza distance between the image measures. -/
notation3:max "dk[" κ " ; " μ " # " η " ; " μ' "]" => rdist κ η μ μ'

@[simp] lemma rdist_zero_right (κ : Kernel T G) (η : Kernel T' G) (μ : Measure T) :
    dk[κ ; μ # η ; 0] = 0 := by
  simp [rdist]

@[simp] lemma rdist_zero_left (κ : Kernel T G) (η : Kernel T' G) (ν' : Measure T') :
    dk[κ ; 0 # η ; ν'] = 0 := by
  simp [rdist]

section

variable [Countable T] [MeasurableSingletonClass T] [Countable T'] [MeasurableSingletonClass T']

lemma rdist_eq {κ : Kernel T G} {η : Kernel T' G} {μ : Measure T} {ν : Measure T'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    dk[κ ; μ # η ; ν] = (μ.prod ν)[fun p ↦ Hm[((κ p.1).prod (η p.2)).map (fun x ↦ x.1 - x.2)]]
      - Hk[κ, μ]/2 - Hk[η, ν]/2 := by
  rw [rdist]
  simp_rw [rdistm]
  rw [integral_sub, integral_sub]
  · simp_rw [div_eq_mul_inv, integral_mul_const, integral_prod _ (integrable_of_finiteSupport _)]
    simp [entropy]
  all_goals { exact integrable_of_finiteSupport _ }

variable [MeasurableSingletonClass G] [Countable G]

lemma rdist_eq'
    {κ : Kernel T G} {η : Kernel T' G} [IsFiniteKernel κ] [IsFiniteKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    dk[κ ; μ # η ; ν] =
      Hk[map ((prodMkRight T' κ) ×ₖ (prodMkLeft T η)) (fun x ↦ x.1 - x.2), μ.prod ν]
      - Hk[κ, μ]/2 - Hk[η, ν]/2 := by
  rw [rdist_eq]
  congr with p
  simp only
  rw [map_apply _ (by fun_prop), prod_apply, prodMkLeft_apply, prodMkRight_apply]

lemma rdist_symm {κ : Kernel T G} {η : Kernel T' G} [IsFiniteKernel κ] [IsFiniteKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    dk[κ ; μ # η ; ν] = dk[η ; ν # κ ; μ] := by
  rw [rdist_eq', rdist_eq', sub_sub, sub_sub, add_comm]
  congr 1
  rw [← entropy_comap_swap, comap_map_comm _ _ (by fun_prop), entropy_sub_comm, Measure.comap_swap,
    Measure.prod_swap, comap_prod_swap, map_map _ (by fun_prop) (by fun_prop)]
  congr

@[simp] lemma rdist_zero_kernel_right {κ : Kernel T G} [IsFiniteKernel κ]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    dk[κ ; μ # 0 ; ν] = - Hk[κ, μ] / 2 := by
  rw [rdist_eq']
  simp only [prodMkLeft_zero, entropy_zero_kernel, zero_div, sub_zero]
  rw [sub_eq_iff_eq_add]
  ring_nf
  have : map (prodMkRight T' κ ×ₖ (0 : Kernel (T × T') G)) (fun x ↦ x.1 - x.2)
      = 0 := by
    ext1 x
    rw [map_apply _ (by fun_prop), prod_apply]
    simp
  rw [this, entropy_zero_kernel]

@[simp] lemma rdist_zero_kernel_left {η : Kernel T' G} [IsFiniteKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    dk[0 ; μ # η ; ν] = - Hk[η, ν] / 2 := by
  rw [rdist_symm, rdist_zero_kernel_right]

@[simp] lemma rdist_dirac_zero_right {κ : Kernel T G} [IsFiniteKernel κ]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    dk[κ ; μ # const T' (Measure.dirac 0) ; ν] = Hk[κ, μ] / 2 := by
  rw [rdist_eq']
  simp only [entropy_const, measure_univ, ENNReal.toReal_one, measureEntropy_dirac, mul_zero,
    zero_div, sub_zero]
  rw [sub_eq_iff_eq_add]
  ring_nf
  have : map (prodMkRight T' κ ×ₖ prodMkLeft T (const T' (Measure.dirac 0)))
        (fun x ↦ x.1 - x.2)
      = prodMkRight T' κ := by
    ext x s hs
    rw [prodMkRight_apply, map_apply _ (by fun_prop), prod_apply, prodMkLeft_apply, const_apply,
      prodMkRight_apply, Measure.map_apply measurable_sub hs,
      Measure.prod_apply (measurable_sub hs)]
    have (x : G) : Prod.mk x ⁻¹' ((fun p : G × G ↦ p.1 - p.2) ⁻¹' s) = {y | x - y ∈ s} := by
      ext; simp
    simp_rw [this]
    have (x : G) : Set.indicator {y | x - y ∈ s} (1 : G → ℝ≥0∞) 0 = s.indicator (fun _ ↦ 1) x := by
      by_cases hx : x ∈ s <;> simp [hx]
    simp only [Measure.dirac_apply, this]
    rw [lintegral_indicator_const hs, one_mul]
  rw [this, entropy_prodMkRight']

@[simp] lemma rdist_dirac_zero_left {η : Kernel T' G} [IsFiniteKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν] :
    dk[const T (Measure.dirac 0) ; μ # η ; ν] = Hk[η, ν] / 2 := by
  rw [rdist_symm, rdist_dirac_zero_right]

lemma ruzsa_triangle_aux {T : Type*} [MeasurableSpace T] (κ : Kernel T (G × G)) (η : Kernel T G)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    map (κ ×ₖ η) (fun p ↦ p.2 - p.1.2)
      = map (η ×ₖ snd κ) (fun p ↦ p.1 - p.2) := by
  have : (fun p : G × G ↦ p.1 - p.2) = (fun p ↦ p.2 - p.1) ∘ Prod.swap := by ext1 p; simp
  rw [this, ← map_map _ measurable_swap .of_discrete, map_prod_swap]
  ext x s hs
  rw [map_apply' _ (by fun_prop) _ hs, map_apply' _ (by fun_prop) _ hs,
    prod_apply' _ _ _ .of_discrete, prod_apply' _ _ _ .of_discrete, lintegral_snd _ _ .of_discrete]
  congr

lemma abs_sub_entropy_le_rdist {κ : Kernel T G} {η : Kernel T' G}
    [IsMarkovKernel κ] [IsMarkovKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η ν) :
    |Hk[κ, μ] - Hk[η, ν]| ≤ 2 * dk[κ ; μ # η ; ν] := by
  have h := max_entropy_le_entropy_sub_prod (prodMkRight T' κ) (prodMkLeft T η) (μ.prod ν)
    (hκ.prodMkRight ν) (hη.prodMkLeft μ)
  rw [entropy_prodMkRight', entropy_prodMkLeft] at h
  rw [rdist_eq', abs_le]
  constructor
  · linarith [le_max_right (Hk[κ, μ]) (Hk[η, ν])]
  · linarith [le_max_left (Hk[κ, μ]) (Hk[η, ν])]

lemma rdist_nonneg {κ : Kernel T G} {η : Kernel T' G}
    [IsMarkovKernel κ] [IsMarkovKernel η]
    {μ : Measure T} {ν : Measure T'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [FiniteSupport μ] [FiniteSupport ν]
    (hκ : AEFiniteKernelSupport κ μ) (hη : AEFiniteKernelSupport η ν) :
    0 ≤ dk[κ ; μ # η ; ν] := by
  suffices 0 ≤ 2 * dk[κ ; μ # η ; ν] by linarith
  calc 0 ≤ |Hk[κ, μ] - Hk[η, ν]| := abs_nonneg _
  _ ≤ 2 * dk[κ ; μ # η ; ν] := abs_sub_entropy_le_rdist hκ hη

-- Kernel equivalent of `H[X - Y; μ] ≤ H[X - Z; μ] + H[Z - Y; μ] - H[Z; μ]`
-- `κ` is `⟨X,Y⟩`, `η` is `Z`. Independence is expressed through the product `×ₖ`.
/-- The **improved entropic Ruzsa triangle inequality**. -/
lemma ent_of_diff_le (κ : Kernel T (G × G)) (η : Kernel T G) [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure T) [IsProbabilityMeasure μ] [FiniteSupport μ]
    (hκ : FiniteKernelSupport κ) (hη : FiniteKernelSupport η) :
    Hk[map κ (fun p : G × G ↦ p.1 - p.2), μ]
      ≤ Hk[map ((fst κ) ×ₖ η) (fun p : G × G ↦ p.1 - p.2), μ]
        + Hk[map (η ×ₖ (snd κ)) (fun p : G × G ↦ p.1 - p.2), μ]
        - Hk[η, μ] := by
  have hκη := hκ.prod hη
  have h1 : Hk[map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, (p.1.2, p.1.1 - p.1.2))), μ]
        + Hk[map κ (fun p ↦ p.1 - p.2), μ]
      ≤ Hk[map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.1 - p.1.2)), μ]
        + Hk[map κ (fun p ↦ (p.2, p.1 - p.2)), μ] := by
    have h := entropy_triple_add_entropy_le
      (map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, (p.1.2, p.1.1 - p.1.2)))) μ
    simp only [snd_map_prod _ .of_discrete] at h
    rw [deleteMiddle_map_prod _ .of_discrete] at h
    have : map (κ ×ₖ η) (fun x ↦ x.1.1 - x.1.2)
        = map κ (fun p ↦ p.1 - p.2) := by
      have : (fun x : (G × G) × G ↦ x.1.1 - x.1.2)
        = (fun x ↦ x.1 - x.2) ∘ Prod.fst := by ext1 y; simp
      rw [this, ← map_map _ (by fun_prop) (by fun_prop), ← Kernel.fst_eq, fst_prod]
    rw [this] at h
    refine (h ?_).trans_eq ?_
    · apply FiniteKernelSupport.aefiniteKernelSupport
      apply FiniteKernelSupport.map
      exact hκ.prod hη
    congr 2
    have : (fun x : (G × G) × G ↦ (x.1.2, x.1.1 - x.1.2))
      = (fun x ↦ (x.2, x.1 - x.2)) ∘ Prod.fst := by ext1 y; simp
    rw [this, ← map_map _ (by fun_prop) (by fun_prop), ← Kernel.fst_eq, fst_prod]
  have h2 : Hk[map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.1 - p.1.2)), μ]
      ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2), μ]
        + Hk[map (κ ×ₖ η) (fun p ↦ p.1.2 - p.2), μ] := by
    calc Hk[map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.1 - p.1.2)), μ]
      ≤ Hk[map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.2 - p.2)), μ] := by
          have : (fun p : (G × G) × G ↦ (p.1.1 - p.2, p.1.1 - p.1.2))
            = (fun p ↦ (p.1, p.1 - p.2)) ∘ (fun p ↦ (p.1.1 - p.2, p.1.2 - p.2)) := by ext1; simp
          rw [this, ← map_map _ (by fun_prop) (by fun_prop)]
          apply entropy_map_le _ _
          apply FiniteKernelSupport.aefiniteKernelSupport
          apply hκη.map
    _ ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2), μ]
        + Hk[map (κ ×ₖ η) (fun p ↦ p.1.2 - p.2), μ] := by
          have h : 0 ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2), μ]
              + Hk[map (κ ×ₖ η) (fun p ↦ p.1.2 - p.2), μ]
              - Hk[map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, p.1.2 - p.2)), μ] := by
            have h' := mutualInfo_nonneg (κ := map (κ ×ₖ η)
              (fun p ↦ (p.1.1 - p.2, p.1.2 - p.2))) (μ := μ) ?_
            · rwa [mutualInfo, fst_map_prod _ .of_discrete, snd_map_prod _ .of_discrete] at h'
            apply FiniteKernelSupport.aefiniteKernelSupport
            apply hκη.map
          linarith
  have h3 : Hk[map κ (fun p : G × G ↦ (p.2, p.1 - p.2)), μ]
      ≤ Hk[κ, μ] := by
    exact entropy_map_le _ (hκ.aefiniteKernelSupport _)
  have h4 : Hk[map (κ ×ₖ η) (fun p ↦ (p.1.1 - p.2, (p.1.2, p.1.1 - p.1.2))), μ]
      = Hk[κ ×ₖ η, μ] := by
    refine entropy_of_map_eq_of_map
      (fun p : G × G × G ↦ ((p.2.2 + p.2.1, p.2.1), -p.1 + p.2.2 + p.2.1))
      (fun p : (G × G) × G ↦ (p.1.1 - p.2, (p.1.2, p.1.1 - p.1.2))) ?_ ?_ ?_
        (hκη.aefiniteKernelSupport _)
    · rw [map_map _ (by fun_prop) (by fun_prop)]
      suffices ((fun p : G × G × G ↦ ((p.2.2 + p.2.1, p.2.1), -p.1 + p.2.2 + p.2.1))
          ∘ fun p ↦ (p.1.1 - p.2, p.1.2, p.1.1 - p.1.2)) = id by
        simp_rw [this, map_id]
      ext1 p
      simp
    · rfl
    apply FiniteKernelSupport.aefiniteKernelSupport
    apply hκη.map
  have h5 : Hk[κ ×ₖ η, μ] = Hk[κ, μ] + Hk[η, μ] := by
    rw [entropy_prod (hκ.aefiniteKernelSupport _) (hη.aefiniteKernelSupport _)]
  rw [h4, h5] at h1
  calc Hk[map κ (fun p : G × G ↦ p.1 - p.2), μ]
    ≤ Hk[map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2), μ]
      + Hk[map (κ ×ₖ η) (fun p ↦ p.1.2 - p.2), μ] - Hk[η, μ] := by
        linarith
  _ = Hk[map (κ ×ₖ η) (fun p ↦ p.1.1 - p.2), μ]
      + Hk[map (κ ×ₖ η) (fun p ↦ p.2 - p.1.2), μ] - Hk[η, μ] := by
        congr 2
        rw [← entropy_neg, map_map _ (by fun_prop) (by fun_prop)]
        congr with p
        simp
  _ = Hk[map ((fst κ) ×ₖ η) (fun p : G × G ↦ p.1 - p.2), μ]
      + Hk[map (η ×ₖ (snd κ)) (fun p : G × G ↦ p.1 - p.2), μ]
      - Hk[η, μ] := by
        congr 3
        · ext x s hs
          rw [map_apply' _ (by fun_prop) _ hs, map_apply' _ (by fun_prop) _ hs,
            prod_apply', prod_apply', lintegral_fst]
          · congr with x
          · exact .of_discrete
          · exact measurable_sub hs
          · exact .of_discrete
        · exact ruzsa_triangle_aux κ η

end

-- note : Measure.prod should be made to use dot notation in the infoview

variable [MeasurableSingletonClass T] [MeasurableSingletonClass T'] [MeasurableSingletonClass T'']
variable [MeasurableSingletonClass G] [Countable G]

lemma rdist_triangle_aux1 (κ : Kernel T G) (η : Kernel T' G)
    [IsMarkovKernel κ] [IsMarkovKernel η]
    (μ : Measure T) (μ' : Measure T') (μ'' : Measure T'')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [FiniteSupport μ] [FiniteSupport μ'] [FiniteSupport μ''] :
    Hk[map (prodMkRight T' (prodMkRight T'' κ) ×ₖ prodMkLeft (T × T'') η)
          (fun p ↦ p.1 - p.2), (μ.prod μ'').prod μ']
      = Hk[map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun x ↦ x.1 - x.2),
        μ.prod μ'] := by
  have hAB : ∀ᵐ x ∂(μ.prod μ'), x ∈ ((μ.pfrSupport ×ˢ μ'.pfrSupport : Finset (T × T')) : Set (T × T')) :=
    Measure.prod_of_full_measure_finset (measure_compl_support μ) (measure_compl_support μ')
  have hAC : (μ.prod μ'') ((μ.pfrSupport ×ˢ μ''.pfrSupport : Finset (T × T'')) : Set (T × T''))ᶜ = 0 :=
    Measure.prod_of_full_measure_finset (measure_compl_support μ) (measure_compl_support μ'')
  have hACB : ∀ᵐ x ∂(μ.prod μ'').prod μ', x ∈
      (((μ.pfrSupport ×ˢ μ''.pfrSupport) ×ˢ μ'.pfrSupport : Finset ((T × T'') × T')) : Set ((T × T'') × T'))
        := Measure.prod_of_full_measure_finset hAC (measure_compl_support μ')
  simp_rw [entropy, integral_eq_setIntegral hAB, integral_eq_setIntegral hACB,
    setIntegral_finset _ .finset, smul_eq_mul, Measure.prod_real_singleton, Finset.sum_product,
    mul_assoc, ← Finset.mul_sum]
  congr with x
  have : ∀ z y, map (prodMkRight T' (prodMkRight T'' κ) ×ₖ prodMkLeft (T × T'') η)
        (fun p ↦ p.1 - p.2) ((x, z), y)
      = map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun p ↦ p.1 - p.2) (x, y) := by
    intro z y
    ext s hs
    rw [map_apply' _ (by fun_prop) _ hs, map_apply' _ (by fun_prop) _ hs, prod_apply, prod_apply]
    simp
  simp_rw [this, ← Finset.sum_mul, sum_measureReal_singleton, Measure.real,
    measure_of_measure_compl_eq_zero (measure_compl_support μ'')]
  simp

lemma rdist_triangle_aux2 (η : Kernel T' G) (ξ : Kernel T'' G)
    [IsMarkovKernel η] [IsMarkovKernel ξ]
    (μ : Measure T) (μ' : Measure T') (μ'' : Measure T'')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [FiniteSupport μ] [FiniteSupport μ'] [FiniteSupport μ''] :
    Hk[map (prodMkLeft (T × T'') η ×ₖ prodMkRight T' (prodMkLeft T ξ))
      (fun p ↦ p.1 - p.2), (μ.prod μ'').prod μ']
    = Hk[map (prodMkRight T'' η ×ₖ prodMkLeft T' ξ) (fun x ↦ x.1 - x.2), μ'.prod μ''] := by
  have hBC :
      ∀ᵐ x ∂(μ'.prod μ''), x ∈ ((μ'.pfrSupport ×ˢ μ''.pfrSupport : Finset (T' × T'')):Set (T' × T'')) :=
    Measure.prod_of_full_measure_finset (measure_compl_support μ') (measure_compl_support μ'')
  have hAC: (μ.prod μ'') ((μ.pfrSupport ×ˢ μ''.pfrSupport : Finset (T × T'')):Set (T × T''))ᶜ = 0 :=
    Measure.prod_of_full_measure_finset (measure_compl_support μ) (measure_compl_support μ'')
  have hACB : ∀ᵐ x ∂(μ.prod μ'').prod μ', x ∈
      (((μ.pfrSupport ×ˢ μ''.pfrSupport) ×ˢ μ'.pfrSupport : Finset ((T × T'') × T')) : Set ((T × T'') × T'))
    := Measure.prod_of_full_measure_finset hAC (measure_compl_support μ')
  simp_rw [entropy, integral_eq_setIntegral hACB, integral_eq_setIntegral hBC,
    setIntegral_finset _ .finset, smul_eq_mul, Measure.prod_real_singleton]
  conv_rhs => rw [Finset.sum_product_right]
  conv_lhs => rw [Finset.sum_product, Finset.sum_product_right]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr with z
  have : ∀ x y, map (prodMkLeft (T × T'') η ×ₖ prodMkRight T' (prodMkLeft T ξ))
        (fun p ↦ p.1 - p.2) ((x, z), y)
      = map (prodMkLeft T'' η ×ₖ prodMkRight T' ξ) (fun p ↦ p.1 - p.2) (z, y) := by
    intro x y
    ext s hs
    rw [map_apply' _ (by fun_prop) _ hs, map_apply' _ (by fun_prop) _ hs, prod_apply, prod_apply]
    simp
  simp_rw [this, ← Finset.sum_mul, sum_measureReal_singleton, Measure.real,
    measure_of_measure_compl_eq_zero (measure_compl_support μ),
    measure_univ, ENNReal.toReal_one, one_mul, ← mul_assoc, mul_comm _ (μ'' {z}).toReal, mul_assoc,
    ← Finset.mul_sum]
  congr with y
  congr 2 with s _hs
  rw [map_apply _ (by fun_prop), map_apply _ (by fun_prop), prod_apply, prod_apply]
  simp

variable [Countable T] [Countable T'] [Countable T'']

lemma rdist_triangle (κ : Kernel T G) (η : Kernel T' G) (ξ : Kernel T'' G)
    [IsMarkovKernel κ] [IsMarkovKernel η] [IsMarkovKernel ξ]
    (μ : Measure T) (μ' : Measure T') (μ'' : Measure T'')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [FiniteSupport μ] [FiniteSupport μ'] [FiniteSupport μ'']
    (hκ : FiniteKernelSupport κ) (hη : FiniteKernelSupport η) (hξ : FiniteKernelSupport ξ) :
    dk[κ ; μ # ξ ; μ''] ≤ dk[κ ; μ # η ; μ'] + dk[η ; μ' # ξ ; μ''] := by
  rw [rdist_eq', rdist_eq', rdist_eq']
  have h := ent_of_diff_le (prodMkRight T' (prodMkRight T'' κ ×ₖ prodMkLeft T ξ))
    (prodMkLeft (T × T'') η) ((μ.prod μ'').prod μ') ?_ ?_
  rotate_left
  · apply FiniteKernelSupport.prodMkRight
    apply hκ.prodMkRight.prod hξ.prodMkLeft
  · apply Kernel.FiniteKernelSupport.prodMkLeft hη
  have h1 : Hk[map (prodMkRight T' (prodMkRight T'' κ ×ₖ prodMkLeft T ξ)) (fun p ↦ p.1 - p.2),
      (μ.prod μ'').prod μ']
      = Hk[map (prodMkRight T'' κ ×ₖ prodMkLeft T ξ) (fun x ↦ x.1 - x.2), μ.prod μ''] := by
    rw [map_prodMkRight, entropy_prodMkRight']
  have h2 :
      Hk[map (fst (prodMkRight T' (prodMkRight T'' κ ×ₖ prodMkLeft T ξ)) ×ₖ prodMkLeft (T × T'') η)
          (fun p ↦ p.1 - p.2), (μ.prod μ'').prod μ']
      = Hk[map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun x ↦ x.1 - x.2), μ.prod μ'] := by
    rw [fst_prodMkRight, fst_prod]
    exact rdist_triangle_aux1 _ _ _ _ _
  have h3 :
      Hk[map (prodMkLeft (T × T'') η ×ₖ snd (prodMkRight T' (prodMkRight T'' κ ×ₖ prodMkLeft T ξ)))
        (fun p ↦ p.1 - p.2), (μ.prod μ'').prod μ']
      = Hk[map (prodMkRight T'' η ×ₖ prodMkLeft T' ξ) (fun x ↦ x.1 - x.2), μ'.prod μ''] := by
    rw [snd_prodMkRight, snd_prod]
    exact rdist_triangle_aux2 _ _ _ _ _
  have h4 : Hk[prodMkLeft (T × T'') η, (μ.prod μ'').prod μ'] = Hk[η, μ'] := entropy_prodMkLeft
  rw [h1, h2, h3, h4] at h
  calc Hk[map (prodMkRight T'' κ ×ₖ prodMkLeft T ξ) (fun x ↦ x.1 - x.2), μ.prod μ'']
      - Hk[κ , μ] / 2 - Hk[ξ , μ''] / 2
    ≤ Hk[map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun x ↦ x.1 - x.2), μ.prod μ']
      + Hk[map (prodMkRight T'' η ×ₖ prodMkLeft T' ξ) (fun x ↦ x.1 - x.2),
        μ'.prod μ'']
      - Hk[η, μ'] - Hk[κ , μ] / 2 - Hk[ξ , μ''] / 2 := by gcongr
  _ = Hk[map (prodMkRight T' κ ×ₖ prodMkLeft T η) (fun x ↦ x.1 - x.2), μ.prod μ']
      - Hk[κ , μ] / 2 - Hk[η , μ'] / 2
      + (Hk[map (prodMkRight T'' η ×ₖ prodMkLeft T' ξ) (fun x ↦ x.1 - x.2), μ'.prod μ'']
      - Hk[η , μ'] / 2 - Hk[ξ , μ''] / 2) := by ring

end ProbabilityTheory.Kernel
end
end

/- PFR.ForMathlib.FiniteRange.IdentDistrib -/
section
section

-- TODO: Change `ae_snd` to assume `Measurable p`

noncomputable section

open MeasureTheory Measure Filter Set
open scoped Topology MeasureTheory ENNReal NNReal

namespace ProbabilityTheory
section IdentDistrib
universe u u' v
variable {Ω Ω' α ι β β' T : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure Ω} {ν : Measure Ω'} {f g : Ω → β}
  {f' g' : Ω' → β}

/-- If `X` has identical distribution to `X₀`, and `X₀` has finite range, then `X` is almost
everywhere equivalent to a random variable of finite range. -/
lemma identDistrib_of_finiteRange {Ω Ω₀ S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace S] [MeasurableSingletonClass S]
    [hS : Nonempty S] {μ : Measure Ω} {μ₀ : Measure Ω₀} {X₀ : Ω₀ → S} [FiniteRange X₀] {X : Ω → S}
    (hX : Measurable X) (hi : IdentDistrib X₀ X μ₀ μ) :
    ∃ X' : Ω → S, Measurable X' ∧ FiniteRange X' ∧ X' =ᵐ[μ] X := by
  set A := FiniteRange.toFinset X₀
  classical
  let X' (ω : Ω) : S := if (X ω ∈ A) then X ω else hS.some
  refine ⟨X', ?_, ?_, ?_⟩
  · exact .ite (.preimage (Finset.measurableSet A) hX) hX measurable_const
  · apply finiteRange_of_finset X' (A ∪ {hS.some})
    intro ω
    simp [X']
    split <;> simp [*]
  apply Filter.eventuallyEq_of_mem (s := X ⁻¹' A)
  · rw [mem_ae_iff]
    rw [← Set.preimage_compl, ← IdentDistrib.measure_preimage_eq hi]
    · convert! measure_empty (μ := μ₀)
      ext ω
      simp [A]
    measurability
  intro ω
  simp only [mem_preimage, Finset.mem_coe, ite_eq_left_iff, X']
  tauto

/-- A version of `independent_copies` that guarantees that the copies have `FiniteRange` if the
original variables do. -/
lemma independent_copies_finiteRange {X : Ω → α} {Y : Ω' → β}
    (hX : Measurable X) (hY : Measurable Y) [FiniteRange X] [FiniteRange Y]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure Ω) (μ' : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    ∃ ν : Measure (α × β), ∃ X' : α × β → α, ∃
    Y' : α × β → β, IsProbabilityMeasure ν
      ∧ Measurable X' ∧ Measurable Y' ∧ IndepFun X' Y' ν
      ∧ IdentDistrib X' X ν μ ∧ IdentDistrib Y' Y ν μ' ∧ FiniteRange X' ∧ FiniteRange Y' := by
  have : Nonempty α := μ.nonempty_of_neZero.map X
  have : Nonempty β := μ'.nonempty_of_neZero.map Y
  obtain ⟨ν, X', Y', hν, hX', hY', hind, hIdX, hIdY⟩ := independent_copies hX hY μ μ'
  rcases identDistrib_of_finiteRange hX' hIdX.symm with ⟨X'', hX'', hX''_finite, hX''_eq⟩
  rcases identDistrib_of_finiteRange hY' hIdY.symm with ⟨Y'', hY'', hY''_finite, hY''_eq⟩
  use ν, X'', Y''
  refine ⟨hν, hX'', hY'', ?_, ?_, ?_, hX''_finite, hY''_finite⟩
  · exact hind.congr hX''_eq.symm hY''_eq.symm
  · convert IdentDistrib.trans _ hIdX
    exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX'') hX''_eq
  · convert IdentDistrib.trans _ hIdY
    exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hY'') hY''_eq

/-- A version of `independent_copies3_nondep` that guarantees that the copies have `FiniteRange`
if the original variables do. -/
lemma independent_copies3_nondep_finiteRange {α : Type u}
    [mS : MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω₁ : Type u_1} {Ω₂ : Type u_2} {Ω₃ : Type u_3}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {X₁ : Ω₁ → α} {X₂ : Ω₂ → α} {X₃ : Ω₃ → α}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃)
    [FiniteRange X₁] [FiniteRange X₂] [FiniteRange X₃]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (μ₃ : Measure Ω₃)
    [hμ₁ : IsProbabilityMeasure μ₁] [hμ₂ : IsProbabilityMeasure μ₂]
    [hμ₃ : IsProbabilityMeasure μ₃] :
    ∃ (A : Type (max u_1 u_2 u_3)) (_ : MeasurableSpace A) (μA : Measure A)
      (X₁' X₂' X₃' : A → α),
    IsProbabilityMeasure μA ∧
    iIndepFun ![X₁', X₂', X₃'] μA ∧
      Measurable X₁' ∧ Measurable X₂' ∧ Measurable X₃' ∧
      IdentDistrib X₁' X₁ μA μ₁ ∧ IdentDistrib X₂' X₂ μA μ₂ ∧ IdentDistrib X₃' X₃ μA μ₃ ∧
      FiniteRange X₁' ∧ FiniteRange X₂' ∧ FiniteRange X₃' := by
    have : Nonempty α := μ₁.nonempty_of_neZero.map X₁
    obtain ⟨A, mA, μA, X₁', X₂', X₃', hμA, hind, hX₁, hX₂, hX₃, hId₁, hId₂, hId₃⟩ :=
      independent_copies3_nondep hX₁ hX₂ hX₃ μ₁ μ₂ μ₃
    rcases identDistrib_of_finiteRange hX₁ hId₁.symm with ⟨X₁'', hX₁'', hX₁''_finite, hX₁''_eq⟩
    rcases identDistrib_of_finiteRange hX₂ hId₂.symm with ⟨X₂'', hX₂'', hX₂''_finite, hX₂''_eq⟩
    rcases identDistrib_of_finiteRange hX₃ hId₃.symm with ⟨X₃'', hX₃'', hX₃''_finite, hX₃''_eq⟩
    use A, mA, μA, X₁'', X₂'', X₃''
    refine ⟨hμA, ?_, hX₁'', hX₂'', hX₃'', ?_, ?_, ?_, hX₁''_finite, hX₂''_finite, hX₃''_finite⟩
    · apply iIndepFun.ae_eq hind
      intro i; fin_cases i
      all_goals simp [hX₁''_eq.symm, hX₂''_eq.symm, hX₃''_eq.symm]
    · convert IdentDistrib.trans _ hId₁
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₁'') hX₁''_eq
    · convert IdentDistrib.trans _ hId₂
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₂'') hX₂''_eq
    convert IdentDistrib.trans _ hId₃
    exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₃'') hX₃''_eq

/-- A version of `independent_copies4_nondep` that guarantees that the copies have `FiniteRange`
if the original variables do. -/
lemma independent_copies4_nondep_finiteRange {α : Type u}
    [mS : MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω₁ : Type u_1} {Ω₂ : Type u_2} {Ω₃ : Type u_3} {Ω₄ : Type u_4}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace Ω₄]
    {X₁ : Ω₁ → α} {X₂ : Ω₂ → α} {X₃ : Ω₃ → α} {X₄ : Ω₄ → α}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hX₃ : Measurable X₃) (hX₄ : Measurable X₄)
    [FiniteRange X₁] [FiniteRange X₂] [FiniteRange X₃] [FiniteRange X₄]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (μ₃ : Measure Ω₃) (μ₄ : Measure Ω₄)
    [hμ₁ : IsProbabilityMeasure μ₁] [hμ₂ : IsProbabilityMeasure μ₂] [hμ₃ : IsProbabilityMeasure μ₃]
    [hμ₄ : IsProbabilityMeasure μ₄] :
    ∃ (A : Type (max u_1 u_2 u_3 u_4)) (_ : MeasurableSpace A) (μA : Measure A)
      (X₁' X₂' X₃' X₄' : A → α),
    IsProbabilityMeasure μA ∧
    iIndepFun ![X₁', X₂', X₃', X₄'] μA ∧
      Measurable X₁' ∧ Measurable X₂' ∧ Measurable X₃' ∧ Measurable X₄'
      ∧ IdentDistrib X₁' X₁ μA μ₁ ∧ IdentDistrib X₂' X₂ μA μ₂ ∧ IdentDistrib X₃' X₃ μA μ₃
      ∧ IdentDistrib X₄' X₄ μA μ₄ ∧ FiniteRange X₁' ∧ FiniteRange X₂'
      ∧ FiniteRange X₃' ∧ FiniteRange X₄' := by
    have : Nonempty α := μ₁.nonempty_of_neZero.map X₁
    obtain ⟨A, mA, μA, X₁', X₂', X₃', X₄', hμA, hind, hX₁, hX₂, hX₃, hX₄, hId₁, hId₂, hId₃, hId₄⟩ :=
      independent_copies4_nondep hX₁ hX₂ hX₃ hX₄ μ₁ μ₂ μ₃ μ₄
    rcases identDistrib_of_finiteRange hX₁ hId₁.symm with ⟨X₁'', hX₁'', hX₁''_finite, hX₁''_eq⟩
    rcases identDistrib_of_finiteRange hX₂ hId₂.symm with ⟨X₂'', hX₂'', hX₂''_finite, hX₂''_eq⟩
    rcases identDistrib_of_finiteRange hX₃ hId₃.symm with ⟨X₃'', hX₃'', hX₃''_finite, hX₃''_eq⟩
    rcases identDistrib_of_finiteRange hX₄ hId₄.symm with ⟨X₄'', hX₄'', hX₄''_finite, hX₄''_eq⟩
    use A, mA, μA, X₁'', X₂'', X₃'', X₄''
    refine ⟨hμA, ?_, hX₁'', hX₂'', hX₃'', hX₄'', ?_, ?_, ?_, ?_, hX₁''_finite, hX₂''_finite,
        hX₃''_finite, hX₄''_finite⟩
    · apply hind.ae_eq
      intro i; fin_cases i
      all_goals simp [hX₁''_eq.symm, hX₂''_eq.symm, hX₃''_eq.symm, hX₄''_eq.symm]
    · convert IdentDistrib.trans _ hId₁
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₁'') hX₁''_eq
    · convert IdentDistrib.trans _ hId₂
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₂'') hX₂''_eq
    · convert IdentDistrib.trans _ hId₃
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₃'') hX₃''_eq
    · convert IdentDistrib.trans _ hId₄
      exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX₄'') hX₄''_eq


/-- A version of `independent_copies'` that guarantees that the copies have `FiniteRange`
if the original variables do. -/
lemma independent_copies'_finiteRange {I : Type u} [Finite I] {α : I → Type u'}
    [mS : ∀ i : I, MeasurableSpace (α i)] [mS' : ∀ i, MeasurableSingletonClass (α i)]
    [mnon: ∀ i, Nonempty (α i)] {Ω : I → Type v}
    [mΩ : ∀ i : I, MeasurableSpace (Ω i)] (X : ∀ i : I, Ω i → α i) (hX : ∀ i : I, Measurable (X i))
    (μ : ∀ i : I, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, FiniteRange (X i)] :
    ∃ (A : Type (max u v)) (_ : MeasurableSpace A) (μA : Measure A) (X' : ∀ i, A → α i),
    IsProbabilityMeasure μA ∧ iIndepFun X' μA ∧
    ∀ i : I, Measurable (X' i) ∧ IdentDistrib (X' i) (X i) μA (μ i) ∧ FiniteRange (X' i) := by
  cases nonempty_fintype I
  obtain ⟨A, mA, μA, X', ⟨hμA, hindep, hident⟩⟩ := independent_copies' X hX μ
  set h := fun i ↦ (identDistrib_of_finiteRange ((hident i).1) (hident i).2.symm)
  choose X'' hX'' using h
  refine ⟨A, mA, μA, X'', hμA, ?_, ?_⟩
  · apply hindep.ae_eq
    intro i
    exact (hX'' i).2.2.symm
  intro i
  refine ⟨(hX'' i).1, ?_, (hX'' i).2.1⟩
  exact .trans (.of_ae_eq (hX'' i).1.aemeasurable (hX'' i).2.2) (hident i).2

/-
  have : Nonempty α := μ.nonempty_of_neZero.map X
  have : Nonempty β := μ'.nonempty_of_neZero.map Y
  obtain ⟨ν, X', Y', hν, hX', hY', hind, hIdX, hIdY⟩ := independent_copies hX hY μ μ'
  rcases identDistrib_of_finiteRange hX' hIdX.symm with ⟨X'', hX'', hX''_finite, hX''_eq⟩
  rcases identDistrib_of_finiteRange hY' hIdY.symm with ⟨Y'', hY'', hY''_finite, hY''_eq⟩
  use ν, X'', Y''
  refine ⟨hν, hX'', hY'', ?_, ?_, ?_, hX''_finite, hY''_finite⟩
  · exact hind.congr hX''_eq.symm hY''_eq.symm
  · convert IdentDistrib.trans _ hIdX
    exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hX'') hX''_eq
  · convert IdentDistrib.trans _ hIdY
    exact IdentDistrib.of_ae_eq (Measurable.aemeasurable hY'') hY''_eq
-/

end IdentDistrib
end ProbabilityTheory
end
end
end

/- PFR.Mathlib.MeasureTheory.Measure.ProbabilityMeasure -/
section
section

open MeasureTheory ProbabilityMeasure Topology Metric Filter Set ENNReal NNReal
open scoped BoundedContinuousFunction Topology ENNReal NNReal

variable {ι X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- The measure of any connected component depends continuously on the `FiniteMeasure`. -/
lemma continuous_finiteMeasure_apply_of_isClopen [OpensMeasurableSpace X]
    {s : Set X} (s_clopen : IsClopen s) :
    Continuous fun μ : FiniteMeasure X ↦ (μ : Measure X).real s := by
  convert FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.indicator s s_clopen)
  have s_mble : MeasurableSet s := s_clopen.isOpen.measurableSet
  simp [integral_indicator, s_mble, Measure.real]

/-- The probability of any connected component depends continuously on the `ProbabilityMeasure`. -/
lemma continuous_probabilityMeasure_apply_of_isClopen [OpensMeasurableSpace X]
    {s : Set X} (s_clopen : IsClopen s) :
    Continuous fun μ : ProbabilityMeasure X ↦ (μ : Measure X).real s := by
  convert ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.indicator s s_clopen)
  have s_mble : MeasurableSet s := s_clopen.isOpen.measurableSet
  simp [integral_indicator, s_mble, Measure.real]

variable [DiscreteTopology X] [BorelSpace X]

lemma continuous_pmf_apply' (i : X) :
    Continuous fun μ : ProbabilityMeasure X ↦ (μ : Measure X).real {i} :=
  continuous_probabilityMeasure_apply_of_isClopen (s := {i}) <| isClopen_discrete _

lemma continuous_pmf_apply (i : X) : Continuous fun μ : ProbabilityMeasure X ↦ μ {i} := by
  -- KK: The coercion fight here is one reason why I now prefer ℝ-valued and not ℝ≥0-valued probas.
  convert continuous_real_toNNReal.comp (continuous_pmf_apply' i)
  ext
  simp [Measure.real, Function.comp_apply]
  rfl

open Filter in
lemma tendsto_lintegral_of_forall_of_finite [Finite X] {L : Filter ι} (μs : ι → Measure X)
    (μ : Measure X) (f : X →ᵇ ℝ≥0) (h : ∀ x, Tendsto (fun i ↦ μs i {x}) L (𝓝 (μ {x}))) :
    Tendsto (fun i ↦ ∫⁻ x, f x ∂(μs i)) L (𝓝 (∫⁻ x, f x ∂μ)) := by
  cases nonempty_fintype X
  simp only [lintegral_fintype]
  refine tendsto_finsetSum Finset.univ ?_
  exact fun x _ ↦ ENNReal.Tendsto.const_mul (h x) (Or.inr ENNReal.coe_ne_top)

/-- Probability measures on a finite space tend to a limit if and only if the probability masses
of all points tend to the corresponding limits. Version in ℝ≥0. -/
lemma ProbabilityMeasure.tendsto_iff_forall_apply_tendsto {L : Filter ι} [Finite X]
    (μs : ι → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
    Tendsto μs L (𝓝 μ) ↔ ∀ a, Tendsto (μs · {a}) L (𝓝 (μ {a})) := by
  constructor <;> intro h
  · exact fun a ↦ ((continuous_pmf_apply a).continuousAt (x := μ)).tendsto.comp h
  · apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
    intro f
    apply tendsto_lintegral_of_forall_of_finite
    intro a
    -- TODO: rename `ENNReal.continuous_coe` to `ENNReal.continuous_ofNNReal`?
    convert ENNReal.continuous_coe.continuousAt.tendsto.comp (h a)
    · simp [Function.comp_apply, ennreal_coeFn_eq_coeFn_toMeasure]
    · simp [ennreal_coeFn_eq_coeFn_toMeasure]

/-- Probability measures on a finite space tend to a limit if and only if the probability masses
of all points tend to the corresponding limits. Version in ℝ≥0∞. -/
lemma ProbabilityMeasure.tendsto_iff_forall_apply_tendsto_ennreal {L : Filter ι} [Finite X]
    (μs : ι → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
    Tendsto μs L (𝓝 μ) ↔ ∀ a, Tendsto (fun n ↦ (μs n : Measure X) {a}) L
      (𝓝 ((μ : Measure X) {a})) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_apply_tendsto]
  simp [← ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.tendsto_coe]
end
end


