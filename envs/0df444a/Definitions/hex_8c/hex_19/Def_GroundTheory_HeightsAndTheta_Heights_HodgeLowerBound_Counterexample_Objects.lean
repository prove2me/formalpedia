-- Prove2me | Definitions.hex_8c.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_Objects
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_Objects
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:55:29.454002+00:00
-- url     : https://prove2.me/theorems/8c1966db-d789-4191-bc66-dccdab5163e1
-- title:
--   Objects
-- statement:
--   Definitions and structural lemmas for Objects, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/Objects.lean

import Mathlib
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Theorems.hex_f6.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_constLine_57fa38cec3e1
import Theorems.hex_ca.hex_55.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_isSmoothHerm_tensor_4ba53c5a7da7
import Theorems.hex_98.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_ofMetrics_fs_afa86c0133a5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix ComplexOrder
namespace Line
def lineMetricScaled (c : ℝ) (hc : 0 < c) : HermMetric yLine (trivialBundle (segreCoord yLine) 2)
    (mcPts (mCoordIdeal yLine) \ ∅) lineChart where
  m := 2
  chart l := fun _ => l
  fr _ := 1
  b _ := Pi.basisFun Ω (Fin 2)
  isFrame l := lineMetric.isFrame l
  gram _ _ := (c : ℂ) • 1
  cover := lineMetric.cover
  posDef _ _ _ _ := Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hc)
  compat l l' z hz hl hl' S hS Sz hSz := by
    have h : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Szᴴ * 1 * Sz :=
      lineMetric.compat l l' z hz hl hl' S hS Sz hSz
    show (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Szᴴ * ((c : ℂ) • 1) * Sz
    rw [Matrix.mul_smul, Matrix.smul_mul, ← h]
  torus _ _ _ _ _ _ := rfl
  conj _ _ _ _ := by
    ext p q
    by_cases h : p = q <;> simp [h]
  smooth _ _ _ _ _ _ _ _ := contDiffAt_const
  logBound a t₀ _ := by
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hinv : ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = (c : ℂ)⁻¹ • 1 := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    refine ⟨a, inFrameDomain_line (by rw [lineChart_γ, chartMap_apply, if_pos rfl]; exact one_ne_zero),
      1, one_pos, c⁻¹, inv_pos.mpr hc, c⁻¹, inv_pos.mpr hc, fun t _ _ _ _ => ⟨?_, ?_, ?_⟩⟩
    · show (((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ - ((c⁻¹ : ℝ) : ℂ) • 1).PosSemidef
      rw [hinv, Complex.ofReal_inv, sub_self]
      exact Matrix.PosSemidef.zero
    · show ((((c⁻¹ * (lineChart a).logR t : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹).PosSemidef
      rw [logR_lineChart, hinv]
      have : (((c⁻¹ * Real.exp 1 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (c : ℂ)⁻¹ • 1 =
          ((c⁻¹ * (Real.exp 1 - 1) : ℝ) : ℂ) • 1 := by
        rw [← sub_smul]
        congr 1
        push_cast
        ring
      rw [this]
      refine Matrix.PosSemidef.one.smul ?_
      refine Complex.zero_le_real.mpr (mul_nonneg (inv_nonneg.mpr hc.le) ?_)
      exact sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    · intro p q
      show ‖fderiv ℝ (fun _ : Fin 1 → ℂ => ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) p q) t‖ ≤ _
      rw [fderiv_const_apply, norm_zero]
      positivity
def lineDataScaled (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
    (c : ℝ) (hc : 0 < c) : ComponentData II Unit Unit (PBlk 2) Ω (fun _ => Fin 2 → Ω) :=
  { lineData II hII with h := fun _ => lineMetricScaled c hc }
def lineHodgeScaled (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
    (c : ℝ) (hc : 0 < c) : HodgeData (lineDataScaled II hII c hc) where
  F _ := lineF
  aMu := 0
  Λ := (lineHodge II hII).Λ
  locally := (lineHodge II hII).locally
end Line
section FS
end FS
section Reg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
structure WeightReg (ι : K → Type) [∀ k, Fintype (ι k)] where

  reg : ℝ → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι
  deg : ∀ t A, (reg t A).a = A.a
  smooth : ∀ t A, IsSmoothHerm A → IsSmoothHerm (reg t A)
  shift : ∀ t (A A' : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (k : ℝ), 0 < k → A'.a = A.a →
    (∀ z : (Σ b, ι b) → ℂ, (∀ b, ∃ i, z ⟨b, i⟩ ≠ 0) → A'.h z = k * A.h z) →
    ∀ z : (Σ b, ι b) → ℂ, (∀ b, ∃ i, z ⟨b, i⟩ ≠ 0) → (reg t A').h z = k * (reg t A).h z
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet in

def weightRegRef : WeightReg (PBlk 2) where
  reg _ A := (HermLine.ofMetrics (fun k => fsMetric (PBlk 2 k)) A.a).tensor
    (constLine (A.h (fun _ => 1) / (HermLine.ofMetrics (fun k => fsMetric (PBlk 2 k)) A.a).h (fun _ => 1))
      (div_pos (A.pos _ fun _ => ⟨0, one_ne_zero⟩)
        ((HermLine.ofMetrics (fun k => fsMetric (PBlk 2 k)) A.a).pos _ fun _ => ⟨0, one_ne_zero⟩)))
  deg _ A := by simp [HermLine.tensor, constLine, HermLine.ofMetrics]
  smooth _ A _ := isSmoothHerm_tensor (Inter.isSmoothHerm_ofMetrics_fs _) (isSmoothHerm_constLine _ _)
  shift _ A A' k hk ha hh z _ := by
    have h1 := hh (fun _ => 1) fun _ => ⟨0, one_ne_zero⟩
    simp only [HermLine.tensor, constLine, ha, h1]
    ring
end Reg
section Heights
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
def heightMU (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) (R : WeightReg ι) (eps t' : ℝ)
    (W : Ideal (MRing ι)) : ℝ :=
  (II K ι W 1 ![R.reg t' (muLine H)] + eps * II K ι W 1 ![D.A']) / degC W
def HtInteriorArch (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) (R : WeightReg ι)
    (Ch rd Lval : ℝ) : Prop :=
  ∀ B : ℝ, 4 * (D.f : ℝ) * (D.N : ℝ) ^ 2 ≤ B → ∀ eps t' : ℝ, 0 < eps → eps ≤ 1 → 0 < t' → t' ≤ 1 →
    ∀ W : Ideal (MRing ι), IsArithVar W 1 → D.PX ≤ W → (∀ z ∈ mcPts W, z ∉ D.Bd) →
      -Ch * D.f * D.j' * abelian₂ B rd Lval - eps * D.KA ≤ heightMU D H R eps t' W
end Heights
end GroundTheory.Heights₂.Heights.LowerBoundFree


