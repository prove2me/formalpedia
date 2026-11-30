-- Prove2me | Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:55:13.626129+00:00
-- url     : https://prove2.me/theorems/6c09f7b3-c174-5d0e-8590-1f667858a129
-- title:
--   Arith
-- statement:
--   Definitions and structural lemmas for Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/ArithmeticGapBounds/Arith.lean

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.SpectralGap
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
def dg (π : 𝓞 L) (r : ℕ) : Matrix (Fin N) (Fin N) L := diagonal fun i => if (i : ℕ) < r then (π : L) else 1
def mt : Matrix.SpecialLinearGroup (Fin N) L →* Matrix (Fin N) (Fin N) L := Matrix.SpecialLinearGroup.coeMonoidHom
def mo : Matrix.SpecialLinearGroup (Fin N) (𝓞 L) →* Matrix (Fin N) (Fin N) L :=
  (mt L N).comp (Matrix.SpecialLinearGroup.map (algebraMap (𝓞 L) L))
def Kg (π : 𝓞 L) (r : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin N) L) where
  carrier := {g | ∃ γ, dg L N π r * mt L N g = mo L N γ * dg L N π r}
  one_mem' := ⟨1, by rw [map_one, map_one, mul_one, one_mul]⟩
  mul_mem' := by
    rintro g g' ⟨γ, h⟩ ⟨γ', h'⟩
    exact ⟨γ * γ', by rw [map_mul, map_mul, ← mul_assoc, h, mul_assoc, h', mul_assoc]⟩
  inv_mem' := by
    rintro g ⟨γ, h⟩
    refine ⟨γ⁻¹, ?_⟩
    have h1 : mo L N γ⁻¹ * mo L N γ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : mt L N g * mt L N g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc dg L N π r * mt L N g⁻¹ = mo L N γ⁻¹ * (mo L N γ * dg L N π r) * mt L N g⁻¹ := by
          rw [← mul_assoc, h1, one_mul]
      _ = _ := by rw [← h, mul_assoc, mul_assoc, h2, mul_one]
def jS : Matrix.SpecialLinearGroup (Fin N) L →* Sp L N :=
  MonoidHom.pi fun w : InfinitePlace L => Matrix.SpecialLinearGroup.map (n := Fin N) w.embedding
def Arith : Prop := ∀ (L : Type) [Field L] [NumberField L] (π : 𝓞 L), Prime π →
  25 ≤ Ideal.absNorm (Ideal.span {π}) → ∀ N : ℕ, 3 ≤ N → Tri (Kg L N π 0) (Kg L N π 1) (Kg L N π 2)
def Dens : Prop := ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ (π : 𝓞 L), Prime π → ∀ N : ℕ, 3 ≤ N →
  Dense (((Kg L N π 0 ⊔ Kg L N π 1).map (jS L N) : Subgroup (Sp L N)) : Set (Sp L N))
end PositivityTheory.KB.SpectralGap
end


