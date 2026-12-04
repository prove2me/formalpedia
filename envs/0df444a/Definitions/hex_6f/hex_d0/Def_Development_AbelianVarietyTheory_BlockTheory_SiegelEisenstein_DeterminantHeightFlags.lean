-- Prove2me | Definitions.hex_6f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_DeterminantHeightFlags
-- name    : Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_DeterminantHeightFlags
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T21:04:16.685011+00:00
-- url     : https://prove2.me/theorems/6fd000c1-455e-5c2d-946d-723313633f9f
-- title:
--   Determinant Height Flags
-- statement:
--   Definitions and structural lemmas for Determinant Height Flags, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelEisenstein/DeterminantHeightFlags.lean

import Mathlib
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
namespace GlobalTheory.IndefiniteRowSideFullHecke.DeterminantHeightFlags
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {j : ℕ}
def IsDetHeight (C : Matrix (Fin n) (Fin j) E) (K : Subgroup (GAd σ J)) (h : GAd σ J → ℝ) : Prop :=
  ∀ (p : GAd σ J) (B : GL (Fin j) (AF F ⊗[F] E)), (matHom _ σ J p).1 * adMat F C = adMat F C * B.1 →
    ∀ k ∈ K, h (p * k) = absE F E (GeneralLinearGroup.det B)
def IsRepSet (C : Matrix (Fin n) (Fin j) E) (T : Set (ratPts σ J)) : Prop :=
  Subgroup.IsComplement (((parFlag σ J C fun _ => 0).subgroupOf (ratPts σ J) : Subgroup (ratPts σ J)) : Set (ratPts σ J)) T
example (C : Matrix (Fin n) (Fin 0) E) (K : Subgroup (GAd σ J)) : IsDetHeight σ J C K fun _ => 1 := fun _ B _ _ _ => by
  rw [Subsingleton.elim B 1, map_one, map_one, NNReal.coe_one]
end
def EisensteinMaximalParabolic : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    Algebra.Unramified (𝓞 F) (𝓞 E) →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
      ∀ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), IsAdapted σ J X Y L a →
      ∀ (j : ℕ) (hj : j ≤ r) (C : Matrix (Fin n) (Fin j) E), C = X.submatrix id (Fin.castLE hj) →
      (∀ g, ∃ p ∈ parFlag σ J C (fun _ => 0), ∃ k ∈ levelAll σ J L a, g = p * k) →
      ∀ h : GAd σ J → ℝ, IsDetHeight σ J C (levelAll σ J L a) h →
      ∀ φ : GAd σ J → ℂ, IsAutOn σ J (leftGrp σ J C fun _ => 0) (levelAll σ J L a) φ →
      ∃ Eis : ℂ → GAd σ J → ℂ,
        (∃ c : ℝ, ∀ T : Set (ratPts σ J), IsRepSet σ J C T → ∀ s : ℂ, c < s.re → ∀ g,
          Summable (fun t : T => ‖φ (t.1.1 * g) * (h (t.1.1 * g) : ℂ) ^ s‖) ∧
          Eis s g = ∑' t : T, φ (t.1.1 * g) * (h (t.1.1 * g) : ℂ) ^ s) ∧
        ∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (H : ℂ → GAd σ J → ℂ), U ∈ 𝓝 s₀ ∧
          (∀ s ∈ U, s ≠ s₀ → ∀ g, H s g = (s - s₀) ^ k * Eis s g) ∧ (∀ s ∈ U, IsSmoothModerate σ J (H s)) ∧
          ∀ μ, IsModerateForm σ J μ → DifferentiableOn ℂ (fun s => μ (H s)) U
end GlobalTheory.IndefiniteRowSideFullHecke.DeterminantHeightFlags
end


