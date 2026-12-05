-- Prove2me | Definitions.hex_cc.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SphericalEisensteinConvergence_f6149e273a67f8e1
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SphericalEisensteinConvergence_f6149e273a67f8e1
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T23:25:22.94655+00:00
-- url     : https://prove2.me/theorems/cc8ab996-ce37-5655-b399-97e92e729040
-- title:
--   Spherical Eisenstein Convergence
-- statement:
--   Definitions and structural lemmas for Spherical Eisenstein Convergence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SphericalEisensteinConvergence.lean

import Mathlib
import Definitions.hex_5b.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinFunctionalEquation_5c60da6f55a2d24d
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
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE npow)
open scoped TensorProduct NNReal
namespace GlobalTheory.Published
def SphericalEisensteinConvergence : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    Algebra.Unramified (𝓞 F) (𝓞 E) →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
      ∀ (j : ℕ) (hj : j ≤ r) (C D : Matrix (Fin n) (Fin j) E), 0 < j → C = X.submatrix id (Fin.castLE hj) →
        D = Y.submatrix id (Fin.castLE hj) →
      ∀ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), IsAdapted σ J X Y L a →
      ∀ h : GAd σ J → ℝ≥0,
        (∀ (p : GAd σ J) (b : GL (Fin j) (AF F ⊗[F] E)), (matHom _ σ J p).1 * adMat F C = adMat F C * b.1 →
          ∀ k ∈ levelAll σ J L a, h (p * k) = absE F E (Matrix.GeneralLinearGroup.det b)) →
      ∀ g : GAd σ J,
        ((∀ s : ℂ, ((n : ℝ) - j) / 2 < s.re →
          GlobalTheory.Eis.CosetConv (parFlag σ J C fun _ => 0) (ratPts σ J) (fun x => npow (h x) (s + ((n : ℂ) - j) / 2)) g) ∧
        DifferentiableOn ℂ (fun s : ℂ => GlobalTheory.Eis.cosetSum (parFlag σ J C fun _ => 0) (ratPts σ J)
          (fun x => npow (h x) (s + ((n : ℂ) - j) / 2)) g) {s | ((n : ℝ) - j) / 2 < s.re}) ∧
        ∀ w ∈ ratPts σ J, Exchanges σ J C D w → ∀ μ : Measure (unipRad σ J C), μ.IsHaarMeasure →
          (∀ s : ℂ, ((n : ℝ) - j) / 2 < s.re →
            Integrable (fun u : unipRad σ J C => npow (h (w * u * g)) (s + ((n : ℂ) - j) / 2)) μ) ∧
          DifferentiableOn ℂ (fun s : ℂ => ∫ u : unipRad σ J C, npow (h (w * u * g)) (s + ((n : ℂ) - j) / 2) ∂μ)
            {s | ((n : ℝ) - j) / 2 < s.re}
end GlobalTheory.Published
end


