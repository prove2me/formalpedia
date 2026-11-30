-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.sum_integral_cons_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:01:30.393034+00:00
-- url     : https://prove2.me/submissions/46095af1-098c-4021-86ed-ea8d5ec9cd1e

import Mathlib
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_51.hex_1a.Def_GroundTheory_AutomorphicForms_GKModules_SmoothVectors
import Definitions.hex_4d.hex_c6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinProducts
import Theorems.hex_c8.hex_07.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integral_cons_kernel
import Theorems.hex_ef.hex_71.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrable_integral_cons_kernel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open NormedSpace Set MeasureTheory
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {d m : ℕ} (X : Fin (d + 1) → 𝔤) {ε : ℝ} (hε : 0 ≤ ε)
    {a : ℝ → ℂ} (ha : Continuous a) (has : tsupport a ⊆ Icc (-ε) ε)
    {K : Fin m → (Fin d → ℝ) → ℂ} (hK : ∀ i, Continuous (K i))
    (hKs : ∀ i, tsupport (K i) ⊆ Metric.closedBall 0 ε) {F : Fin m → G → ℂ}
    (hF : ∀ i, Continuous (F i)) {f₁ : G → ℂ}
    (hd : ∀ y, f₁ y = ∑ i, ∫ t', K i t' * F i (h.revProdExp (Fin.tail X) t' * y)) (x : G) :
    ∑ i, ∫ t, a (t 0) * K i (Fin.tail t) * F i (h.revProdExp X t * x) =
      ∫ s, a s * f₁ (h.expG (s • X 0) * x) := by
  rw [Finset.sum_congr rfl fun i _ => h.integral_cons_kernel X hε ha has (hK i) (hKs i) (hF i) x,
    ← integral_finsetSum _ fun i _ =>
      h.integrable_integral_cons_kernel X ha has (hK i) (hKs i) (hF i) x]
  congr 1; funext s
  rw [hd, Finset.mul_sum]
  congr 1; funext i
  rw [← integral_const_mul]
end GroundTheory.Automorphic.IsExpLieAlgebra
