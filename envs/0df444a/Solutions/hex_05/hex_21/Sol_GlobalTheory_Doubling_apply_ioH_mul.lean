-- Prove2me | solution 1 for GlobalTheory.Doubling.apply_ioH_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:22.015808+00:00
-- url     : https://prove2.me/submissions/2f36ec69-07e1-452e-9303-7af89fc5a270

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_d3.hex_b4.Thm_GlobalTheory_Doubling_mem_degPSH
import Theorems.hex_a6.hex_8b.Thm_GlobalTheory_Doubling_aH_ioDiag
import Theorems.hex_46.hex_8e.Thm_GlobalTheory_Doubling_coe_ioDiag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0)
  (K : Subgroup (HA R σ Q))
variable {Q}
variable {σ ν K}
variable [TopologicalSpace R]
namespace GlobalTheory.Doubling
theorem _root_.solution (h : Q = dblGram finSumFinEquiv J) (hν : ∀ x, ν (conjUnit σ x) = ν x) (hJ : J.det ≠ 0)
    {μ : (R ⊗[F] E)ˣ →* Circle} {s : ℂ} {Φ : HA R σ Q → ℂ} (hΦ : Φ ∈ degPSH σ Q ν K μ s) (x g g' : HA R σ J) :
    Φ (ioH R σ h (x * g, x * g')) = μ (detH R σ J x) * Φ (ioH R σ h (g, g')) := by
  have := (mem_degPSH.1 hΦ).1 (ioDiag h x) (ioH R σ h (g, g'))
  rwa [coe_ioDiag, ← map_mul, aH_ioDiag, abs_detH hν hJ, one_npow, mul_one] at this
end GlobalTheory.Doubling
