-- Prove2me | solution 1 for GlobalTheory.T.yv_eq_sum_minors_gMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:32:15.74946+00:00
-- url     : https://prove2.me/submissions/105175cc-d773-420a-bca8-e7c6625746fb

import Mathlib
import Definitions.hex_65.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_YvEqSumMinorsGMat
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_02.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_YvEqSumMinorsGMatStatement
import Theorems.hex_d2.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_BlockEmbeddings_yv_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (p q : ℕ) (Ω : Type) [Field Ω] (n : Ψ ⊕ Ψ → ℕ) (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω) (K₀ : Type) [Fintype K₀] (J₀ : K₀ → Type) [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω), ∀ r k, blkF Ψ p q K₀ r = some k → ∀ i : idx J₀ n k, yv A x₀ ⟨k, i⟩ = ∑ I, algebraMap Ω (GenField Ω (rk Ψ p q)) (coefF A ⟨k, i⟩ I) * minorIJ (gMat p q Ω r.1) I (stepCols (p + q) p r.2) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.FMX.BlockEmbeddings.yv_step | exact GlobalTheory.CompanionTheory.Ar.PB.FMX.BlockEmbeddings.yv_step | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.FMX.BlockEmbeddings.yv_step <;> assumption)
end _root_.GlobalTheory.T
