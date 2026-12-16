-- Prove2me | solution 1 for GlobalTheory.FlatModel.HTCong.norm_le_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:24:33.636795+00:00
-- url     : https://prove2.me/submissions/d9aecc3f-f7fc-45a8-aa7e-55fae3bd73d9

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_bc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPairingApproximation
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_42.hex_dd.Thm_GlobalTheory_Ex_AdicNormSum_norm_le_of_mem_span
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.HTCong
theorem _root_.solution (p : ℕ) [Fact p.Prime] (n : ℕ) (z : 𝓞_ℂ_[p])
    (hz : z ∈ Ideal.span {(p : 𝓞_ℂ_[p]) ^ n}) : ‖(z : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hz
  subst hc
  have h1 : ‖((c : 𝓞_ℂ_[p]) : ℂ_[p])‖ ≤ 1 := by
    have : Valued.v (c : ℂ_[p]) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 c.2
    rw [PadicComplex.norm_eq_norm, Valuation.norm_def]
    have h3 := (Valuation.RankOne.strictMono (Valued.v (R := ℂ_[p]))).monotone
      ((Valued.v (R := ℂ_[p])).restrict_le_iff.2 (show Valued.v (c : ℂ_[p]) ≤ Valued.v (1 : ℂ_[p]) by simpa using this))
    have h4 : ((Valuation.RankOne.hom (Valued.v (R := ℂ_[p])) ((Valued.v (R := ℂ_[p])).restrict 1) : NNReal) : ℝ) = 1 := by simp
    rw [← h4]
    exact_mod_cast h3
  have hp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have h := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
    rw [Padic.norm_p] at h; rw [← h]; congr 1; simp
  push_cast
  rw [norm_mul, norm_pow, hp]
  have : 0 ≤ (p:ℝ)⁻¹ ^ n := by positivity
  nlinarith
