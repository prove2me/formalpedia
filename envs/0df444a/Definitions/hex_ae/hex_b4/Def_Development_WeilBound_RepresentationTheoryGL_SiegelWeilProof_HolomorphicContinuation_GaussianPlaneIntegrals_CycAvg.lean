-- Prove2me | Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:45:04.003454+00:00
-- url     : https://prove2.me/theorems/aeb49729-f199-5997-b4bb-79bd473428f0
-- title:
--   Cyc Avg
-- statement:
--   Definitions and structural lemmas for Cyc Avg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_3f.hex_c0.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_C
import Theorems.hex_40.hex_06.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_false
import Theorems.hex_72.hex_72.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_true

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
def D (m n d : ℕ) : Finset ((Fin m × Fin n × Bool) →₀ ℕ) :=
  Finset.univ.image (fun f : Fin m × Fin n × Bool → Fin (d + 1) => Finsupp.equivFunOnFinite.symm (fun v => (f v : ℕ)))
def CC {K : Type*} [TopologicalSpace K] (F : K → PX m n) : Prop := ∀ t, Continuous fun k => coeff t (F k)
theorem CC.add {K : Type*} [TopologicalSpace K] {F G : K → PX m n} (hF : CC F) (hG : CC G) : CC fun k => F k + G k :=
  fun t => by simp only [coeff_add]; exact (hF t).add (hG t)
theorem CC.mul {K : Type*} [TopologicalSpace K] {F G : K → PX m n} (hF : CC F) (hG : CC G) : CC fun k => F k * G k :=
  fun t => by
    simp only [coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hF x.1).mul (hG x.2)
theorem CC.const {K : Type*} [TopologicalSpace K] (Q : PX m n) : CC fun _ : K => Q := fun _ => continuous_const
theorem CC.ofC {K : Type*} [TopologicalSpace K] {f : K → ℂ} (hf : Continuous f) : CC fun k => (C (f k) : PX m n) :=
  fun t => by
    simp only [coeff_C]
    by_cases h : (0 : (Fin m × Fin n × Bool) →₀ ℕ) = t
    · simp only [h, if_true]; exact hf
    · simp only [h, if_false]; exact continuous_const
theorem CC.sum {K : Type*} [TopologicalSpace K] {ι : Type*} (s : Finset ι) {F : ι → K → PX m n} (hF : ∀ i, CC (F i)) :
    CC fun k => ∑ i ∈ s, F i k := fun t => by
  simp only [coeff_sum]
  exact continuous_finsetSum _ fun i _ => hF i t
theorem CC.subR {K : Type*} [TopologicalSpace K] {g : K → Matrix (Fin m) (Fin m) ℂ} (hg : Continuous g) (P : PX m n) :
    CC fun k => subR (g k) P := by
  induction P using MvPolynomial.induction_on
  next c => simpa [subR_C] using CC.const (K := K) (MvPolynomial.C c : PX m n)
  next p q hp hq => simpa [map_add] using hp.add hq
  next p v hp =>
    simp only [map_mul]
    refine hp.mul ?_
    rcases v with ⟨a, i, _ | _⟩
    · simp only [subR_X_false]
      exact CC.sum _ fun b => (CC.ofC (((continuous_apply b).comp (continuous_apply a)).comp hg)).mul (CC.const _)
    · simp only [subR_X_true]
      exact CC.sum _ fun b =>
        (CC.ofC (continuous_star.comp (((continuous_apply b).comp (continuous_apply a)).comp hg))).mul (CC.const _)
variable (ε : Fin m → Bool)
def gK (k : Formalism.REAL.KG ε) : Matrix (Fin m) (Fin m) ℂ := Formalism.REAL.toMK k⁻¹
def avg (P : PX m n) : PX m n :=
  ∑ t ∈ D m n P.totalDegree, monomial t (∫ k, coeff t (subR (gK ε k) P) ∂(Formalism.REAL.muK ε))
end PositivityTheory.Rg.Sw.FFTSteps.CA
namespace PositivityTheory.Rg.Sw.FFTSteps
end PositivityTheory.Rg.Sw.FFTSteps


