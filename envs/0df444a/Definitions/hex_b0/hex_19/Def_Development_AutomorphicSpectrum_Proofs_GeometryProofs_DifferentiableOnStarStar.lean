-- Prove2me | Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:04:33.869813+00:00
-- url     : https://prove2.me/theorems/b019a114-9e4d-4b9c-b3ce-bd3894dc83f5
-- title:
--   Differentiable On Star Star
-- statement:
--   Definitions and structural lemmas for Differentiable On Star Star, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DifferentiableOnStarStar.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.Conj
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.Regular
section Polydisc
variable {n a : ℕ}
theorem norm_star_vec (z : Fin n → ℂ) : ‖star z‖ = ‖z‖ := by
  simp only [Pi.norm_def, Pi.star_apply]
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  simp [nnnorm_star]
theorem star_mem_ball {ρ : ℝ} {z : Fin n → ℂ} :
    star z ∈ Metric.ball (0 : Fin n → ℂ) ρ ↔ z ∈ Metric.ball (0 : Fin n → ℂ) ρ := by
  simp only [mem_ball_zero_iff, norm_star_vec]
theorem star_mem_punct {ρ : ℝ} {z : Fin n → ℂ} : star z ∈ punct n a ρ ↔ z ∈ punct n a ρ := by
  simp only [punct, Set.mem_setOf_eq, star_mem_ball, Pi.star_apply, ne_eq, star_eq_zero]
theorem differentiableOn_star_star {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [StarAddMonoid F]
    [StarModule ℂ F] [ContinuousStar F] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V]
    [StarModule ℂ V] [ContinuousStar V] {f : V → F} {B : Set V} (hB : IsOpen B) (hs : ∀ z, star z ∈ B ↔ z ∈ B)
    (hf : DifferentiableOn ℂ f B) : DifferentiableOn ℂ (fun z => star (f (star z))) B := by
  intro z hz
  have h1 : DifferentiableAt ℂ f (star z) := hf.differentiableAt (hB.mem_nhds ((hs z).2 hz))
  have h2 := h1.star_star
  rw [star_star] at h2
  exact h2.differentiableWithinAt
end Polydisc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
def conjPts {R : Type} [CommRing R] {n : ℕ} (ψ : (Fin n → ℂ) → (R →+* ℂ)) (z : Fin n → ℂ) : R →+* ℂ :=
  (starRingEnd ℂ).comp (ψ (star z))
theorem isHolPts_conjPts {R : Type} [CommRing R] {n : ℕ} {ψ : (Fin n → ℂ) → (R →+* ℂ)} {ρ : ℝ}
    (h : IsHolPts (Metric.ball 0 ρ) ψ) : IsHolPts (Metric.ball 0 ρ) (conjPts ψ) :=
  ⟨Metric.isOpen_ball, fun r => differentiableOn_star_star (f := fun b => ψ b r) Metric.isOpen_ball
    (fun _ => star_mem_ball) (h.2 r)⟩
def chart {Xo : Moduli D l} {σ : KA l →+* ℂ} {n a : ℕ} (C : BdryChart Xo σ n a) :
    BdryChart Xo ((starRingEnd ℂ).comp σ) n a where
  a_le := C.a_le
  R := C.R
  t := C.t
  g := C.g
  dim := C.dim
  M := C.M
  ψ := conjPts C.ψ
  hol := isHolPts_conjPts C.hol
  V := C.V
  j := C.j
  j_open := C.j_open
  k := C.k
  tV := C.tV
  m₁ := C.m₁
  m₂ := C.m₂
  pt z := spMap (starRingEnd ℂ) ≫ C.pt (star z)
  pt_eq z hz := by
    obtain ⟨h1, h2⟩ := C.pt_eq (star z) (star_mem_punct.2 hz)
    constructor
    · rw [Category.assoc, h1]
      exact (Spec.map_comp _ _).symm
    · rw [Category.assoc, h2]
      exact (Spec.map_comp _ _).symm
end GlobalTheory.CompanionTheory.Ar.Flat.Conj


