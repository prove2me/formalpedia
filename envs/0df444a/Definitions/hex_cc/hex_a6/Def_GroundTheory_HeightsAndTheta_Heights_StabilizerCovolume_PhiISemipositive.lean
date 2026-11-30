-- Prove2me | Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:40.292196+00:00
-- url     : https://prove2.me/theorems/cca6c3df-d1b2-5401-9f46-58665173a61c
-- title:
--   Phi ISemipositive
-- statement:
--   Definitions and structural lemmas for Phi ISemipositive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PhiISemipositive.lean

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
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
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
section Gram
variable {k : ℕ}
def colMat {ι : Type} (w : ι → Fin k → ℂ) : Matrix (Fin k) ι ℂ := (Matrix.of w)ᵀ
def gramVec {ι : Type} [Fintype ι] (w : ι → Fin k → ℂ) : Matrix ι ι ℂ := (colMat w)ᴴ * colMat w
variable {ρ m : Type} [Fintype ρ] [Fintype m]
def quotCol [DecidableEq ρ] (v : ρ → Fin k → ℂ) (u : m → Fin k → ℂ) : Matrix (Fin k) m ℂ :=
  colMat u - colMat v * ((gramVec v)⁻¹ * ((colMat v)ᴴ * colMat u))
def quotGram [DecidableEq ρ] (v : ρ → Fin k → ℂ) (u : m → Fin k → ℂ) : Matrix m m ℂ := (quotCol v u)ᴴ * quotCol v u
end Gram
section Psh
variable {d : ℕ}
end Psh
section Hodge
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
def HermDatum.lieVec (A : HermDatum Em Ψ N j) (hj : j ≤ N) (P : Matrix (Fin N) (Fin N) ℂ) (τ : Ψ)
    (x : Fin N → ℂ) : Fin (N - j) → ℂ :=
  fun c => (Real.sqrt (2 * ‖A.emb τ A.ξ‖) : ℂ) * (P⁻¹ *ᵥ x) (tailIdx hj c)
def HermDatum.lieFam (A : HermDatum Em Ψ N j) (hj : j ≤ N) (P : Matrix (Fin N) (Fin N) ℂ) (τ : Ψ) {ρ : ℕ}
    (v : Fin ρ → Fin N → Em) : Fin ρ → Fin (N - j) → ℂ :=
  fun a => A.lieVec hj P τ (fun b => A.emb τ (v a b))
def HodgeAlong (A : HermDatum Em Ψ N j) (hj : j ≤ N) {d : ℕ}
    (per : (Fin d → ℂ) → Ψ → Matrix (Fin N) (Fin N) ℂ) (I : Submodule (𝓞 Em) (Fin N → Em))
    (φ : (Fin d → ℂ) → ℝ) (U : Set (Fin d → ℂ)) : Prop :=
  ∀ (ρ : ℕ) (v : Fin ρ → Fin N → Em), IsNzFamily I ρ v →
    ∃ (m : ℕ) (u : Ψ → Fin m → Fin N → ℂ) (G : (Fin d → ℂ) → ℂ), DifferentiableOn ℂ G U ∧
      (∀ w ∈ U, ∀ τ, LinearIndependent ℂ
        (Sum.elim (A.lieFam hj (per w τ) τ v) fun b => A.lieVec hj (per w τ) τ (u τ b))) ∧
      (∀ w ∈ U, φ w = (1 / 2) * ∑ τ, Real.log
        (gramVec (Sum.elim (A.lieFam hj (per w τ) τ v) fun b => A.lieVec hj (per w τ) τ (u τ b))).det.re +
          (G w).re) ∧
      IsPsh U fun w => ∑ τ, Real.log
        (quotGram (A.lieFam hj (per w τ) τ v) fun b => A.lieVec hj (per w τ) τ (u τ b)).det.re
end Hodge
def PhiISemipositive.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (Em : Type) [Field Em] [NumberField Em] [IsCMField Em]
    (D : FullerData II Ψ K ι Ω E Em) (I : Submodule (𝓞 Em) (Fin D.N → Em)),
    I ≤ D.herm.L → D.herm.IsIso I → D.herm.IsSat I → (∃ ρ v, IsNzFamily I ρ v) →
    ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (g : (Fin d → ℂ) → (Σ k, ι k) → ℂ), IsOpen U →
      (∀ w ∈ U, g w ∈ mcPts (mCoordIdeal D.y) \ D.Bd) → (∀ p, DifferentiableOn ℂ (fun w => g w p) U) →
      HodgeAlong D.herm (D.j_le.trans (Nat.sub_le _ _)) (fun w => D.per (g w)) I (fun w => phMu D.mu (g w)) U →
      IsPsh U fun w => D.phiI (g w) I
end GroundTheory.Heights₂.Heights.NineStatements


