-- Prove2me | Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
-- name    : Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:41.202257+00:00
-- url     : https://prove2.me/theorems/8cb90527-1791-5910-a3bc-6d30403b7149
-- title:
--   Exists Int Smul Is Adic Integral In Tensor Basis
-- statement:
--   Definitions and structural lemmas for Exists Int Smul Is Adic Integral In Tensor Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/ExistsIntSmulIsAdicIntegralInTensorBasis.lean

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory.CompanionTheory.Ar
section Field
variable {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]
open Classical in

def eigComp (ρ : O →+* Module.End k V) (σ : O →+* k) (x : V) : V :=
  if h : ∃ p ∈ eigSp ρ σ, x - p ∈ ⨆ σ' ∈ {σ' : O →+* k | σ' ≠ σ}, eigSp ρ σ' then h.choose else 0
def oSpan (ρ : O →+* Module.End k V) {r : ℕ} (v : Fin r → V) : AddSubgroup V :=
  AddSubgroup.closure {x | ∃ (a : O) (i : Fin r), x = ρ a (v i)}
def IsOFamily (ρ : O →+* Module.End k V) (I : AddSubgroup V) {r : ℕ} (v : Fin r → V) : Prop :=
  (∀ i, v i ∈ I) ∧ (∀ a : Fin r → O, ∑ i, ρ (a i) (v i) = 0 → a = 0) ∧ (oSpan ρ v).relIndex I ≠ 0
def logIdx {R : Type} [CommRing R] [Module R V] (F : Submodule R V) {ι : Type} (b : ι → V) : ℝ :=
  Real.log (((Submodule.span R (Set.range b)).toAddSubgroup.relIndex F.toAddSubgroup : ℕ) : ℝ) -
    Real.log ((F.toAddSubgroup.relIndex (Submodule.span R (Set.range b)).toAddSubgroup : ℕ) : ℝ)
end Field
variable {V O Ψ : Type} [AddCommGroup V] [Module ℂ V] [CommRing O] [Fintype Ψ]
def PhiNormSq (ρ : O →+* Module.End ℂ V) (hb : V → V → ℂ) (I : AddSubgroup V) (κ : ℝ) (σ : Ψ → (O →+* ℂ)) {m : ℕ}
    (b : Ψ → Fin m → V) (ν : ℝ) : Prop :=
  ∃ (r k : ℕ) (h : r + k = m) (v : Fin r → V) (q : Ψ → Fin k → V) (T : Ψ → Matrix (Fin m) (Fin m) ℂ),
    IsOFamily ρ I v ∧ (∀ τ c, q τ c ∈ eigSp ρ (σ τ)) ∧
    (∀ τ i, Fin.append (fun a => eigComp ρ (σ τ) (v a)) (q τ) i = ∑ j, T τ j (Fin.cast h i) • b τ j) ∧
    (∀ τ, (T τ).det ≠ 0) ∧
    ν = (((oSpan ρ v).relIndex I : ℕ) : ℝ) *
      ∏ τ, κ ^ r * (Matrix.of fun c c' => hb (q τ c) (q τ c')).det.re / ‖(T τ).det‖ ^ 2
end GlobalTheory.CompanionTheory.Ar.Cusp


