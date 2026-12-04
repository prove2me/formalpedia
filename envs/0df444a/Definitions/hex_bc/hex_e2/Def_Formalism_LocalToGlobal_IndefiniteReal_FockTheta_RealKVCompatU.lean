-- Prove2me | Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:17:02.46748+00:00
-- url     : https://prove2.me/theorems/bce27ee3-b3a1-5325-9461-62b01fe5bf9d
-- title:
--   Real KVCompat U
-- statement:
--   Definitions and structural lemmas for Real KVCompat U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/RealKVCompatU.lean

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Matrix
namespace Formalism.IndefR.Fock.Exist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def RealKVCompat (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle)
    {S' : D.what₂.Tau → SPar} (M : DSModel W S') (c : CoefA V) (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (Δ : PolF D W.rank V.rank) : Prop :=
  Δ ≠ 0 ∧ ∀ ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ), IsWeilFull ψ V W χV χW ω →
    ∀ f : WO V W → ℂ, IsThetaFunO ψ V W f → f ≠ 0 → (∀ τ, IsFockVacAt (heisO ψ V W) θ τ (cplxO 1 (cart M τ)) f) →
      ∃ io, IsIoW θ M c ω (pureTensorO ψ θ V W (fun _ => 1) (cart M) BV (onb M) f) Δ io
def KVWeight (N p n : ℕ) (κ : ℚ) (Λ : Fin N → ℝ) : Prop :=
  p ≤ N ∧ ∃ ap am : ℕ → ℕ, Antitone ap ∧ Antitone am ∧ (∀ i, p ≤ i → ap i = 0) ∧ (∀ b, N - p ≤ b → am b = 0) ∧
    ((Finset.range p).filter (fun i => ap i ≠ 0)).card + ((Finset.range (N - p)).filter (fun b => am b ≠ 0)).card ≤ n ∧
    ∀ a : Fin N, Λ a =
      if (a : ℕ) < p then (ap a : ℝ) + (n : ℝ) / 2 + (κ : ℝ)
      else -(am (N - 1 - a) : ℝ) - (n : ℝ) / 2 + (κ : ℝ)
def KVWeightCpt (n p q : ℕ) (κ : ℚ) (lam : Fin n → ℝ) : Prop :=
  ∃ ap am : ℕ → ℕ, Antitone ap ∧ Antitone am ∧ (∀ i, p ≤ i → ap i = 0) ∧ (∀ b, q ≤ b → am b = 0) ∧
    ((Finset.range p).filter (fun i => ap i ≠ 0)).card + ((Finset.range q).filter (fun b => am b ≠ 0)).card ≤ n ∧
    ∀ a : Fin n, lam a =
      (if (a : ℕ) < p then (ap a : ℝ) else 0) - (if n - q ≤ (a : ℕ) then (am (n - 1 - a) : ℝ) else 0) + (κ : ℝ)
def RealKVLoc (W : HSp D) {S' : D.what₂.Tau → SPar} (M : DSModel W S') (p : D.what₂.Tau → ℕ) (nV : ℕ)
    (αV : D.what₂.Tau → ℚ) : Prop :=
  ∀ τ, (∀ a, M.ε τ a = decide ((a : ℕ) < p τ)) ∧ KVWeight W.rank (p τ) nV (αV τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ))
def RealKVCompatU (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (αV αW : D.what₂.Tau → ℚ)
    {S' : D.what₂.Tau → SPar} (M : DSModel W S') (c : CoefA V) (BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (Δ : PolF D W.rank V.rank) : Prop :=
  Δ ≠ 0 ∧ ∃ io, ∀ χV χW : (AE D)ˣ →* Circle, (∀ τ, HasInfExp D χV τ (αV τ)) → (∀ τ, HasInfExp D χW τ (αW τ)) →
    ∀ ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ), IsWeilFull ψ V W χV χW ω →
      ∀ f : WO V W → ℂ, IsThetaFunO ψ V W f → f ≠ 0 → (∀ τ, IsFockVacAt (heisO ψ V W) θ τ (cplxO 1 (cart M τ)) f) →
        IsIoW θ M c ω (pureTensorO ψ θ V W (fun _ => 1) (cart M) BV (onb M) f) Δ io
end Formalism.IndefR.Fock.Exist
end


