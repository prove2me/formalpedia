-- Prove2me | Definitions.hex_7e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:17:47.115805+00:00
-- url     : https://prove2.me/theorems/7e3492d4-44b7-4b6e-9161-c53c624c087e
-- title:
--   GMat Is Generic Flag
-- statement:
--   Definitions and structural lemmas for GMat Is Generic Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GMatIsGenericFlag.lean

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
section GenU
variable (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) (s : S)
end GenU
variable {Ψ : Type} {p q : ℕ} (Ω : Type) [Field Ω]
def loc (t : GenIx (rk Ψ p q)) : Ψ × Fin (p + q) × Fin (p + q) :=
  match t with
  | ⟨.inl τ, lk⟩ => (τ, wEmb p q lk.1.1, wEmb p q lk.1.2)
  | ⟨.inr τ, lk⟩ => (τ, omEmb p q lk.1.1, omEmb p q lk.1.2)
end GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat


