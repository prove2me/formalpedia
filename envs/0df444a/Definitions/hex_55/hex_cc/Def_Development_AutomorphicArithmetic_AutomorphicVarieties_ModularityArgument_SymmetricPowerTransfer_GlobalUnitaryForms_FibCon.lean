-- Prove2me | Definitions.hex_55.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_FibCon
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_FibCon
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:19:30.920532+00:00
-- url     : https://prove2.me/theorems/55ccf873-641c-5691-906e-6977fdacb70d
-- title:
--   Fib Con
-- statement:
--   Definitions and structural lemmas for Fib Con, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/FibCon.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob.Fib
open NumberField
def LevFin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Δ : F) (D : Dat Δ), D.Ok → D.U2 ≤ D.UZ ∧ D.U2.relIndex (D.UZ ⊓ SA Δ) ≠ 0
def DetOne : Prop :=
  ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (Δ : K) (g : DX Δ), g ∈ ZD Δ ⊔ KD Δ O → g ∈ SU Δ → g ∈ KD Δ O
def FSConj : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Δ : F) (D : Dat Δ), D.Ok → ∀ t, D.Cone t → ∀ u ∈ D.UZ, ∀ g, D.FS t (u⁻¹ * g * u) = D.FS t g
def FSSupp : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Δ : F) (D : Dat Δ), D.Ok → ∀ ι, IsIotaD ι → ∀ t, D.Cone t → ∀ (γ : DX Δ) s g, HasTr γ s →
    D.FS t (g⁻¹ * ι γ * g) ≠ 0 → D.admitted t s
def HasTrLaw : Prop :=
  ∀ (K : Type) [Field K] (Δ : K) (γ : DX Δ), (γ ∈ SU Δ ↔ ∃ s, HasTr γ s) ∧ (∀ s s', HasTr γ s → HasTr γ s' → s = s') ∧
    ∀ (h : DX Δ) s, HasTr (h * γ * h⁻¹) s ↔ HasTr γ s
end UpperTheory.V.Z.Sym.Glob.Fib


