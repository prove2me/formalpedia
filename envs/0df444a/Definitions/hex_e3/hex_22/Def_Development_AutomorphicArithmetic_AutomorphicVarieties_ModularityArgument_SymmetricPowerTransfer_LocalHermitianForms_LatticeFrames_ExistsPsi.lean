-- Prove2me | Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsPsi
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:26:10.820075+00:00
-- url     : https://prove2.me/theorems/e3222c8e-641a-56f4-b9a6-be780048cd88
-- title:
--   Exists Psi
-- statement:
--   Definitions and structural lemmas for Exists Psi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/ExistsPsi.lean

import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_ExistsFrame
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
variable (τ) in

def Bf (c t : K) : K × Etau K τ →ₗ[K] K × Etau K τ →ₗ[K] K :=
  LinearMap.mk₂ K (fun v w => c * v.1 * w.1 + t * QuadraticAlgebra.trace (v.2 * star w.2))
    (fun a b w => by simp [QuadraticAlgebra.trace_def]; ring) (fun a b w => by simp [QuadraticAlgebra.trace_def]; ring)
    (fun a b w => by simp [QuadraticAlgebra.trace_def]; ring) (fun a b w => by simp [QuadraticAlgebra.trace_def]; ring)
def psi (s : K) (β : Etau K τ) : K × Etau K τ →ₗ[K] Etau K τ →ₗ[K] Etau K τ :=
  LinearMap.mk₂ K (fun v y => s • (v.1 • ((ω - star ω) * y) + v.2 * β * star y))
    (fun a b w => by ext <;> simp <;> ring) (fun a b w => by ext <;> simp <;> ring)
    (fun a b w => by ext <;> simp <;> ring) (fun a b w => by ext <;> simp <;> ring)
variable (O) in

def S0 (s : K) (β : Etau K τ) (Λ : Set (Etau K τ)) : Set (K × Etau K τ) := {v | ∀ y ∈ Λ, psi s β v y ∈ Λ}
variable (O) in

structure Uni (c t : K) (S : Set (K × Etau K τ)) : Prop where
  fg : ∃ s : Finset (K × Etau K τ), S = Submodule.span O (s : Set (K × Etau K τ))
  dual : ∀ y, y ∈ S ↔ ∀ x ∈ S, Bf τ c t x y ∈ (algebraMap O K).range
end UpperTheory.V.Z.Sym.Loc.CP


