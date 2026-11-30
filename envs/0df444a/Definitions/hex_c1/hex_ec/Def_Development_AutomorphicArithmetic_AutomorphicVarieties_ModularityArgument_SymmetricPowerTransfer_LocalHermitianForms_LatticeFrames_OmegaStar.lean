-- Prove2me | Definitions.hex_c1.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_OmegaStar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_OmegaStar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:43:40.593186+00:00
-- url     : https://prove2.me/theorems/c1ec82be-5e57-5d1f-ba96-123a6ec4fff9
-- title:
--   Omega Star
-- statement:
--   Definitions and structural lemmas for Omega Star, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/LatticeFrames/OmegaStar.lean

import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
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
variable (Δ) in

def mkL (σ : K) : (K × Etau K τ) × (K × Etau K τ) →ₗ[K] Sp Δ τ where
  toFun p := (⟨p.1.1, σ * p.2.1⟩, ⟨⟨p.1.2.re, σ * p.2.2.re⟩, ⟨p.1.2.im, σ * p.2.2.im⟩⟩)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' a b := by ext <;> simp <;> ring
def Mu (u : Etau K τ) (v : K × Etau K τ) : K × Etau K τ := (v.1, u * v.2)
variable (Δ) in

def up (σ : K) (S : Set (K × Etau K τ)) : Set (Sp Δ τ) := {x | ∃ v ∈ S, ∃ w ∈ S, x = mkL Δ σ (v, w)}
variable [IsDomain O] [IsDiscreteValuationRing O] {c t σ : K} {ε : Oˣ} {r : O}
end UpperTheory.V.Z.Sym.Loc.CP


