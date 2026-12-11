-- Prove2me | Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:29:38.61932+00:00
-- url     : https://prove2.me/theorems/2bcaa927-1e04-567d-bc83-98376806c295
-- title:
--   In Real Cone Self
-- statement:
--   Definitions and structural lemmas for In Real Cone Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InRealConeSelf.lean

import Mathlib
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMem
import Definitions.hex_d4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedUniformization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.ChartMono
section Mono
variable {R : Type} [CommRing R] [IsDomain R]
def TraitMono (Dg : DegPre R) (ℓ : LinearMap.BilinForm ℤ Dg.X →ₗ[ℤ] ℤ) (h : R) : Prop :=
  ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ ϖ : W, Irreducible ϖ → ∀ (f : R →+* W)
    (be : LinearMap.BilinForm ℤ Dg.X), (∀ y z, be y z = be z y) → FormAt Dg f ϖ be →
    ∀ k : ℕ, (k : ℤ) = ℓ be → Associated (f h) (ϖ ^ k)
end Mono
section Cone
variable {X : Type} [AddCommGroup X]
def InRealCone {k : ℕ} (γ : Fin k → LinearMap.BilinForm ℤ X) (β : LinearMap.BilinForm ℤ X) : Prop :=
  ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ toReal β = ∑ i, c i • toReal (γ i)
end Cone
end GlobalTheory.ChartMono


