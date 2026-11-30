-- Prove2me | Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:18:38.051122+00:00
-- url     : https://prove2.me/theorems/93da09a0-7062-4259-92b1-a20997145cd2
-- title:
--   Val Count
-- statement:
--   Definitions and structural lemmas for Val Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
namespace GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
open Classical in

def vord (V : ValuationSubring L) (x : L) : ℤ :=
  if h : IsDiscreteValuationRing V then (haveI := h; WithZero.log (Ring.ordFrac V x)) else 0
def vres (φ : K →+* L) (V : ValuationSubring L) : V.comap φ →+* V :=
  φ.restrict (V.comap φ) V fun _ hx => hx
theorem mem_nonunits_comap (φ : K →+* L) (V : ValuationSubring L) (a : K) :
    a ∈ (V.comap φ).nonunits ↔ φ a ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
instance isLocalHom_vres (φ : K →+* L) (V : ValuationSubring L) : IsLocalHom (vres φ V) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hu
  have h : (a : K) ∈ (V.comap φ).nonunits := (ValuationSubring.coe_mem_nonunits_iff).2 hu
  rw [mem_nonunits_comap] at h
  exact (V.coe_mem_nonunits_iff (a := vres φ V a)).1 h ha
def vdeg (φ : K →+* L) (V : ValuationSubring L) : ℕ :=
  letI := (ResidueField.map (vres φ V)).toAlgebra
  Module.finrank (ResidueField (V.comap φ)) (ResidueField V)
def rnorm (φ : K →+* L) : L →* K :=
  letI := φ.toAlgebra
  Algebra.norm K
end GlobalTheory.ValCount
end


