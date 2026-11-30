-- Prove2me | Definitions.hex_9f.hex_cf.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_CoboundaryTrivialActionZero
-- name    : Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_CoboundaryTrivialActionZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:16:51.905957+00:00
-- url     : https://prove2.me/theorems/9fcf869a-1762-403e-aabf-fb0438d92c1e
-- title:
--   Coboundary Trivial Action Zero
-- statement:
--   Definitions and structural lemmas for Coboundary Trivial Action Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CupProductVanishing/CupProductProofs/CoboundaryTrivialActionZero.lean

import Definitions.hex_a1.hex_53.Def_Formalism_WachLatticeTwists_CupProductVanishing_StatVhEInChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open Formalism.RepresentationBoundsCohomology.BR
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.T2
section Triv
variable {O : Type*} [CommRing O] {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] [Module O M]
theorem coboundary_trivial_action_zero (ρ : Representation O Γ M) (h : ∀ g m, ρ g m = m) (c : Γ → M) (hc : c ∈ coB1 ρ) : c = 0 := by
  obtain ⟨v, rfl⟩ := hc
  funext g
  show ρ g v - v = 0
  rw [h, sub_self]
def cocOf (ρ : Representation O Γ M) (h : ∀ g m, ρ g m = m) : H1z ρ →ₗ[O] (Γ → M) :=
  Submodule.liftQ _ (coZ1s ρ).subtype (fun x hx => by
    rw [LinearMap.mem_ker]
    exact coboundary_trivial_action_zero ρ h _ hx)
end Triv
end Formalism.RepresentationBoundsCohomology.T2


