-- Prove2me | Definitions.hex_5a.hex_b8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepB
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvSepB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:40:31.357831+00:00
-- url     : https://prove2.me/theorems/5ab8977a-717f-5886-a2cf-1a83bbf7f529
-- title:
--   LConv Sep B
-- statement:
--   Definitions and structural lemmas for LConv Sep B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvSepB.lean

import Mathlib
import Definitions.hex_42.hex_ec.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
namespace DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle}
def PosInt (I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  IsInvIntegral I ∧ (∀ f, IsTestFun f → I (fun g => (starRingEnd ℂ) (f g)) = (starRingEnd ℂ) (I f)) ∧
    ∀ f, IsTestFun f → (∀ g, 0 ≤ (f g).re) → 0 ≤ (I f).re ∧ ((I f).re = 0 → ∀ g, (f g).re = 0)
variable (ψ) in

def cK (I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ) (K : Subgroup (GL (Fin m) k)) : ℂ :=
  formI ψ I (delta ψ K) (delta ψ K)
end DiscreteGroups.sglob.LConv
end


