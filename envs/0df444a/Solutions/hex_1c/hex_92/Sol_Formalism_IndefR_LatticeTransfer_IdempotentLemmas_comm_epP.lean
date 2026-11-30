-- Prove2me | solution 1 for Formalism.IndefR.LatticeTransfer.IdempotentLemmas.comm_epP
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T09:15:03.933326+00:00
-- url     : https://prove2.me/submissions/14207388-ab68-4232-b78c-d9f25b3890b8

import Mathlib
import Definitions.hex_90.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_AllPartsTransfer
import Definitions.hex_2b.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinrankIntSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.TransferLatticeStatement
open Formalism.IndefR.LatticeTransfer.IdempotentLemmas
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
namespace Formalism.IndefR.LatticeTransfer.IdempotentLemmas
theorem _root_.solution [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (X : Module.End K V) (hX : ∀ g, X * ρ g = ρ g * X)
    (H : Subgroup G) (χ : H →* (𝓞 K)ˣ) : X * epP H χ ρ = epP H χ ρ * X := by
  unfold epP
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hX]
end Formalism.IndefR.LatticeTransfer.IdempotentLemmas
