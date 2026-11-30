-- Prove2me | solution 1 for GlobalTheory.SpanRing.inRing_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:17:35.441049+00:00
-- url     : https://prove2.me/submissions/235df12c-d901-4199-a620-a0e54bcb22f4

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Theorems.hex_bc.hex_89.Thm_GlobalTheory_SpanRing_mem_ringR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanRing
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
variable {T rep}
variable {Γ X A : Type} [Group Γ] [CommRing A] {n : ℕ}
  (T : Subalgebra A (X → A)) (rep : X → (Γ →* GL (Fin n) A))
variable {T rep}
namespace GlobalTheory.SpanRing
namespace _root_.GlobalTheory.SpanRing
theorem _root_.solution {ι : Type} (s : Finset ι)
    {a : ι → X → Matrix (Fin n) (Fin n) A}
    (ha : ∀ k ∈ s, _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InRing T rep (a k)) :
    _root_.GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.InRing T rep (∑ k ∈ s, a k) :=
  (_root_.GlobalTheory.SpanRing.mem_ringR T rep _).1
    (Subalgebra.sum_mem _ fun k hk =>
      (_root_.GlobalTheory.SpanRing.mem_ringR T rep _).2 (ha k hk))
end _root_.GlobalTheory.SpanRing
end GlobalTheory.SpanRing
