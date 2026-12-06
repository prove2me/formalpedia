-- Prove2me | solution 1 for Cmp6.mem_ker_pow_iff_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:51.93001+00:00
-- url     : https://prove2.me/submissions/001c2880-b598-43f8-a003-9dec6b789a21

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (c : A ≃+* B) (f : A →+* C) (g : B →+* C) (h : ∀ y, g (c y) = f y) (n : ℕ) (y : A) :
    y ∈ RingHom.ker f ^ n ↔ c y ∈ RingHom.ker g ^ n := by
  have hk : RingHom.ker g = (RingHom.ker f).map c := by
    ext z
    obtain ⟨x, rfl⟩ := c.surjective z
    rw [Ideal.apply_mem_of_equiv_iff, RingHom.mem_ker, RingHom.mem_ker, h]
  rw [hk, ← Ideal.map_pow, Ideal.apply_mem_of_equiv_iff]
end Cmp6
