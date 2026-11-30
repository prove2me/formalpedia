-- Prove2me | Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
-- name    : Development_EtaleCohomology_EtaleSheaves_TorSecPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:11.847225+00:00
-- url     : https://prove2.me/theorems/149ba56a-ecd0-5e8c-9c3b-9fcc3e734751
-- title:
--   Tor Sec Pf
-- statement:
--   Definitions and structural lemmas for Tor Sec Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorSecPf.lean

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
namespace LateralTheory.E.TorSecPf
section Loc
variable {S : Type} [CommRing S] (u v : S) {w : S}
end Loc
section T
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
end T
section LC
variable {q : ℕ} [NeZero q] {R : Type} [CommRing R] {δ : ZMod q → R}
lemma exists_not_mem (hδ : CompleteOrthogonalIdempotents δ) (p : PrimeSpectrum R) : ∃ k, δ k ∉ p.asIdeal := by
  by_contra h
  push_neg at h
  apply p.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hδ.complete]
  exact Ideal.sum_mem _ fun k _ => h k
lemma uniq (hδ : CompleteOrthogonalIdempotents δ) (p : PrimeSpectrum R) {j k : ZMod q}
    (hj : δ j ∉ p.asIdeal) (hk : δ k ∉ p.asIdeal) : j = k := by
  by_contra hjk
  have : δ j * δ k ∈ p.asIdeal := by rw [hδ.ortho hjk]; exact p.asIdeal.zero_mem
  rcases p.isPrime.mem_or_mem this with h | h
  · exact hj h
  · exact hk h
def lcOf (hδ : CompleteOrthogonalIdempotents δ) : LocallyConstant (PrimeSpectrum R) (ZMod q) where
  toFun p := Classical.choose (exists_not_mem hδ p)
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    have : (fun p => Classical.choose (exists_not_mem hδ p)) ⁻¹' {y} =
        (PrimeSpectrum.basicOpen (δ y) : Set (PrimeSpectrum R)) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
      constructor
      · rintro rfl; exact Classical.choose_spec (exists_not_mem hδ p)
      · intro h; exact uniq hδ p (Classical.choose_spec (exists_not_mem hδ p)) h
    rw [this]; exact (PrimeSpectrum.basicOpen (δ y)).isOpen
end LC
section Tw
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ε : ZMod q → A}
end Tw
section Main
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε
end Main
section IF
variable {q : ℕ} [NeZero q]
end IF
section Sheets
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] {f g : S} {ε : ZMod q → Localization.Away (f * g)}
  (hε : CompleteOrthogonalIdempotents ε)
include hε
end Sheets
end LateralTheory.E.TorSecPf


