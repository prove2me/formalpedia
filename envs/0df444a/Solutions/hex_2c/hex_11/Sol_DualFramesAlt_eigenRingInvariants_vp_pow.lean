-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.vp_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:46:48.560189+00:00
-- url     : https://prove2.me/submissions/7da3d33c-4a70-47a6-84cd-7b931c672eab

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_d4.hex_21.Thm_DualFramesAlt_eigenRingInvariants_pow_eq_pow_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {s : ℕ} (hs : 0 < s) {ζ : O} (hζ : IsPrimitiveRoot ζ l) {δ : ℤ_[l]} (hδ : δ ^ s = 1) :
    vp l s (ζ ^ (PadicInt.toZMod δ).val) = vp l s ζ := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  unfold vp
  have key : ∀ ω : ℤ_[l], (ζ ^ (PadicInt.toZMod δ).val) ^ (PadicInt.toZMod ω).val =
      ζ ^ (PadicInt.toZMod (δ * ω)).val := by
    intro ω
    rw [← pow_mul, pow_eq_pow_val hζ, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      map_mul]
  simp_rw [key]
  have hμ : ∀ ω, ω ∈ Polynomial.nthRootsFinset s (1 : ℤ_[l]) ↔ ω ^ s = 1 := fun ω =>
    Polynomial.mem_nthRootsFinset hs 1
  have h02 : δ * δ ^ (s - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hs, hδ]
  refine Finset.prod_nbij' (fun ω => δ * ω) (fun ω => δ ^ (s - 1) * ω) ?_ ?_ ?_ ?_ ?_
  · intro ω hω; rw [hμ] at hω ⊢; rw [mul_pow, hω, hδ, one_mul]
  · intro ω hω
    rw [hμ] at hω ⊢
    rw [mul_pow, hω, ← pow_mul, mul_comm (s - 1) s, pow_mul, hδ, one_pow, one_mul]
  · intro ω _; rw [← mul_assoc, mul_comm (δ ^ (s - 1)) δ, h02, one_mul]
  · intro ω _; rw [← mul_assoc, h02, one_mul]
  · intro ω _; rfl
end DualFramesAlt.eigenRingInvariants
