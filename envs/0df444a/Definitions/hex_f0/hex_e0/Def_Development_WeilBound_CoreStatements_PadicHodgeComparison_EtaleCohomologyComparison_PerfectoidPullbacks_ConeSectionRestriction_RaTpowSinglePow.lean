-- Prove2me | Definitions.hex_f0.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RaTpowSinglePow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:23:03.814667+00:00
-- url     : https://prove2.me/theorems/f0e08ee8-caea-5aa4-addd-950e06e9601e
-- title:
--   Ra Tpow Single Pow
-- statement:
--   Definitions and structural lemmas for Ra Tpow Single Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/RaTpowSinglePow.lean

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {n : ℕ}
def fldF (K : Type) [Field K] {R : Type} [CommRing R] [IsDomain R] [Algebra K R] {d : ℕ} (t : Fin d → Rˣ) :
    IntermediateField K (FractionRing R) :=
  IntermediateField.adjoin K (Set.range fun k => algebraMap R (FractionRing R) (t k : R))
theorem ra_tpow_single {d : ℕ} (t : Fin d → Rˣ) (k : Fin d) (z : ℤ) : tpow t (Pi.single k z) = ((t k ^ z : Rˣ) : R) := by
  unfold tpow
  rw [Finset.prod_eq_single k (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp
theorem tpow_mem_torusS (t : Fin (n + 1) → Rˣ) (S : Finset (Fin (n + 2))) (m : Fin (n + 1) → ℤ) (hm : m ∈ expS S) :
    tpow t m ∈ torusS K t S :=
  Algebra.subset_adjoin ⟨m, hm, rfl⟩
theorem t_mem_torusS (t : Fin (n + 1) → Rˣ) (S : Finset (Fin (n + 2))) (hS : (0 : Fin (n + 2)) ∈ S) (k : Fin (n + 1)) :
    (t k : R) ∈ torusS K t S := by
  have h := tpow_mem_torusS (K := K) t S (Pi.single k 1) ⟨fun j _ => by
    rw [Pi.single_apply]; split_ifs <;> norm_num, fun h => absurd hS h⟩
  rwa [ra_tpow_single, zpow_one] at h
end CrystallineSemistableComparison.Pb


