-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.aC_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:18:49.892797+00:00
-- url     : https://prove2.me/submissions/f841511c-eb59-42e2-8ec3-2ec34acf5592

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
import Theorems.hex_08.hex_50.Thm_DiscreteGroups_sglob_DzType_Kon_hT_pow_card
import Theorems.hex_8c.hex_55.Thm_DiscreteGroups_sglob_DzType_Kon_pow_mem_tor
import Theorems.hex_4d.hex_6b.Thm_DiscreteGroups_sglob_DzType_Kon_tor_finite
import Theorems.hex_55.hex_98.Thm_GlobalTheory_CuspGL_exists_algHom_pow_card_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution {n : ℕ} (hn : 0 < n) (θ : AlgebraicClosure F →* ℂ) (ψ : F → ℂ) (k i : ℕ) :
    aC n θ (hT n ψ) (k * Nat.card F ^ i) = aC n θ (hT n ψ) k := by
  unfold aC
  congr 1
  obtain ⟨f, hf⟩ := exists_algHom_pow_card_pow (F := F) i
  have hmaps : Set.MapsTo (fun β : AlgebraicClosure F => β ^ Nat.card F ^ i) (tor F n) (tor F n) :=
    fun β hβ => pow_mem_tor hβ _
  have hinj : Set.InjOn (fun β : AlgebraicClosure F => β ^ Nat.card F ^ i) (tor F n) := by
    intro x _ y _ hxy
    have : f x = f y := by rw [hf, hf]; exact hxy
    exact f.toRingHom.injective this
  have hbij := ((tor_finite (F := F) hn).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj
  refine finsum_mem_eq_of_bijOn (fun β : AlgebraicClosure F => β ^ Nat.card F ^ i) hbij fun β _ => ?_
  rw [hT_pow_card, map_pow, mul_comm k, pow_mul]
end DiscreteGroups.sglob.DzType.Kon
