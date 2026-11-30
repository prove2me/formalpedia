-- Prove2me | solution 1 for GlobalTheory.LevelCompare.exists_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:49:37.502213+00:00
-- url     : https://prove2.me/submissions/fb57d126-4ff3-4c2b-9216-0b555245d73f

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_75.hex_f8.Thm_GlobalTheory_LevelCompare_exists_zhat
import Theorems.hex_a8.hex_6a.Thm_GlobalTheory_LevelCompare_exists_eq_mul
import Theorems.hex_5d.hex_5c.Thm_GlobalTheory_LevelCompare_exists_basis
import Theorems.hex_28.hex_54.Thm_GlobalTheory_LevelCompare_mem_mulSub
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution (a : ℕ → D.La) (ha : ∀ n m, 0 < n → 0 < m → D.ModN n (a (n * m) - a n)) :
    ∃ x : Lhat D, ∀ n, 0 < n → x - 1 ⊗ₜ a n ∈ mulSub D n := by
  obtain ⟨k, ⟨b⟩⟩ := exists_basis D
  have hz : ∀ i, ∃ z : Zhat, ∀ n : ℕ+, Zhat.red n z = b.repr (a n) i := fun i =>
    exists_zhat (fun n => b.repr (a n) i) fun m n ⟨d, hd⟩ => by
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
      obtain ⟨c, hc⟩ := ha m d m.2 hd0
      rw [hd, ← Finsupp.sub_apply, ← map_sub, hc]
      simp
  choose z hz using hz
  refine ⟨∑ i, z i ⊗ₜ b i, fun n hn => ?_⟩
  rw [← b.sum_repr (a n), TensorProduct.tmul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨w, hw⟩ := exists_eq_mul (n := ⟨n, hn⟩) (z := z i - b.repr (a n) i)
    (by rw [map_sub, map_intCast]; exact sub_eq_zero.2 (hz i ⟨n, hn⟩))
  refine mem_mulSub.2 ⟨w ⊗ₜ b i, ?_⟩
  rw [TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.smul_tmul, ← TensorProduct.sub_tmul, zsmul_one, hw]
  rfl
end GlobalTheory.LevelCompare
