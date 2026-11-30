-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.mem_Lc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:33.041226+00:00
-- url     : https://prove2.me/submissions/4a729a66-caa2-4487-b348-19af91adb2a4

import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Theorems.hex_45.hex_c8.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_exists_unit
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT.Bi
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) {m : ℕ} (hm : 1 ≤ m) (h : GL (Fin n) k) :
    h ∈ Lc Z m ↔ h.val - 1 ∈ Lat Z m := by
  constructor
  · rintro ⟨hG, hC⟩
    have hG' : h ∈ Gz Z := hG
    have hC' : h ∈ GLnLocal.congruenceSubgroup k n m := hC
    rw [GLnLocal.mem_congruenceSubgroup_iff] at hC'
    refine ⟨fun a ha => ?_, fun i j => ?_⟩
    · rw [mul_sub, sub_mul, mul_one, one_mul, hG' a ha]
    · rw [Matrix.sub_apply]
      exact hC'.2 i j
  · intro hx
    obtain ⟨h', hh', hv⟩ := exists_unit hm hx.2
    have heq : h' = h := Units.ext (by rw [hv]; abel)
    have hG : h ∈ Gz Z := by
      intro a ha
      have := hx.1 a ha
      rw [mul_sub, sub_mul, mul_one, one_mul] at this
      exact sub_left_inj.mp this
    exact ⟨hG, heq ▸ hh'⟩
end PositivityTheory.RgUd.T.Desc.SLT.Bi
