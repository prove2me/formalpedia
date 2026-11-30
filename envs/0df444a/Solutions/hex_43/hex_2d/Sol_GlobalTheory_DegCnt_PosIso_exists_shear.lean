-- Prove2me | solution 1 for GlobalTheory.DegCnt.PosIso.exists_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T08:36:14.527068+00:00
-- url     : https://prove2.me/submissions/9e5e0421-a546-415c-93f2-f5b3f462941b

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_af.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameBlockAppend
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_4c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormIdealDivisibility
import Theorems.hex_d9.hex_fc.Thm_GlobalTheory_DegCnt_PosIso_Ia_mono
import Theorems.hex_72.hex_38.Thm_GlobalTheory_DegCnt_PosIso_Ia_le
import Theorems.hex_1e.hex_eb.Thm_GlobalTheory_DegCnt_PosIso_Ia_X
import Theorems.hex_7b.hex_c5.Thm_GlobalTheory_DegCnt_PosIso_Xa_ist
import Theorems.hex_39.hex_ac.Thm_GlobalTheory_DegCnt_PosIso_exists_eich
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_bc.hex_ef.Thm_Formalism_HermitianLatticeCounting_P_z_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open NumberField Formalism.HermitianLatticeCounting.P Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.PosIso
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
variable {H : HermSpace K V} {r : ℕ}
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.PosIso
theorem _root_.solution (N : NF H r) (b : Fin r) (hb : N.j ≤ b.val) {x : V} (hx : x ∈ Ia N b.val) :
    ∃ s ∈ Gs N, s N.F.z = N.F.z ∧ ∀ y ∈ N.F.X, s y = y + H.B y (N.ist b) • x := by
  obtain ⟨s, hs, h⟩ := exists_eich N x (N.ist b) 0 (Ia_mono N b.isLt.le hx) (Xa_ist N b hb x (Ia_le N _ hx))
    (by simp [N.ist_iso b b hb hb])
    (fun a _ => by
      rw [N.ist_e a b hb]
      split_ifs with h
      · subst h; simpa using hx
      · simp)
    (fun a ha => by rw [N.ist_e a b hb, if_neg (by rintro rfl; omega)])
    (fun a ha => N.ist_e' a b ha hb)
    (Submodule.mem_sup_right (Submodule.subset_span ⟨b, hb, rfl⟩))
  refine ⟨s, hs, ?_, fun y hy => h y (X_iso N.F hy (Ia_X N hx))⟩
  rw [h _ (z_X N.F (Ia_X N hx)), N.normalForm_dual_orthogonal_last b hb]; simp
end GlobalTheory.DegCnt.PosIso
