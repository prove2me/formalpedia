-- Prove2me | solution 1 for GlobalTheory.RatIsoFrame.exists_isometry_frame_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:20:44.774781+00:00
-- url     : https://prove2.me/submissions/4233c88b-7261-48d3-932a-bc03e63ac9fe

import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotent
import Theorems.hex_0e.hex_14.Thm_GlobalTheory_RatIsoFrame_spanL
import Theorems.hex_1f.hex_5e.Thm_GlobalTheory_RatIsoFrame_zz_eq
import Theorems.hex_5b.hex_b8.Thm_GlobalTheory_RatIsoFrame_rmap_isom
import Theorems.hex_dd.hex_46.Thm_GlobalTheory_RatIsoFrame_rmap_vals
import Theorems.hex_63.hex_c1.Thm_GlobalTheory_RatIsoFrame_rmap_perp
import Theorems.hex_a8.hex_de.Thm_GlobalTheory_RatIsoFrame_tri_span
import Theorems.hex_0b.hex_de.Thm_GlobalTheory_RatIsoFrame_tri_le
import Theorems.hex_0e.hex_fc.Thm_GlobalTheory_RatIsoFrame_tri_map
import Theorems.hex_4a.hex_7f.Thm_GlobalTheory_RatIsoFrame_symm_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open scoped BigOperators
open GlobalTheory GlobalTheory.RatIsoFrame
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (H : Formalism.HermitianLatticeCounting.S6.HermSpace K V) {r : ℕ}
namespace GlobalTheory.RatIsoFrame
theorem _root_.solution : ∀ {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (H : Formalism.HermitianLatticeCounting.S6.HermSpace K V) {r : ℕ} (e f e' f' : Fin r → V) (z z' : V),
    (∀ a b, H.B (e a) (e b) = 0) → (∀ a b, H.B (f a) (f b) = 0) →
    (∀ a b, H.B (e a) (f b) = if a = b then 1 else 0) →
    (∀ a, H.B (e a) z = 0) → (∀ a, H.B (f a) z = 0) → H.B z z ≠ 0 →
    (∀ a b, H.B (e' a) (e' b) = 0) → (∀ a b, H.B (f' a) (f' b) = 0) →
    (∀ a b, H.B (e' a) (f' b) = if a = b then 1 else 0) →
    (∀ a, H.B (e' a) z' = 0) → (∀ a, H.B (f' a) z' = 0) →
    (∀ a, e' a - e a ∈ Submodule.span K (e '' {b | b < a})) →
    z' - z ∈ Submodule.span K (Set.range e) →
    ∃ m : V ≃ₗ[K] V, (∀ x y, H.B (m x) (m y) = H.B x y) ∧ (∀ a, m (e' a) = e a) ∧ (∀ a, m (f' a) = f a) ∧
      m z' = z ∧ (∀ a, m (e a) - e a ∈ Submodule.span K (e '' {b | b < a})) ∧
      (∀ y, (∀ a, H.B (e a) y = 0) → m y - y ∈ Submodule.span K (Set.range e)) ∧
      (∀ a, m.symm (e a) - e a ∈ Submodule.span K (e '' {b | b < a})) ∧
      (∀ y, (∀ a, H.B (e a) y = 0) → m.symm y - y ∈ Submodule.span K (Set.range e)) := by
  intro K V _ _ _ _ _ H r e f e' f' z z' hee hff hef hez hfz hzz he'e hf'f he'f he'z hf'z htri hzd
  have hsp : ∀ a, e a ∈ Submodule.span K (Set.range e') := tri_span e e' htri
  have hsp' : ∀ a, e' a - e a ∈ Submodule.span K (Set.range e) :=
    fun a => Submodule.span_mono (Set.image_subset_range e _) (htri a)
  have hzz'0 : H.B z' z' ≠ 0 := (zz_eq H e z z' hee hez hzd) ▸ hzz
  have hiso := rmap_isom H e f e' f' z z' hee hff hef hez hfz hzz he'e hf'f he'f he'z hf'z hsp hzd
  obtain ⟨v1, v2, v3⟩ := rmap_vals H e f e' f' z z' he'e hf'f he'f he'z hf'z hzz'0
  have hinj : Function.Injective (rmap H e f z e' f' z') := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply H.nondeg
    intro w
    rw [← hiso x w, hx, map_zero, LinearMap.zero_apply]
  set T := rmap H e f z e' f' z' with hTdef
  let m : V ≃ₗ[K] V := LinearEquiv.ofInjectiveEndo T hinj
  have hm : ∀ x, m x = T x := fun x => rfl
  have h5 : ∀ a, T (e a) - e a ∈ Submodule.span K (e '' {b | b < a}) := tri_map e e' T v1 htri
  have h6 : ∀ y, (∀ a, H.B (e a) y = 0) → T y - y ∈ Submodule.span K (Set.range e) :=
    fun y hy => rmap_perp H e f e' f' z z' hsp' hzd y hy
  have hX : Submodule.span K (Set.range e) ≤ (Submodule.span K (Set.range e)).comap T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have : T (e a) = (T (e a) - e a) + e a := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.span_mono (Set.image_subset_range e _) (h5 a))
      (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨m, fun x y => hiso x y, v1, v2, v3, h5, h6, fun a => ?_, fun y hy => ?_⟩
  · have hS := symm_mem m _ (tri_le e T a (fun b _ => h5 b)) _ (h5 a)
    have : m.symm (e a) - e a = -(m.symm (T (e a) - e a)) := by
      rw [map_sub, ← hm, LinearEquiv.symm_apply_apply]; abel
    rw [this]; exact Submodule.neg_mem _ hS
  · have hy' : ∀ a, H.B (e a) (m.symm y) = 0 := by
      intro a
      have : H.B (e a) (m.symm y) = H.B (T (e a)) y := by
        rw [← hiso (e a) (m.symm y), ← hm (m.symm y), LinearEquiv.apply_symm_apply]
      rw [this]
      exact spanL H (by rintro _ ⟨b, rfl⟩; exact hy b) _ (hX (Submodule.subset_span ⟨a, rfl⟩))
    have h := h6 (m.symm y) hy'
    rw [← hm, LinearEquiv.apply_symm_apply] at h
    rw [← neg_sub]; exact Submodule.neg_mem _ h
end GlobalTheory.RatIsoFrame
