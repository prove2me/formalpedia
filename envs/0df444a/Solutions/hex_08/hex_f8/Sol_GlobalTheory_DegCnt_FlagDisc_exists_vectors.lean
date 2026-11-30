-- Prove2me | solution 1 for GlobalTheory.DegCnt.FlagDisc.exists_vectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:09:45.39407+00:00
-- url     : https://prove2.me/submissions/09fc2cbb-024a-436c-ac87-ed9056a8f1bb

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_a4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStarStableIdealAbsorbingMinors
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSmulMemOfMemSpanLattice
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_be.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairLatticeSumDiscriminantEqNormMinor
import Theorems.hex_b2.hex_0a.Thm_GlobalTheory_DegCnt_FlagDisc_idx_ipow
import Theorems.hex_0f.hex_93.Thm_GlobalTheory_DegCnt_FlagDisc_idx_flag
import Theorems.hex_21.hex_1a.Thm_GlobalTheory_DegCnt_FlagDisc_exists_unitri
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.FlagDisc
open GlobalTheory.DegCnt.DelScale GlobalTheory.DegCnt.Absorb
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegCnt.FlagDisc
theorem _root_.solution (N : NF H r) (F : FlagD H r) {Λ : Submodule (𝓞 K) V} (h : IsFrame F Λ N.aa) {l : ℕ}
    (hr : l ≤ r) (hl : l ≤ r + 1) : ∃ (y : Fin l → V) (M : Matrix (Fin l) (Fin l) K), M.det = 1 ∧
      (∀ a, y a = ∑ b, M a b • F.e (Fin.castLE hl b)) ∧ Submodule.span K (Set.range y) = F.Xa l ∧
      Submodule.span (𝓞 K) (Set.range y) ≤ latF F Λ l ∧
      (idx (latF F Λ l) (Submodule.span (𝓞 K) (Set.range y)) : ℝ) =
        (Ideal.absNorm N.𝔡 : ℝ) ^ (∑ a ∈ Finset.range l, ((r : ℤ) - a)) := by
  have hp : ∀ a : Fin r, (0 : ℤ) ≤ (r : ℤ) - a.val := fun a => by have := a.2; omega
  have h1 : ∀ a : Fin r, ∃ y ∈ Λ, F.e a.castSucc - y ∈ F.Xa a.val := by
    intro a
    have : (1 : K) ∈ lead F Λ a.castSucc := h.1 a ▸ (idx_ipow N.𝔡_ne _ (hp a)).1
    have : (1 : K) • F.e a.castSucc ∈ Λ ⊔ rs (𝓞 K) (F.Xa a.val) := this
    obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.1 this
    rw [one_smul] at e
    exact ⟨v, hv, by rw [← e, add_sub_cancel_left]; exact hw⟩
  choose y hy he using h1
  obtain ⟨M, hM, hM'⟩ := exists_unitri F y he hr hl
  have := idx_flag F Λ y hy he (fun a => (Ideal.absNorm N.𝔡 : ℝ) ^ ((r : ℤ) - a))
    (fun a => h.1 a ▸ (idx_ipow N.𝔡_ne _ (hp a)).2) l hr
  have es : Set.range (fun a : Fin l => y (Fin.castLE hr a)) = y '' {a | a.val < l} := by
    rw [← Fin.range_castLE hr, ← Set.range_comp]; rfl
  refine ⟨fun a => y (Fin.castLE hr a), M, hM, hM', ?_⟩
  rw [es]
  refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
  have h0 : (Ideal.absNorm N.𝔡 : ℝ) ≠ 0 := by exact_mod_cast fun e => N.𝔡_ne (Ideal.absNorm_eq_zero_iff.1 e)
  clear this es hM' hM M hr hl
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, zpow_add₀ h0]
end GlobalTheory.DegCnt.FlagDisc
