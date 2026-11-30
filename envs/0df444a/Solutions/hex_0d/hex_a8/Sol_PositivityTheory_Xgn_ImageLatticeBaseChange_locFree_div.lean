-- Prove2me | solution 1 for PositivityTheory.Xgn.ImageLatticeBaseChange.locFree_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:40:50.603208+00:00
-- url     : https://prove2.me/submissions/41721f27-9da2-4e1d-8eb3-00874fa777ff

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_17.hex_bf.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ImageLatticeBaseChange
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ImageLatticeBaseChange
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace PositivityTheory.Xgn.ImageLatticeBaseChange
theorem _root_.solution (R : Subalgebra o Ω) {m : ℕ} {w : Ω} (hw : w ≠ 0)
    (L : AddSubgroup (Fin m → Ω)) (hL : ∀ v, v ∈ L ↔ ∀ i, w * v i ∈ R) : LocFree R m L := by
  have hb : ∀ a : Fin m → Ω, (∑ q, a q • w⁻¹ • (Pi.single q 1 : Fin m → Ω)) = fun i => a i * w⁻¹ := by
    intro a
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨?_, 1, fun _ => 1, fun _ => 1, fun _ => R.one_mem, fun _ => R.one_mem, by simp,
    fun _ => ⟨fun q => w⁻¹ • (Pi.single q 1 : Fin m → Ω), ?_, ?_, ?_⟩⟩
  · intro a ha e he
    rw [hL] at he ⊢
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    exact R.mul_mem ha (he i)
  · have h := (Pi.basisFun Ω (Fin m)).linearIndependent.map'
      (LinearEquiv.smulOfNeZero Ω (Fin m → Ω) w⁻¹ (inv_ne_zero hw)).toLinearMap
      (LinearEquiv.ker _)
    simpa [Function.comp_def] using h
  · rw [Submodule.eq_top_iff']
    intro x
    have hx : x = ∑ q, (w * x q) • (w⁻¹ • (Pi.single q 1 : Fin m → Ω)) := by
      rw [hb (fun q => w * x q)]
      funext i
      field_simp
    rw [hx]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  · intro e
    constructor
    · rintro ⟨k, hk⟩
      simp only [one_pow, one_smul] at hk
      refine ⟨fun q => w * e q, fun q => ⟨0, by simpa using (hL e).1 hk q⟩, ?_⟩
      rw [hb]
      funext i
      field_simp
    · rintro ⟨a, ha, rfl⟩
      refine ⟨0, ?_⟩
      simp only [pow_zero, one_smul]
      rw [hb, hL]
      intro i
      obtain ⟨k, hk⟩ := ha i
      simp only [one_pow, one_mul] at hk
      field_simp
      exact hk
end PositivityTheory.Xgn.ImageLatticeBaseChange
