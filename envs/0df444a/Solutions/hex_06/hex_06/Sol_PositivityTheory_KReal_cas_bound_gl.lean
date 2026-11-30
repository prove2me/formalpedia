-- Prove2me | solution 1 for PositivityTheory.KReal.cas_bound_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:53:15.649915+00:00
-- url     : https://prove2.me/submissions/3329a1f7-150a-4ef0-8f51-6330effcc36e

import Definitions.hex_2a.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCas
import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Theorems.hex_8a.hex_bc.Thm_PositivityTheory_KReal_CasGl_casK_eq_sum
import Theorems.hex_1b.hex_68.Thm_PositivityTheory_KReal_CasGl_pc_sum
import Theorems.hex_e8.hex_53.Thm_PositivityTheory_KReal_CasGl_kc_sum
import Theorems.hex_04.hex_cf.Thm_PositivityTheory_KReal_CasGl_pc_Eab
import Theorems.hex_af.hex_8a.Thm_PositivityTheory_KReal_CasGl_pc_ad
import Theorems.hex_63.hex_24.Thm_PositivityTheory_KReal_CasGl_kc_mul
import Theorems.hex_4b.hex_7b.Thm_PositivityTheory_KReal_CasGl_adC_sw
import Theorems.hex_2f.hex_75.Thm_PositivityTheory_KReal_CasGl_adC_cas
import Theorems.hex_f8.hex_22.Thm_PositivityTheory_KReal_cas_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open CasGl
namespace PositivityTheory.KReal
theorem _root_.solution {r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] (act : Mat r s →ₗ[ℂ] Module.End ℂ M)
    (hL : IsLie act) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Ix r s → Ix r s → Module.End ℂ V) (hadj : AdjK ρ) (c0 : ℝ)
    (hc0 : casK ρ = (c0 : ℂ) • (1 : Module.End ℂ V)) (ι : V →ₗ[ℂ] M)
    (hι : ∀ a b, sameBlock a b → ∀ v, ι (ρ a b v) = act (Eab a b) (ι v))
    (h5 : StarK act (LinearMap.range ι) c0) :
    (∀ x ∈ genG act (LinearMap.range ι),
      casK (units act) x - (c0 : ℂ) • x ∈ LinearMap.range ι → x ∈ LinearMap.range ι) ∧
    ∀ x ∈ genG act (LinearMap.range ι), ∃ F : Submodule ℂ M, FiniteDimensional ℂ F ∧ x ∈ F ∧ KSt (units act) F := by
  have hcas : casK (units act) = ∑ k : KI r s, units act k.1.1 k.1.2 * units act (swK k).1.1 (swK k).1.2 :=
    casK_eq_sum (units act)
  have h1' : ∀ (k : KI r s) (i : PIx r s), units act k.1.1 k.1.2 * act (Eab i.1.1 i.1.2) -
      act (Eab i.1.1 i.1.2) * units act k.1.1 k.1.2 = ∑ j, adC k j i • act (Eab j.1.1 j.1.2) := by
    intro k i
    simp only [units]
    rw [hL, ← pc_sum (pc_ad k.2 (pc_Eab i.2)), map_sum]
    simp only [map_smul]
    rfl
  have h2' : ∀ (i j : PIx r s), act (Eab i.1.1 i.1.2) * act (Eab j.1.1 j.1.2) -
      act (Eab j.1.1 j.1.2) * act (Eab i.1.1 i.1.2) ∈
        Submodule.span ℂ (Set.range (fun k : KI r s => units act k.1.1 k.1.2)) := by
    intro i j
    have hK : IsKC (Eab i.1.1 i.1.2 * Eab j.1.1 j.1.2 - Eab j.1.1 j.1.2 * Eab i.1.1 i.1.2 : Mat r s) := by
      intro a b hab
      rw [Matrix.sub_apply, kc_mul (pc_Eab i.2) (pc_Eab j.2) a b hab,
        kc_mul (pc_Eab j.2) (pc_Eab i.2) a b hab, sub_zero]
    rw [hL, ← kc_sum hK, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hc0' : ∑ k : KI r s, ρ k.1.1 k.1.2 * ρ (swK k).1.1 (swK k).1.2 = (c0 : ℂ) • 1 := by
    rw [← casK_eq_sum]; exact hc0
  have h5' : ∀ t ≤ c0 + ((r : ℝ) + s), ∀ x ∈ Submodule.span ℂ
      {y : M | ∃ (i : PIx r s) (v : V), y = act (Eab i.1.1 i.1.2) (ι v)},
      (∑ k : KI r s, units act k.1.1 k.1.2 * units act (swK k).1.1 (swK k).1.2) x = (t : ℂ) • x → x = 0 := by
    intro t ht x hx hxt
    refine h5 t ht x (Submodule.span_mono ?_ hx) (by rw [hcas]; exact hxt)
    rintro _ ⟨i, v, rfl⟩
    exact ⟨i.1.1, i.1.2, i.2, ι v, LinearMap.mem_range_self ι v, rfl⟩
  have hG : genG act (LinearMap.range ι) = sInf {N : Submodule ℂ M | LinearMap.range ι ≤ N ∧
      (∀ k : KI r s, ∀ x ∈ N, units act k.1.1 k.1.2 x ∈ N) ∧
      ∀ i : PIx r s, ∀ x ∈ N, act (Eab i.1.1 i.1.2) x ∈ N} := by
    simp only [genG]
    congr 1
    ext N
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hN, hW⟩
      exact ⟨hN, fun k x hx => hW _ x hx, fun i x hx => hW _ x hx⟩
    · rintro ⟨hN, hk, hp⟩
      refine ⟨hN, fun W x hx => ?_⟩
      have hE : ∀ a b, act (Eab a b) x ∈ N := by
        intro a b
        by_cases hab : sameBlock a b
        · exact hk ⟨(a, b), hab⟩ x hx
        · exact hp ⟨(a, b), hab⟩ x hx
      rw [Matrix.matrix_eq_sum_single W, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun b _ => ?_
      have : (Matrix.single a b (W a b) : Mat r s) = W a b • Eab a b := by simp [Eab]
      rw [this, map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ (hE a b)
  obtain ⟨k1, k2⟩ := cas_bound (K := KI r s) (I := PIx r s) swK (fun k => rfl)
    (fun k : KI r s => units act k.1.1 k.1.2) (fun i : PIx r s => act (Eab i.1.1 i.1.2)) adC
    ((r : ℝ) + s) c0 h1' h2' adC_sw adC_cas (fun k : KI r s => ρ k.1.1 k.1.2)
    (fun k u v => hadj k.1.1 k.1.2 k.2 u v) hc0' ι (fun k v => hι k.1.1 k.1.2 k.2 v) h5'
    (genG act (LinearMap.range ι)) hG
  refine ⟨fun x hx hx2 => k1 x hx (by rw [← hcas]; exact hx2), fun x hx => ?_⟩
  obtain ⟨F, hF, hxF, hFk⟩ := k2 x hx
  exact ⟨F, hF, hxF, fun a b hab y hy => hFk ⟨(a, b), hab⟩ y hy⟩
end PositivityTheory.KReal
