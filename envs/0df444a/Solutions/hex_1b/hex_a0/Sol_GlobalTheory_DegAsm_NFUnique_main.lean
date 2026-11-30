-- Prove2me | solution 1 for GlobalTheory.DegAsm.NFUnique.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:23:15.655056+00:00
-- url     : https://prove2.me/submissions/d62626a2-d468-4258-9b62-beecb7776fba

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_d9.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormUniqueUpToUnipotent
import Theorems.hex_06.hex_cf.Thm_GlobalTheory_DegAsm_NFUnique_Cmp_symm
import Theorems.hex_d3.hex_4b.Thm_GlobalTheory_DegAsm_NFUnique_exists_isometry
import Theorems.hex_81.hex_29.Thm_GlobalTheory_DegAsm_NFUnique_gram_eq
import Theorems.hex_83.hex_33.Thm_GlobalTheory_DegAsm_NFUnique_perp_transfer
import Theorems.hex_5f.hex_64.Thm_GlobalTheory_DegAsm_NFUnique_wt_e
import Theorems.hex_62.hex_e6.Thm_P2M_GlobalTheory_DegAsm_NFUnique_wt_e__17fb0a146c66
import Theorems.hex_10.hex_7b.Thm_GlobalTheory_DegAsm_NFUnique_wt_ist
import Theorems.hex_f9.hex_10.Thm_GlobalTheory_DegAsm_NFUnique_decomp
import Theorems.hex_87.hex_78.Thm_GlobalTheory_DegAsm_NFUnique_eq_top
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_00.hex_cc.Thm_Formalism_HermitianLatticeCounting_P_B_swap0
import Theorems.hex_66.hex_fe.Thm_Formalism_HermitianLatticeCounting_P_X_iso
import Theorems.hex_b8.hex_db.Thm_Formalism_HermitianLatticeCounting_P_Xa_le_X
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_74.hex_c3.Thm_Formalism_HermitianLatticeCounting_P_pairing_isotropicSpan_lastVector
import Theorems.hex_99.hex_51.Thm_Formalism_HermitianLatticeCounting_P_pairing_lastVector_lastVector
import Theorems.hex_de.hex_ce.Thm_Formalism_HermitianLatticeCounting_P_perp_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_79.hex_d9.Thm_GlobalTheory_DegAsm_AdaptInv_sameGr_symm
import Theorems.hex_43.hex_05.Thm_GlobalTheory_DegAsm_AdaptInv_x_eq
import Theorems.hex_87.hex_2c.Thm_GlobalTheory_DegCnt_NFGeom_e_eq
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
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open Formalism.HermitianLatticeCounting.P
open GlobalTheory GlobalTheory.DegAsm GlobalTheory.DegAsm.NFUnique
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
variable [NumberField K]
variable [FiniteDimensional K V]
namespace GlobalTheory.DegAsm.NFUnique
theorem _root_.solution (N₀ N₁ : NF H r) (h : SameGr N₀.F N₁.F) (hj : N₀.j = N₁.j) (hc : N₀.c = N₁.c) (hT : N₀.T = N₁.T)
    (hM : pairM N₀.F N₀.F' N₀.j = pairM N₁.F N₁.F' N₁.j) :
    ∃ s : V ≃ₗ[K] V, N₀.F.InN (s : V →ₗ[K] V) ∧ ∀ a, s (N₀.F.e a) = N₁.F.e a ∧ s (N₀.F'.e a) = N₁.F'.e a := by
  have hX : N₁.F.X = N₀.F.X := AdaptInv.x_eq h
  have ee := gram_eq (F := N₀.F) (G := N₁.F) (by rw [N₀.hT, N₁.hT, hT])
  have e'e' := gram_eq (F := N₀.F') (G := N₁.F') (by rw [N₀.hT', N₁.hT', hT])
  have ee' : ∀ a b, H.B (N₀.F.e a) (N₀.F'.e b) = H.B (N₁.F.e a) (N₁.F'.e b) := by
    intro a b
    by_cases hb : N₀.j ≤ b.val
    · rw [N₀.same b hb, N₁.same b (hj ▸ hb)]
      simp [ee, hc]
    by_cases ha : N₀.j ≤ a.val
    · rw [NFGeom.e_eq N₀ a ha, NFGeom.e_eq N₁ a (hj ▸ ha)]
      simp [e'e', hc]
    have := congrFun (congrFun hM a) b
    simpa [pairM, ← hj, not_le.1 ha, not_le.1 hb] using this
  have ei : ∀ a (b : Fin r), N₀.j ≤ b.val → H.B (N₀.F.e a) (N₀.ist b) = H.B (N₁.F.e a) (N₁.ist b) := by
    intro a b hb
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact (N₀.normalForm_dual_orthogonal_last b hb).trans (N₁.normalForm_dual_orthogonal_last b (hj ▸ hb)).symm
    · rw [N₀.ist_e a b hb, N₁.ist_e a b (hj ▸ hb)]
  have e'i : ∀ a (b : Fin r), N₀.j ≤ b.val → H.B (N₀.F'.e a) (N₀.ist b) = H.B (N₁.F'.e a) (N₁.ist b) := by
    intro a b hb
    by_cases ha : N₀.j ≤ a.val
    · rw [N₀.same a ha, N₁.same a (hj ▸ ha)]
      simp [ei a b hb, hc]
    have hl : a.val < r := lt_of_lt_of_le (not_le.1 ha) N₀.j_le
    exact (N₀.ist_e' ⟨a.val, hl⟩ b (not_le.1 ha) hb).trans
      (N₁.ist_e' ⟨a.val, hl⟩ b (hj ▸ not_le.1 ha) (hj ▸ hb)).symm
  have ww : ∀ p q : V × V, p.1 ∈ N₀.Wt → q.1 ∈ N₀.Wt → p.2 - p.1 ∈ N₀.F.X → q.2 - q.1 ∈ N₀.F.X → Cmp H p q := by
    intro p q hp hq hp' hq'
    have a1 := perp_X N₀.F (fun b => wt_e N₀ hq b.castSucc) _ hp'
    have a2 := B_swap0 H (perp_X N₀.F (fun b => wt_e N₀ hp b.castSucc) _ hq')
    have a3 := X_iso N₀.F hp' hq'
    simp only [map_sub, LinearMap.sub_apply] at a1 a2 a3
    unfold Cmp
    linear_combination -a1 - a2 - a3
  obtain ⟨s, hs, hS⟩ := exists_isometry (H := H)
    {p | (∃ a, p = (N₀.F.e a, N₁.F.e a)) ∨ (∃ a, p = (N₀.F'.e a, N₁.F'.e a)) ∨
      (∃ b : Fin r, N₀.j ≤ b.val ∧ p = (N₀.ist b, N₁.ist b)) ∨ (p.1 ∈ N₀.Wt ∧ p.2 ∈ N₁.Wt ∧ p.2 - p.1 ∈ N₀.F.X)}
    (by
      rintro p (⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨p0, p1, p2⟩) q (⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨q0, q1, q2⟩)
      · exact ee a b
      · exact ee' a b
      · exact ei a b hb
      · exact (wt_e N₀ q0 a).trans (wt_e N₁ q1 a).symm
      · exact Cmp.symm (ee' b a)
      · exact e'e' a b
      · exact e'i a b hb
      · exact (wt_e' N₀ q0 a).trans (wt_e' N₁ q1 a).symm
      · exact Cmp.symm (ei b a ha)
      · exact Cmp.symm (e'i b a ha)
      · exact (N₀.ist_iso a b ha hb).trans (N₁.ist_iso a b (hj ▸ ha) (hj ▸ hb)).symm
      · exact (wt_ist N₀ q0 a ha).trans (wt_ist N₁ q1 a (hj ▸ ha)).symm
      · exact Cmp.symm ((wt_e N₀ p0 b).trans (wt_e N₁ p1 b).symm)
      · exact Cmp.symm ((wt_e' N₀ p0 b).trans (wt_e' N₁ p1 b).symm)
      · exact Cmp.symm ((wt_ist N₀ p0 b hb).trans (wt_ist N₁ p1 b (hj ▸ hb)).symm)
      · exact ww p q p0 q0 p2 q2)
    (by
      refine eq_top N₀ _ (fun a => ⟨_, Submodule.subset_span (Or.inl ⟨a, rfl⟩), rfl⟩)
        (fun a => ⟨_, Submodule.subset_span (Or.inr (Or.inl ⟨a, rfl⟩)), rfl⟩)
        (fun b hb => ⟨_, Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨b, hb, rfl⟩))), rfl⟩) fun w hw => ?_
      obtain ⟨u, hu, hx⟩ := decomp N₁ (perp_transfer h (wt_e N₀ hw))
      exact ⟨(w, u), Submodule.subset_span (Or.inr (Or.inr (Or.inr ⟨hw, hu, hX ▸ hx⟩))), rfl⟩)
    (by
      refine eq_top N₁ _ (fun a => ⟨_, Submodule.subset_span (Or.inl ⟨a, rfl⟩), rfl⟩)
        (fun a => ⟨_, Submodule.subset_span (Or.inr (Or.inl ⟨a, rfl⟩)), rfl⟩)
        (fun b hb => ⟨_, Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨b, hj ▸ hb, rfl⟩))), rfl⟩) fun w hw => ?_
      obtain ⟨u, hu, hx⟩ := decomp N₀ (perp_transfer (AdaptInv.sameGr_symm h) (wt_e N₁ hw))
      exact ⟨(u, w), Submodule.subset_span (Or.inr (Or.inr (Or.inr ⟨hu, hw, by
        simpa using Submodule.neg_mem _ hx⟩))), rfl⟩)
  have se : ∀ a, s (N₀.F.e a) = N₁.F.e a := fun a => hS (_, _) (Or.inl ⟨a, rfl⟩)
  refine ⟨s, ⟨hs, s.bijective, fun a => ?_, fun y hy => ?_⟩,
    fun a => ⟨se a, hS (_, _) (Or.inr (Or.inl ⟨a, rfl⟩))⟩⟩
  · rw [LinearEquiv.coe_coe, se]
    exact h a.castSucc
  · let M : Submodule K V := N₀.F.X.comap ((s : V →ₗ[K] V) - LinearMap.id)
    have m1 : ∀ a, N₀.F.e a ∈ M := fun a => by
      change s (N₀.F.e a) - N₀.F.e a ∈ N₀.F.X
      rw [se]
      exact Xa_le_X _ _ (h a)
    have m2 : N₀.F.X ≤ M := Submodule.span_le.2 (by rintro _ ⟨b, -, rfl⟩; exact m1 _)
    have m3 : N₀.Wt ≤ M := fun w hw => by
      obtain ⟨u, hu, hx⟩ := decomp N₁ (perp_transfer h (wt_e N₀ hw))
      change s w - w ∈ N₀.F.X
      rw [show s w = u from hS (w, u) (Or.inr (Or.inr (Or.inr ⟨hw, hu, hX ▸ hx⟩))), ← hX]
      exact hx
    obtain ⟨u, hu, hx⟩ := decomp N₀ (w := y + star (H.B N₀.F.z y / N₀.F.T) • N₀.F.z) (fun a => by
      refine Fin.lastCases ?_ (fun a => ?_) a
      · have := N₀.F.hT
        change H.B N₀.F.z _ = 0
        simp only [map_add, LinearMap.map_smulₛₗ, starRingEnd_apply, star_star, smul_eq_mul, pairing_lastVector_lastVector]
        field_simp
        ring
      · simp [hy a, pairing_isotropicSpan_lastVector N₀.F (e_mem_X _ a)])
    have m4 : y ∈ M := by
      have := M.sub_mem (M.sub_mem (m3 hu) (m2 hx))
        (M.smul_mem (star (H.B N₀.F.z y / N₀.F.T)) (m1 (Fin.last r)))
      simpa [FlagD.z] using this
    exact m4
end GlobalTheory.DegAsm.NFUnique
