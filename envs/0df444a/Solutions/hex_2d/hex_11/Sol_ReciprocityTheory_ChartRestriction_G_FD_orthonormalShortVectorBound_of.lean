-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.orthonormalShortVectorBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:47.508262+00:00
-- url     : https://prove2.me/submissions/1debe571-0580-433e-a331-272a18f31eb0

import Definitions.hex_40.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ReducedLatticeShortBound
import Definitions.hex_80.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_GramSchmidtEigenframe
import Definitions.hex_41.hex_40.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnitaryFixingIsotropicPlane
import Definitions.hex_50.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnitaryComplementMoveOfIsotropic
import Definitions.hex_a2.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FinrankEqTwoMulHalfDegree
import Definitions.hex_33.hex_df.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalShortVectorBoundOf
import Theorems.hex_49.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_eigenspan_perp_isotropic
import Theorems.hex_e3.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_FD_epsilonZero_pos_le_one
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_b8.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_FD_emb_herm
import Theorems.hex_bd.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_exists_perp_hermitian_reduction
import Theorems.hex_73.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_FD_exists_unitary_basis_same_flag
import Theorems.hex_f0.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_gramSchmidt_eigenframe
import Theorems.hex_ef.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_FD_reducedLattice_short_bound
import Theorems.hex_1a.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_unitaryComplementMove
import Theorems.hex_db.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_FD_unitary_fixing_isotropic_plane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex Matrix
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.FD
theorem _root_.solution (hD4 : ShortVectorBound (E := E)) (hD5 : CoveringRadiusStatement) : OrthonormalShortVectorBound (E := E) := by
  intro r X la P ξ ν c1 w z0 hH x0 hx0 hortho hflag
  have hξ : X.IsIso ξ := hH.2.2.1
  have hc1 : 0 < c1 := hH.2.2.2.1
  have hw1 : 1 ≤ w := hH.2.2.2.2.2.2.1
  have hz : z0 ∈ X.dom := hH.2.2.2.2.2.2.2.2.2.1.1
  obtain ⟨hep, hep1⟩ := epsilonZero_pos_le_one X c1 w hc1 hw1
  have hrh : 0 < d6rh c1 w := by unfold d6rh; positivity
  have hrh1 : d6rh c1 w ≤ 1 := by
    unfold d6rh
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hD4' := hD4 r X la P ξ ν c1 w z0 hH
  obtain ⟨f, hf⟩ := exists_unitary_basis_same_flag r X ξ z0 x0 hξ hz hx0 hortho hflag
  obtain ⟨β, S, LB, Q, hβ, hβind, hβspan, hS, hLB, hLat, hSD, hQ, hSQ, hQf⟩ := exists_perp_hermitian_reduction r X ξ z0 f hξ hz hf
  obtain ⟨lam, hl1, hl2, hl3, hl4, hl5, hl6, hYind, hYU, hYorth, hYpos, hYneg, hYgraph⟩ :=
    reducedLattice_short_bound hD5 r X ξ z0 f β S LB Q _ _ hξ hz hf hβ hβind hβspan hS hLB hLat hSD hQ hSQ hQf hep hep1 hrh
      hrh1 hD4'
  obtain ⟨h1, hU, hI, hUz, hmap, hpre⟩ := gramSchmidt_eigenframe r X ξ z0 f (fun τ j => X.ucomp z0 ξ (X.embV (lam j)) τ) hξ hz hf
    hYind hYU hYorth hYpos hYneg
  obtain ⟨Z1, hfl, hZ⟩ := unitary_fixing_isotropic_plane r X ξ z0 x0 f h1 (d6rh c1 w / 120) hξ hz hx0 hortho hflag hf (by positivity) hU hI
    hUz (fun τ v hv c hc => hYgraph τ c (hc ▸ hmap τ v hv))
  obtain ⟨hdom1, haproj, -, hJ⟩ := unitaryComplementMove r X.toData ξ hξ z0 hz h1 hU hI hUz

  have hJsplit : ∀ j : Fin (r - 2),
      X.Jz (X.lmulC h1 z0) (X.ucomp (X.lmulC h1 z0) ξ (X.embV (lam j))) =
        (if (j : ℕ) < X.p0 - 1 then I else -I) • X.ucomp (X.lmulC h1 z0) ξ (X.embV (lam j)) := by
    intro j
    choose u hu hhu using hpre
    have hmem : ∀ τ, X.toData.Jt z0 τ (u τ j) = (if (j : ℕ) < X.p0 - 1 then I else -I) • u τ j ∧
        hermC τ.1 X.Gm (u τ j) (Data.emb τ.1 ξ) = 0 ∧
        hermC τ.1 X.Gm (X.toData.Jt z0 τ (u τ j)) (Data.emb τ.1 ξ) = 0 := by
      intro τ
      have := X.toData.eigenspan_perp_isotropic hf τ _ (if (j : ℕ) < X.p0 - 1 then I else -I) (fun k hk => by
        simp only [Set.mem_setOf_eq] at hk
        by_cases hj : (j : ℕ) < X.p0 - 1
        · rw [if_pos (hk.2 hj), if_pos hj]
        · rw [if_neg (fun h => hj (hk.1 h)), if_neg hj]) (u τ j) (hu τ j)
      exact ⟨this.2.2, this.1, this.2.1⟩
    have huU : (fun τ => u τ j) ∈ X.Uz z0 ξ := ⟨fun τ => (hmem τ).2.1, fun τ => (hmem τ).2.2⟩
    have hIp : X.embV (lam j) ∈ X.Iperp ξ := fun τ => by
      rw [Data.embV, ← emb_herm, (hl1 j).2, map_zero]
    have hY : X.ucomp (X.lmulC h1 z0) ξ (X.embV (lam j)) = X.applyV h1 (fun τ => u τ j) := by
      funext τ
      show (X.embV (lam j) - X.aproj (X.lmulC h1 z0) ξ (X.embV (lam j))) τ = (h1 τ) *ᵥ (u τ j)
      rw [haproj _ hIp, hhu τ j]
      rfl
    rw [hY, hJ _ huU]
    funext τ
    simp only [Data.applyV, Data.Jz, Pi.smul_apply]
    have h2 := (hmem τ).1
    simp only [Data.Jt] at h2
    rw [h2, Matrix.mulVec_smul]
  refine ⟨lam, h1, Z1, hU, hI, hUz, ⟨hl1, hl2, hl3, fun j hj => ⟨hl4 j hj, ?_⟩, fun j hj => ⟨hl5 j hj, ?_⟩, hl6⟩,
    hfl, ?_⟩
  · rw [hJsplit j, if_pos hj]
  · rw [hJsplit j, if_neg (by omega), neg_smul]
  · have : d6rh c1 w / 120 ≤ d6rh c1 w / 100 := by
      apply div_le_div_of_nonneg_left hrh.le (by norm_num) (by norm_num)
    linarith
end ReciprocityTheory.ChartRestriction.G.FD
