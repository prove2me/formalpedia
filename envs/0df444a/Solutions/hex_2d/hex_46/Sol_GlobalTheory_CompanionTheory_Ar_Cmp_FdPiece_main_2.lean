-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:50:13.095974+00:00
-- url     : https://prove2.me/submissions/d02f2f90-b8c8-4b77-90a9-3743f331c981

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_de.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagDomainCellCoordinatesStatement
import Definitions.hex_82.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityPropertiesStatement
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_51.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfF
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_b9.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving
import Theorems.hex_a4.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FdPiece_bad_null
import Theorems.hex_d2.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FdPiece_exists_cells
import Theorems.hex_53.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FdPiece_isNull_image
import Theorems.hex_27.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FdPiece_cc_preserving
import Theorems.hex_fe.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FdPiece_cc_injective
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_FdPiece_cc_surjective
import Theorems.hex_d0.hex_aa.Thm_GlobalTheory_T_analytic_system_regularity_properties
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_T_flag_domain_cell_coordinates
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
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
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
open MeasureTheory Filter Topology Matrix NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N j e n : ℕ) (Ψ : Type) [Fintype Ψ] (S : AnSys e (Ψ × Fin N)) (X : Fin n → Data E N) (x0 : ∀ k, Frame (X k).Ψ N) (FF : ∀ k, Set (ReciprocityTheory.L2DbarEstimates.V (nd (X k)))) (lab : ∀ k, Ψ ≃ (X k).Ψ) (q : LowEnt Ψ N ≃ Fin e) (pr : ∀ k, Frame (X k).Ψ N → S.X), j ≤ N → (∀ k, (X k).p0 = N - j ∧ IsOrth (X k) (x0 k) ∧ IsFundSet (X k) (x0 k) (FF k)) → (∀ y : S.X, y ∈ S.open' ↔ ∃ k, ∃ x ∈ (X k).dom, pr k x = y) → (∀ k k', ∀ x ∈ (X k).dom, ∀ x' ∈ (X k').dom, pr k x = pr k' x' → k = k') → (∀ k (x x' : (X k).dom), pr k x.1 = pr k x'.1 ↔ ReciprocityTheory.ChartRestriction.G.AR.Inst.Rel (X k) x x') → (∀ k (x : Frame (X k).Ψ N), IsOrth (X k) x → ∀ z ∈ cellDom j q, (∃ W, z ∈ W ∧ W ⊆ cellDom j q ∧ IsParam S.A W fun z' => pr k (cpt (X k) x (WithLp.toLp 2 fun i => z' (q ((Equiv.prodCongr (lab k) (Equiv.refl _)).symm ((Fintype.equivFin (Ent (X k))).symm i))) : ReciprocityTheory.L2DbarEstimates.V (nd (X k))))) ∧ ∀ p : Ψ × Fin N, ∃ G : (Fin e → ℂ) → ℂ, AnalyticAt ℂ G z ∧ ∀ᶠ z' in 𝓝 z, (S.potH p).φ (pr k (cpt (X k) x (WithLp.toLp 2 fun i => z (q ((Equiv.prodCongr (lab k) (Equiv.refl _)).symm ((Fintype.equivFin (Ent (X k))).symm i))) : ReciprocityTheory.L2DbarEstimates.V (nd (X k))))) (pr k (cpt (X k) x (WithLp.toLp 2 fun i => z' (q ((Equiv.prodCongr (lab k) (Equiv.refl _)).symm ((Fintype.equivFin (Ent (X k))).symm i))) : ReciprocityTheory.L2DbarEstimates.V (nd (X k))))) = stepPot N j p.2 (lowMat q z' p.1) + (G z').re) → ∃ U : PieceUnif S j n, ∀ k, U.vol k = muF (X k) (x0 k) (FF k) := by
  intro E _ _ _ N j e n Ψ _ S X x0 FF lab q pr hj hX hcov hdisj hrel hloc
  have hbr : ∀ k (x : Frame (X k).Ψ N), IsOrth (X k) x →
      (∀ z : Fin e → ℂ, z ∈ cellDom j q ↔ cc (X k) (lab k) q z ∈ OmF (X k) x) ∧
      ∀ F : Set (ReciprocityTheory.L2DbarEstimates.V (nd (X k))), MeasurableSet F → F ⊆ OmF (X k) x →
        muF (X k) x F = cellVol j q (cc (X k) (lab k) q ⁻¹' F) := fun k x hx =>
    GlobalTheory.T.flag_domain_cell_coordinates E N j e (X k) x Ψ (lab k) q hx hj (hX k).1
  have hrelcpt : ∀ k {y y' : Frame (X k).Ψ N}, y ∈ (X k).dom → y' ∈ (X k).dom →
      ∀ γ ∈ (X k).Γ, ∀ b ∈ Bor (X k).Ψ N, y' = lact γ (rmul y b) → pr k y = pr k y' :=
    fun k y y' hy hy' γ hγ b hb h => (hrel k ⟨y, hy⟩ ⟨y', hy'⟩).2 ⟨γ, hγ, b, hb, h⟩
  have hopen := (GlobalTheory.T.analytic_system_regularity_properties e (Ψ × Fin N) S).2.1
  have hcells := fun k => exists_cells (X k)
  choose C hCc hCo hCcov using hcells
  have hnull : ∀ k, ∀ x ∈ C k, IsNull S.A ((fun z => pr k (cpt (X k) x (cc (X k) (lab k) q z))) ''
      (cc (X k) (lab k) q ⁻¹' {w | w ∈ OmF (X k) x ∧ ∀ z' ∈ FF k, ∀ γ ∈ (X k).Γ, ∀ b ∈ Bor (X k).Ψ N,
        cpt (X k) x w ≠ lact γ (rmul (cpt (X k) (x0 k) z') b)})) := by
    intro k x hx
    have ho := hCo k x hx
    refine isNull_image S.A (D := cellDom j q) (fun z hz => (hloc k x ho z hz).1)
      (fun z hz => ((hbr k x ho).1 z).2 hz.1) ?_
    exact (cc_preserving (X k) (lab k) q).quasiMeasurePreserving.preimage_null
      (bad_null (X k) (hX k).2.1 ho (hX k).2.2)
  refine ⟨{ q := fun _ => q
            π := fun k z => pr k (cpt (X k) (x0 k) (cc (X k) (lab k) q z))
            FF := fun k => cc (X k) (lab k) q ⁻¹' FF k
            mem_open := ?_, param := ?_, pot := ?_, meas := ?_, sub := ?_, inj := ?_, disj := ?_, cover := ?_ }, ?_⟩
  · intro k z hz
    exact (hcov _).2 ⟨k, _, ((hbr k _ (hX k).2.1).1 z).1 hz, rfl⟩
  · intro k z hz
    exact (hloc k _ (hX k).2.1 z hz).1
  · intro k z hz p
    exact (hloc k _ (hX k).2.1 z hz).2 p
  · intro k
    exact (cc_preserving (X k) (lab k) q).measurable (hX k).2.2.1
  · intro k z hz
    exact ((hbr k _ (hX k).2.1).1 z).2 ((hX k).2.2.2.1 hz)
  · intro k z hz z' hz' h
    have hO := (hX k).2.2.2.1
    obtain ⟨γ, hγ, b, hb, e'⟩ := (hrel k ⟨_, hO hz⟩ ⟨_, hO hz'⟩).1 h
    exact cc_injective (X k) (lab k) q ((hX k).2.2.2.2.1 _ hz _ hz' γ hγ b hb e')
  · intro k k' hk
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e'⟩
    exact hk (hdisj k' k _ ((hX k').2.2.2.1 hz') _ ((hX k).2.2.2.1 hz) e').symm
  · have hsub : (⋃ k, (fun z => pr k (cpt (X k) (x0 k) (cc (X k) (lab k) q z))) '' (cc (X k) (lab k) q ⁻¹' FF k))ᶜ ⊆
        S.open'ᶜ ∪ ⋃ k, ⋃ x ∈ C k, (fun z => pr k (cpt (X k) x (cc (X k) (lab k) q z))) ''
          (cc (X k) (lab k) q ⁻¹' {w | w ∈ OmF (X k) x ∧ ∀ z' ∈ FF k, ∀ γ ∈ (X k).Γ, ∀ b ∈ Bor (X k).Ψ N,
            cpt (X k) x w ≠ lact γ (rmul (cpt (X k) (x0 k) z') b)}) := by
      intro y hy
      by_cases hyo : y ∈ S.open'
      swap
      · exact Or.inl hyo
      refine Or.inr ?_
      obtain ⟨k, x', hx', rfl⟩ := (hcov y).1 hyo
      obtain ⟨x, hxC, w, hw, b, hb, e'⟩ := hCcov k x' hx'
      have h1 : pr k (cpt (X k) x w) = pr k x' :=
        hrelcpt k hw hx' 1 (X k).Γ.one_mem b hb (by rw [FundSetPf.lact_one]; exact e')
      obtain ⟨u, rfl⟩ := cc_surjective (X k) (lab k) q w
      refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨x, hxC, u, ⟨hw, ?_⟩, h1⟩⟩
      intro z' hz' γ hγ b' hb' e2
      obtain ⟨u', rfl⟩ := cc_surjective (X k) (lab k) q z'
      refine hy (Set.mem_iUnion.2 ⟨k, u', hz', ?_⟩)
      exact (hrelcpt k ((hX k).2.2.2.1 hz') hw γ hγ b' hb' e2).trans h1
    intro a
    refine measure_mono_null (Set.inter_subset_inter_right _ (Set.preimage_mono hsub)) ?_
    rw [Set.preimage_union, Set.inter_union_distrib_left]
    refine measure_union_null (hopen a) ?_
    simp only [Set.preimage_iUnion, Set.inter_iUnion]
    exact measure_iUnion_null fun k => (measure_biUnion_null_iff (hCc k)).2 fun x hx => hnull k x hx a
  · intro k
    exact ((hbr k _ (hX k).2.1).2 _ (hX k).2.2.1 (hX k).2.2.2.1).symm
end GlobalTheory.CompanionTheory.Ar.Cmp.FdPiece
