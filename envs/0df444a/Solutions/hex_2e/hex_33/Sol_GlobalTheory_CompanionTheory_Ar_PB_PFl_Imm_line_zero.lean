-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm.line_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:51:27.864341+00:00
-- url     : https://prove2.me/submissions/a492c53a-df39-498e-95ec-bbd04ad6be30

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpenStatement
import Definitions.hex_b8.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrabilityStatement
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntryStatement
import Definitions.hex_2b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJLowerUniSwapStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
import Definitions.hex_3a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartImmersion
import Theorems.hex_16.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Imm_pRead_none
import Theorems.hex_c3.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Imm_pRead_deriv
import Theorems.hex_9e.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Imm_pPhi_diff
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_30.hex_f0.Thm_GlobalTheory_T_frameData_local_integrability
import Theorems.hex_ce.hex_46.Thm_GlobalTheory_T_frameData_local_resolution_open
import Theorems.hex_33.hex_03.Thm_GlobalTheory_T_pMat_stepCols_entry
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
open GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
variable {M : FlagModel y Ψ N j} {n e : ℕ} {Rb : AnLogRes (mCoordIdeal M.x) ⊤ n} {keep : Ψ × Fin N → Prop}
  {κ : Kk → K} {v : (Σ k, ιk k) → (Σ k, ι k)} {F : FrameData ι Ψ N M.Ω M.blk} {kb : Fin Rb.A.n}
  {V : Set (Fin n → ℂ)} {bl : (Fin n → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ}
  {r : ((Σ k, baseIdx ι M.blk k) → ℂ) → Rb.X} {h : Ψ → Matrix (Fin N) (Fin N) ℂ}
  {ε : Fin n ⊕ PIdx j keep ≃ Fin e}
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
theorem _root_.solution (hc : IsPCtx M Rb keep κ v F kb V bl r h) {w : Fin e → ℂ} (hw : w ∈ pD ε V)
    (p : (k : Kk) → ιk k) (hp : ∀ k, pPhi M F keep v bl h ε w ⟨k, p k⟩ ≠ 0)
    {D : (Fin e → ℂ) →L[ℂ] (Σ k, ιk k) → ℂ}
    (hD : HasFDerivAt (fun w' => affCoord p (pPhi M F keep v bl h ε w')) D w)
    {u : Fin e → ℂ} (hu : D u = 0) (hb0 : pB ε u = 0) : u = 0 := by
  have hb : IsBaseChart M Rb F kb V bl := hc.2.2.2.1
  have hE := GlobalTheory.T.frameData_local_resolution_open K ι Φ y Ψ N j M n e Rb keep Kk ιk κ v F kb V bl r h ε hc
  have hR := GlobalTheory.T.frameData_local_integrability K ι Φ y Ψ N j M n e Rb keep Kk ιk κ v F kb V bl r h ε hc
  have hwB : ∀ s : ℂ, pB ε (w + s • u) = pB ε w := fun s => by
    funext i
    have : u (ε (Sum.inl i)) = 0 := congrFun hb0 i
    simp [pB, this]
  have hmem : ∀ s : ℂ, w + s • u ∈ pD ε V := fun s => by
    show pB ε (w + s • u) ∈ V
    rw [hwB]
    exact hw
  have hcurve : HasDerivAt (fun s : ℂ => w + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add w
  have h00 : w = (fun s : ℂ => w + s • u) 0 := by simp
  have hdZ : HasDerivAt (fun s : ℂ => affCoord p (pPhi M F keep v bl h ε (w + s • u))) 0 0 := by
    have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hD hcurve h00
    rw [hu] at this
    exact this
  have hcZ : ∀ q, ContinuousAt (fun s : ℂ => pPhi M F keep v bl h ε (w + s • u) q) 0 := fun q =>
    ContinuousAt.comp_of_eq (g := fun w' => pPhi M F keep v bl h ε w' q) (pPhi_diff hb hw q).continuousAt
      hcurve.continuousAt h00.symm
  have hZ0 : pPhi M F keep v bl h ε (w + (0 : ℂ) • u) = pPhi M F keep v bl h ε w := by simp
  have hp0 : ∀ k, pPhi M F keep v bl h ε (w + (0 : ℂ) • u) ⟨k, p k⟩ ≠ 0 := fun k => by
    rw [hZ0]
    exact hp k
  have hbase : ∀ s : ℂ, pBase M v (pPhi M F keep v bl h ε (w + s • u)) = bl (pB ε w) := fun s => by
    rw [(hE _ (hmem s)).2.1, hwB]
  have hlin : ∀ i, HasDerivAt (fun s : ℂ => w i + s * u i) (u i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (u i)).const_add (w i)
  have hcell : ∀ q : PIdx j keep, u (ε (Sum.inr q)) = 0 := fun q => by
    have hrel : ∀ s : ℂ, pRead M F keep (bl (pB ε w)) h (upV v (pPhi M F keep v bl h ε (w + s • u)))
        q.1.1.1 q.1.1.2.1 q.1.1.2.2 = w (ε (Sum.inr q)) + s * u (ε (Sum.inr q)) := fun s => by
      have := congrFun (hR _ (hmem s)).2 (ε (Sum.inr q))
      simp only [pRho, Equiv.symm_apply_apply] at this
      rw [hbase s] at this
      simpa using this
    have hS := GlobalTheory.T.pMat_stepCols_entry Ψ N j keep q M.j_le
    cases hk : M.blk (q.1.1.1, pStep j keep q.1.1.1 q.1.1.2.2) with
    | none =>
      have e0 := hrel 0
      have e1 := hrel 1
      rw [pRead_none M F keep _ h _ _ hk] at e0 e1
      simp only [zero_mul, add_zero, one_mul] at e0 e1
      rw [← e0, zero_add] at e1
      exact e1.symm
    | some k =>
      obtain ⟨k₂, rfl⟩ := (hc.2.1 k).2 (Or.inr ⟨_, hS.1, hk⟩)
      have h0 : twMinor M F (bl (pB ε w)) (pStep j keep q.1.1.1 q.1.1.2.2) (κ k₂) (h q.1.1.1)⁻¹
          (upV v (pPhi M F keep v bl h ε (w + (0 : ℂ) • u))) (stepCols N j (pStep j keep q.1.1.1 q.1.1.2.2)) ≠ 0 := by
        have := (hR w hw).1.2.2.2 _ _ hS.1 hk
        rw [(hE w hw).2.1] at this
        rw [hZ0]
        exact this
      have h1 := pRead_deriv M F keep (bl (pB ε w)) h hc.1
        (Z := fun s : ℂ => pPhi M F keep v bl h ε (w + s • u)) hdZ hcZ hp0 q.1.1.2.1 hk h0
      rw [funext hrel] at h1
      exact (hlin _).unique h1
  funext i
  obtain ⟨x, rfl⟩ := ε.surjective i
  rcases x with l | q
  · exact congrFun hb0 l
  · exact hcell q
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
