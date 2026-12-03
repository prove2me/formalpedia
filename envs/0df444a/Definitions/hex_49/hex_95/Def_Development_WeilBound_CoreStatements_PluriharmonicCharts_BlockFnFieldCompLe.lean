-- Prove2me | Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T00:58:37.503153+00:00
-- url     : https://prove2.me/theorems/4995caa5-adde-5ad8-a3f1-605f3d5a0a3a
-- title:
--   Block Fn Field Comp Le
-- statement:
--   Definitions and structural lemmas for Block Fn Field Comp Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/BlockFnFieldCompLe.lean

import Mathlib
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
import Theorems.hex_a3.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_blk_stepOf
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_c5.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_mul
import Theorems.hex_6c.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_transv_block
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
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
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_cc.hex_8d.Thm_PositivityTheory_Xgp_W_Swp_alg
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph PositivityTheory.Xgp.c_algsq
noncomputable section
namespace PositivityTheory.Xgp.c_sqsys
section Mat
variable {R : Type} [CommRing R] {N j : ℕ}
theorem mul_transv_apply (A : Matrix (Fin N) (Fin N) R) (ca cb : Fin N) (t : R) (r c : Fin N) :
    (A * (1 + Matrix.single cb ca t)) r c = A r c + if c = ca then A r cb * t else 0 := by
  rw [mul_add, mul_one, Matrix.add_apply]
  congr 1
  split_ifs with h
  · subst h; exact Matrix.mul_single_apply_same _ _ _ _ _
  · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ h _
theorem lowerUni_mul_transv {A : Matrix (Fin N) (Fin N) R} (hA : IsLowerUni A) {ca cb : Fin N}
    (hc : (cb : ℕ) = ca + 1) (t : R) : IsLowerUni (A * (1 + Matrix.single cb ca t)) := by
  have hlt : ca < cb := by rw [Fin.lt_def]; omega
  refine ⟨fun r => ?_, fun r c h => ?_⟩
  · rw [mul_transv_apply, hA.1]
    split_ifs with e
    · rw [hA.2 r cb (e ▸ hlt)]; simp
    · simp
  · rw [mul_transv_apply, hA.2 r c h]
    split_ifs with e
    · rw [hA.2 r cb (h.trans (e ▸ hlt))]; simp
    · simp
end Mat
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
section Re
variable {L : Type} [Field L]
def ptOf (M : FlagModel y Ψ N j) (ψ : M.Ω →+* L) (G : Ψ → Matrix (Fin N) (Fin N) L) : (Σ k, ι k) → L := fun q =>
  if h : ∀ p, M.blk p ≠ some q.1 then ψ (M.x ⟨⟨q.1, h⟩, q.2⟩)
  else ∑ I, ψ (M.coef q I) * minorIJ (G (stepOf M q.1 h).1) I (stepCols N j (stepOf M q.1 h).2)
theorem ptOf_base (M : FlagModel y Ψ N j) (ψ : M.Ω →+* L) (G : Ψ → Matrix (Fin N) (Fin N) L)
    (q : Σ k, baseIdx ι M.blk k) : ptOf M ψ G ⟨q.1.1, q.2⟩ = ψ (M.x q) := dif_pos q.1.2
theorem ptOf_step (M : FlagModel y Ψ N j) (ψ : M.Ω →+* L) (G : Ψ → Matrix (Fin N) (Fin N) L)
    (p : Ψ × Fin N) (k : K) (hp : M.blk p = some k) (m : ι k) :
    ptOf M ψ G ⟨k, m⟩ = ∑ I, ψ (M.coef ⟨k, m⟩ I) * minorIJ (G p.1) I (stepCols N j p.2) := by
  have h : ¬ ∀ p, M.blk p ≠ some k := fun h => h p hp
  have e : stepOf M k h = p := M.blk_inj _ _ k (blk_stepOf M k h) hp
  show (if h : ∀ p, M.blk p ≠ some k then _ else _) = _
  rw [dif_neg h]
  simp only [e]
def IsGenLow {Ω : Type} [Field Ω] (ψ : Ω →+* L) (j : ℕ) (G : Ψ → Matrix (Fin N) (Fin N) L) : Prop :=
  (∀ τ, IsBlockDiag j (G τ) ∧ IsLowerUni (G τ)) ∧
    Function.Injective (eval₂Hom ψ fun q : LowIdx Ψ N j => G q.1.1 q.1.2.1 q.1.2.2)
def reModel (M : FlagModel y Ψ N j) (ψ : M.Ω →+* L) (G : Ψ → Matrix (Fin N) (Fin N) L) (hG : IsGenLow ψ j G) :
    FlagModel (ptOf M ψ G) Ψ N j where
  j_le := M.j_le
  Ω := M.Ω
  alg := ψ.toAlgebra
  blk := M.blk
  blk_none := M.blk_none
  blk_inj := M.blk_inj
  x := M.x
  x_ne := M.x_ne
  y_base q := ptOf_base M ψ G q
  g := G
  g_block τ := (hG.1 τ).1
  g_indep := by
    letI := ψ.toAlgebra
    exact IsGenericFlag.of_lowerUni (fun τ => (hG.1 τ).2) hG.2
  coef := M.coef
  y_step := ptOf_step M ψ G
  b := M.b
  lam := M.lam
  frames := M.frames
variable {Ω : Type} [Field Ω] {ψ : Ω →+* L} {G : Ψ → Matrix (Fin N) (Fin N) L}
def flag₀ (G : Ψ → Matrix (Fin N) (Fin N) L) : Ψ → Matrix (Fin N) (Fin N) (RatFunc L) :=
  fun τ => (G τ).map (algebraMap L (RatFunc L))
def flag₁ (G : Ψ → Matrix (Fin N) (Fin N) L) (τ : Ψ) (ca cb : Fin N) : Ψ → Matrix (Fin N) (Fin N) (RatFunc L) :=
  Function.update (flag₀ G) τ (flag₀ G τ * (1 + Matrix.single cb ca RatFunc.X))
theorem IsGenLow.flag₀ (h : IsGenLow ψ j G) : IsGenLow ((algebraMap L (RatFunc L)).comp ψ) j (flag₀ G) := by
  refine ⟨fun τ => ⟨(h.1 τ).1.map _, (h.1 τ).2.map _⟩, ?_⟩
  have e : (eval₂Hom ((algebraMap L (RatFunc L)).comp ψ) fun q : LowIdx Ψ N j =>
      c_sqsys.flag₀ G q.1.1 q.1.2.1 q.1.2.2) =
      (algebraMap L (RatFunc L)).comp (eval₂Hom ψ fun q : LowIdx Ψ N j => G q.1.1 q.1.2.1 q.1.2.2) :=
    MvPolynomial.ringHom_ext (fun a => by simp) fun q => by simp [c_sqsys.flag₀]
  rw [e]
  exact (algebraMap L (RatFunc L)).injective.comp h.2
theorem IsGenLow.flag₁ (h : IsGenLow ψ j G) (τ : Ψ) {ca cb : Fin N} (hc : (cb : ℕ) = ca + 1)
    (hS : ((ca : ℕ) < N - j ↔ (cb : ℕ) < N - j)) :
    IsGenLow ((algebraMap L (RatFunc L)).comp ψ) j (flag₁ G τ ca cb) := by
  refine ⟨fun τ' => ?_, ?_⟩
  · by_cases e : τ' = τ
    · subst e
      rw [c_sqsys.flag₁, Function.update_self]
      exact ⟨(h.flag₀.1 τ').1.mul (Pts.transv_block hS _), lowerUni_mul_transv (h.flag₀.1 τ').2 hc _⟩
    · rw [c_sqsys.flag₁, Function.update_of_ne e]
      exact h.flag₀.1 τ'
  · let P : LowIdx Ψ N j → Polynomial L := fun q => Polynomial.C (G q.1.1 q.1.2.1 q.1.2.2) +
      if q.1.1 = τ ∧ q.1.2.2 = ca then Polynomial.C (G q.1.1 q.1.2.1 cb) * Polynomial.X else 0
    have e : (eval₂Hom ((algebraMap L (RatFunc L)).comp ψ) fun q : LowIdx Ψ N j =>
        c_sqsys.flag₁ G τ ca cb q.1.1 q.1.2.1 q.1.2.2) =
        (algebraMap (Polynomial L) (RatFunc L)).comp (eval₂Hom (Polynomial.C.comp ψ) P) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) fun q => ?_
      simp only [eval₂Hom_X', RingHom.comp_apply, P, c_sqsys.flag₁]
      by_cases e : q.1.1 = τ
      · rw [e, Function.update_self, mul_transv_apply]
        by_cases e' : q.1.2.2 = ca <;> simp [e', c_sqsys.flag₀]
      · rw [Function.update_of_ne e]
        simp [e, c_sqsys.flag₀]
    have e2 : (Polynomial.evalRingHom 0).comp (eval₂Hom (Polynomial.C.comp ψ) P) =
        eval₂Hom ψ fun q : LowIdx Ψ N j => G q.1.1 q.1.2.1 q.1.2.2 := by
      refine MvPolynomial.ringHom_ext (fun a => by simp) fun q => ?_
      simp only [eval₂Hom_X', RingHom.comp_apply, P]
      split_ifs <;> simp
    rw [e]
    refine (IsFractionRing.injective (Polynomial L) (RatFunc L)).comp ?_
    have := h.2
    rw [← e2] at this
    exact Function.Injective.of_comp this
end Re
section Gen
variable {M : FlagModel y Ψ N j} {τ : Ψ} {a b : Fin N} {k₀ : K} {ca cb : Fin N}
end Gen
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
def reCover {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} (Cv : FlagCover M' M) {L : Type} [Field L]
    (ψ : M'.Ω →+* L) (G : Ψ → Matrix (Fin N) (Fin N) L) (hG : IsGenLow ψ j G) : FlagCover (reModel M' ψ G hG) M where
  κ := Cv.κ
  v := Cv.v
  block := Cv.block
  φ := Cv.φ
  x_eq := Cv.x_eq
  deg_pos := Cv.deg_pos
  agree := Cv.agree
end PositivityTheory.Xgp.c_sqsys


