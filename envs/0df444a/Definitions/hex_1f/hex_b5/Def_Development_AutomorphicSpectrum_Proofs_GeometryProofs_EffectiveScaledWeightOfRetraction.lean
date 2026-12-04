-- Prove2me | Definitions.hex_1f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EffectiveScaledWeightOfRetraction
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_EffectiveScaledWeightOfRetraction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T14:18:49.302357+00:00
-- url     : https://prove2.me/theorems/1fb53080-dc5c-543e-abbf-786f58dcc329
-- title:
--   Effective Scaled Weight Of Retraction
-- statement:
--   Definitions and structural lemmas for Effective Scaled Weight Of Retraction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EffectiveScaledWeightOfRetraction.lean

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBirationalArithVarStatement
import Definitions.hex_03.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleOfSingleCoordBlockStatement
import Definitions.hex_fb.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SameOrbitOfProportionalCoordsStatement
import Definitions.hex_67.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicAtlasCoordCompatStatement
import Definitions.hex_62.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicConstantsInRangeStatement
import Definitions.hex_25.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPushAlongMapStatement
import Definitions.hex_67.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicInverseChartValueStatement
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_11.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_a
import Theorems.hex_e9.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_combLine_h
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_birational_7092d53bf062
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_77.hex_4f.Thm_P2M_UpperTheory_Reformulated_B_ValuationSubringDominantCoordinate_main__858607b9c790
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.RefRoot
section Step
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
theorem Iic_pred {N : ℕ} (i : Fin N) (hi : 0 < (i : ℕ)) :
    Finset.Iic i = insert i (Finset.Iic (⟨(i : ℕ) - 1, by omega⟩ : Fin N)) := by
  ext k
  simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
  omega
theorem Iic_zero {N : ℕ} (i : Fin N) (hi : (i : ℕ) = 0) : Finset.Iic i = {i} := by
  ext k
  simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
  omega
theorem not_mem_Iic_pred {N : ℕ} (i : Fin N) (hi : 0 < (i : ℕ)) :
    i ∉ Finset.Iic (⟨(i : ℕ) - 1, by omega⟩ : Fin N) := by
  simp only [Finset.mem_Iic, Fin.le_def]
  omega
theorem sum_Iic_step {N : ℕ} {M : Type} [AddCommGroup M] (f g : Fin N → M)
    (h0 : ∀ i : Fin N, (i : ℕ) = 0 → g i = - f i)
    (hs : ∀ (i : Fin N) (hi : 0 < (i : ℕ)), g i = f ⟨(i : ℕ) - 1, by omega⟩ - f i) :
    ∀ i : Fin N, ∑ k ∈ Finset.Iic i, g k = - f i := by
  intro i
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero => rw [Iic_zero _ rfl, Finset.sum_singleton]; exact h0 _ rfl
  | succ n ih =>
    have hi : 0 < ((⟨n + 1, hn⟩ : Fin N) : ℕ) := Nat.succ_pos n
    have h1 : g ⟨n + 1, hn⟩ = f ⟨n, by omega⟩ - f ⟨n + 1, hn⟩ := hs _ hi
    have h2 : ∑ k ∈ Finset.Iic (⟨(⟨n + 1, hn⟩ : Fin N) - 1, by simp; omega⟩ : Fin N), g k = - f ⟨n, by omega⟩ :=
      ih (by omega)
    rw [Iic_pred _ hi, Finset.sum_insert (not_mem_Iic_pred _ hi), h1, h2]
    abel
def prevLine {G : RefGeo Y} (A : G.An) (t : ℝ) (r : RootIx D) : HermLine G.J :=
  if h : (r.2 : ℕ) = 0 then Top.trivLine G.J
  else A.Re.line (some (r.1, ⟨(r.2 : ℕ) - 1, by have := r.2.2; omega⟩)) t
def stepLine {G : RefGeo Y} (A : G.An) (t : ℝ) (r : RootIx D) : HermLine G.J :=
  PB.combLine ![prevLine A t r, A.Re.line (some r) t] ![1, -1]
theorem stepLine_h {G : RefGeo Y} (A : G.An) (t : ℝ) (r : RootIx D) (z : (Σ k, G.J k) → ℂ) :
    (stepLine A t r).h z = (prevLine A t r).h z / (A.Re.line (some r) t).h z := by
  simp [stepLine, PB.combLine_h, Fin.prod_univ_two, div_eq_mul_inv]
theorem stepLine_a {G : RefGeo Y} (A : G.An) (t : ℝ) (r : RootIx D) :
    (stepLine A t r).a = G.xdeg r := by
  funext b
  obtain ⟨τ, i⟩ := r
  have hl : ∀ i' : Fin (D.p + D.q), (A.Re.line (some (τ, i')) t).a b = -∑ k ∈ Finset.Iic i', G.xdeg (τ, k) b := by
    intro i'
    rw [A.Re.line_deg, A.fund_deg]
    simp [Finset.sum_apply]
  simp only [stepLine, PB.combLine_a, Fin.sum_univ_two]
  by_cases h : (i : ℕ) = 0
  · simp only [prevLine, dif_pos h]
    simp [Top.trivLine, hl, Iic_zero i h]
  · have hi : 0 < (i : ℕ) := Nat.pos_of_ne_zero h
    simp only [prevLine, dif_neg h]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hl]
    rw [Iic_pred i hi, Finset.sum_insert (not_mem_Iic_pred i hi)]
    simp
theorem stepLine_smooth {G : RefGeo Y} (A : G.An) (t : ℝ) (r : RootIx D) : IsSmoothHerm (stepLine A t r) := by
  have hp : IsSmoothHerm (prevLine A t r) := by
    unfold prevLine
    split_ifs with h
    · exact contDiffOn_const
    · exact (A.conj _ t).1
  have hl := (A.conj (some r) t).1
  have e : (stepLine A t r).h = fun z => (prevLine A t r).h z / (A.Re.line (some r) t).h z :=
    funext (stepLine_h A t r)
  show ContDiffOn _ _ (stepLine A t r).h _
  rw [e]
  exact ContDiffOn.div hp hl fun z hz => ((A.Re.line (some r) t).pos z hz).ne'
theorem stepLine_conj {G : RefGeo Y} (A : G.An) (t : ℝ) (r : RootIx D) : IsConjInvariantH (stepLine A t r) := by
  have hp : IsConjInvariantH (prevLine A t r) := by
    unfold prevLine
    split_ifs with h
    · intro z; rfl
    · exact (A.conj _ t).2
  intro z
  rw [stepLine_h, stepLine_h, hp z, (A.conj (some r) t).2 z]
theorem log_line_eq {G : RefGeo Y} (A : G.An) (t : ℝ) (τ : CMType H) (i : Fin (D.p + D.q))
    (z : (Σ k, G.J k) → ℂ) (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    Real.log ((A.Re.line (some (τ, i)) t).h z) =
      -∑ k ∈ Finset.Iic i, Real.log ((stepLine A t (τ, k)).h z) := by
  have := sum_Iic_step (fun i' : Fin (D.p + D.q) => Real.log ((A.Re.line (some (τ, i')) t).h z))
    (fun k => Real.log ((stepLine A t (τ, k)).h z)) (fun k hk => by
      simp only [stepLine_h, prevLine, dif_pos hk, Top.trivLine]
      rw [Real.log_div one_ne_zero ((A.Re.line _ t).pos z hz).ne']
      simp) (fun k hk => by
      simp only [stepLine_h, prevLine, dif_neg hk.ne']
      rw [Real.log_div ((A.Re.line _ t).pos z hz).ne' ((A.Re.line _ t).pos z hz).ne']) i
  rw [this, neg_neg]
end Step
section Build
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
@[reducible] def refModel {G : RefGeo Y} (A : G.An) (hb : Birational G.y) (k : ℕ) (hk : 0 < k) (δ : ℕ) (hδ : 0 < δ) :
    Top.RootModel (CMType H) (D.p + D.q) where
  K := G.K
  «ι» := G.J
  Ω := G.Ω
  y := G.y
  arith := A.Re.arith
  birational := hb
  xdeg := G.xdeg
  x t r := stepLine A t r
  x_deg t r := stepLine_a A t r
  x_smooth t r := stepLine_smooth A t r
  x_conj t r := stepLine_conj A t r
  kA := k
  kA_pos := hk
  A := A.Re.ref none
  A_smooth := A.Re.ref_smooth none
  A_conj := fun z => by
    rw [A.none_h, A.none_h]
    simp only [RCLike.norm_conj]
  δ := δ
  δ_pos := hδ
@[reducible] def refFixed {G : RefGeo Y} (A : G.An) (Mf : LieModel Y.t.G (G.𝔐.ξ ≫ G.𝔐.f) G.𝔐.Li) (m : ℕ)
    (ix : Fin (m + 1) ≃ G.J G.k₀)
    (gen : Subfield.closure (Set.range fun ij : Fin (m + 1) × Fin (m + 1) =>
      G.y ⟨G.k₀, ix ij.1⟩ / G.y ⟨G.k₀, ix ij.2⟩) = ⊤)
    (pt : A.Sys.X → Fin (m + 1) → ℂ) (pt_ne : ∀ x, pt x ≠ 0) (pt_inj : ∀ x x' (a : ℂ), pt x = a • pt x' → x = x')
    (k q' : ℕ) (hq : 0 < q') (n : RootIx D → ℤ) (s : G.Ω) (hs : s ≠ 0) : FixedData Y A.Sys where
  Ωf := G.Ω
  ξf := G.𝔐.ξ ≫ G.𝔐.f
  Lif := G.𝔐.Li
  Mf := Mf
  bf := G.Fl.b
  m := m
  yf i := G.y ⟨G.k₀, ix i⟩
  generate := gen
  hf u := Real.sqrt (∑ i, ‖u i‖ ^ 2)
  kA := k
  pt := pt
  pt_ne := pt_ne
  pt_inj := pt_inj
  pos := A.pos
  ph_none := A.ph_none
  q' := q'
  q'_pos := hq
  n := n
  sE := s
  sE_ne := hs
theorem spMap_dualMap_id (R : Type) [CommRing R] : spMap (dualMap (RingHom.id R)) = 𝟙 _ := by
  have : dualMap (RingHom.id R) = RingHom.id _ := by
    ext a <;> simp [dualMap]
  rw [this]
  simp [spMap]
def refOrigin {G : RefGeo Y} (A : G.An) (hb : Birational G.y) (k : ℕ) (hk : 0 < k) (hδ : 0 < Module.finrank ℚ c.F * G.Fl.deg)
    (Mf : LieModel Y.t.G (G.𝔐.ξ ≫ G.𝔐.f) G.𝔐.Li)
    (hMf : ∀ e, (Mf.pt e).left = (G.𝔐.M.pt e).left ≫ G.𝔐.m.φ) (m : ℕ)
    (ix : Fin (m + 1) ≃ G.J G.k₀)
    (gen : Subfield.closure (Set.range fun ij : Fin (m + 1) × Fin (m + 1) =>
      G.y ⟨G.k₀, ix ij.1⟩ / G.y ⟨G.k₀, ix ij.2⟩) = ⊤)
    (pt : A.Sys.X → Fin (m + 1) → ℂ) (pt_ne : ∀ x, pt x ≠ 0) (pt_inj : ∀ x x' (a : ℂ), pt x = a • pt x' → x = x')
    (hpt : ∀ x, ∃ a : ℂ, (fun i => A.Re.R.lift x x ⟨G.k₀, ix i⟩) = a • pt (A.Re.π x))
    (q' : ℕ) (hq : 0 < q') (n : RootIx D → ℤ) (s : G.Ω) (hs : s ≠ 0)
    (hconst : ∀ a : G.Ω, IsAlgebraic ℤ a → a ∈ G.𝔐.cst.range) (heff : G.IsEff n q' s) :
    RootOrigin Y ∅ (refModel A hb k hk _ hδ) (refFixed A Mf m ix gen pt pt_ne pt_inj k q' hq n s hs) where
  𝔐 := G.𝔐
  Fl := G.Fl
  g := RingHom.id G.Ω
  g_over := by
    show G.𝔐.ξ ≫ G.𝔐.f = spMap (RingHom.id G.Ω) ≫ G.𝔐.ξ ≫ G.𝔐.f
    simp [spMap]
  g_flag s i := by
    show (G.𝔐.M.pt (G.Fl.b s i)).left ≫ G.𝔐.m.φ = spMap (dualMap (RingHom.id G.Ω)) ≫ (Mf.pt (G.Fl.b s i)).left
    rw [spMap_dualMap_id, hMf]
    exact (Category.id_comp _).symm
  g_deg := (Module.finrank_self G.Ω).trans G.deg_one.symm
  g_const a ha := hconst a ha
  δ_eq := rfl
  e := G.e
  lines := G.lines
  sing := A.sing
  sing_deg := A.sing_deg
  hodge := A.hodge
  k₀ := G.k₀
  ix := ix
  y_eq i := rfl
  kA_eq := rfl
  A_deg := A.none_deg
  A_h z hz := by
    show (A.Re.ref none).h z = Real.sqrt (∑ i, ‖z ⟨G.k₀, ix i⟩‖ ^ 2)
    rw [A.none_h]
    congr 1
    exact (Equiv.sum_comp ix fun i => ‖z ⟨G.k₀, i⟩‖ ^ 2).symm
  eff p hp i t hi ht := heff p hp (ix i) t
    ⟨hi.1, fun c' => by simpa using hi.2 (ix.symm c')⟩ ht
  Re := A.Re
  Re_deg := A.deg_one.trans G.deg_one.symm
  π_pt := hpt
  interior := A.interior
  fund_deg := A.fund_deg
  fund_sing := A.fund_sing
  fund_reg τ i t h0 h1 z hz := log_line_eq A t τ i z hz.1
  ref_none := ⟨rfl, fun _ _ => rfl⟩
end Build
section Gen
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [CharZero Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
def genCpt (ξ : Spec (CommRingCat.of Ω) ⟶ X) : Cpt ξ := ⟨genPt ξ, specializes_rfl⟩
end Gen
section Main
end Main
end GlobalTheory.CompanionTheory.Ar.RefRoot


