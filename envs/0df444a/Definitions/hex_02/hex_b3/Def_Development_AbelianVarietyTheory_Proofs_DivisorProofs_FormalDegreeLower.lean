-- Prove2me | Definitions.hex_02.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:16:52.060088+00:00
-- url     : https://prove2.me/theorems/02b370e6-a823-450e-9ed4-c72416e241dd
-- title:
--   Formal Degree Lower
-- statement:
--   Definitions and structural lemmas for Formal Degree Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalDegreeLower.lean

import Mathlib
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_ae.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BottomMinor
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_d1.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_EulerProductSatake
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory NumberField IsDedekindDomain
open Formalism.MainNotions.SchurIrreducible (IrrGK)
open GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts (delta wtK wtExt wtH IsLowestType IsKIntw)
open GlobalTheory.IndefiniteRowSideFullHecke.EulerProductLocalFactors (Place eulerProd dPart quadSign SatakeBound)
open scoped TensorProduct
namespace GlobalTheory.BlockSizes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def coverMap {p q : ℕ} (T : GrpData p q) (x : T.G) : UpqT p q := (⟨T.cov x, T.cov_mem x⟩ : Formalism.UG.Upq p q)
def IsStdHaar {p q : ℕ} (T : GrpData p q) : Prop :=
  Formalism.IndefR.Lev.IsMinf (Measure.map (coverMap T) T.haar)
def degOf {p q : ℕ} (ap : Fin p → ℕ) (am : Fin q → ℕ) : ℕ := ∑ i, ap i + ∑ i, am i
def IsRealFactor {p q n : ℕ} (hn : p + q < n) (ap : Fin p → ℕ) (am : Fin q → ℕ) (z : ℝ) : Prop :=
  ∃ (T0 : GrpData (p * n + q * 0) (p * 0 + q * n)) (T1 : GrpData p q) (T2 : GrpData n 0) (F : FockData T0 T1 T2)
    (D : DSRep T1) (W : Submodule ℂ D.HK.V) (M : GKMod n 0) (e0 : W) (v0 : M.V)
    (io : W ⊗[ℂ] M.V →ₗ[ℂ] Pol p q n 0),
    IsStdHaar T1 ∧ IsLowestType D.HK (wtK n ap am) W ∧ (e0 : D.HK.V) ∈ wtSub D.HK.act (wtExt n ap am) ∧
    IrrGK M ∧ IsHW M.act (wtH n ap am) v0 ∧ IsKIntw F D.HK W M io ∧ io (e0 ⊗ₜ v0) = delta hn ap am ∧
    z = ‖F.ι (delta hn ap am)‖ ^ 2 * Module.finrank ℂ M.V * Module.finrank ℂ W / D.fdeg
def FormalDegreeUpper : Prop :=
  ∀ (p q n : ℕ), 1 ≤ p + q → p + q < n → ∀ (ap : Fin p → ℕ) (am : Fin q → ℕ), Antitone ap → Antitone am →
    (∀ i, 1 ≤ ap i) → (∀ i, 1 ≤ am i) → ∀ (T : GrpData p q) (D : DSRep T) (W : Submodule ℂ D.HK.V),
    IsStdHaar T → IsLowestType D.HK (wtK n ap am) W →
    Real.log D.fdeg ≤ 2 + ((p + q : ℕ) : ℝ) ^ 2 *
      Real.log (2 * Real.sqrt 2 * ((p + q : ℕ) : ℝ) ^ 2 * n * ((degOf ap am : ℝ) + 2))
def FormalDegreeLower : Prop :=
  ∀ (p q n : ℕ), 1 ≤ p + q → p + q < n → ∀ (ap : Fin p → ℕ) (am : Fin q → ℕ), Antitone ap → Antitone am →
    (∀ i, 1 ≤ ap i) → (∀ i, 1 ≤ am i) → ∀ (T : GrpData p q) (D : DSRep T) (W : Submodule ℂ D.HK.V),
    IsStdHaar T → IsLowestType D.HK (wtK n ap am) W →
    -Real.log D.fdeg ≤ 3 * ((p + q : ℕ) : ℝ) ^ 2 * Real.log (((p + q : ℕ) : ℝ) + 2)
def rowsP (D : D7) (j : ℕ) (τ : D.what₂.Tau) (i : Fin (D.R.sigW j).1) : ℕ := ⌊DV.aPlusQ D j τ i⌋₊
def rowsM (D : D7) (j : ℕ) (τ : D.what₂.Tau) (i : Fin (D.R.sigW j).2) : ℕ :=
  ⌊DV.aMinusQ D j τ ((D.R.sigW j).2 - 1 - i)⌋₊
theorem sig_add (R : Ranks) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) : (R.sigW j).1 + (R.sigW j).2 = R.r := by
  have := R.m_add_three_le_k
  simp only [Ranks.sigW, Ranks.r]
  omega
theorem sig_lt (R : Ranks) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R.m) : (R.sigW j).1 + (R.sigW j).2 < R.nV := by
  have := R.rank_add_five_le
  rw [sig_add R h1 h2]
  simp only [Ranks.nV]
  omega
def ConjStable {K : Type} [Field K] [NumberField K] {r : ℕ} (T : Set (Place K)) (x : Place K → Fin r → ℂ) : Prop :=
  ∃ e : Equiv.Perm {w : Place K // w ∉ T}, ∀ w, ∃ s : Equiv.Perm (Fin r),
    ∀ i, x (e w).1 (s i) = starRingEnd ℂ (x w.1 i)
variable {D : D7} (X : Formalism.MainNotions.InnerProductFormulaField.Loc D)
def TieL : Prop :=
  ∀ (μ : D.what₂.Tup) (j : ℕ), 1 ≤ j → j ≤ D.R.m → ∀ π, ∃ (T : Set (Place D.host.E)) (x : Place D.host.E → Fin D.R.r → ℂ),
    SatakeBound T D.R.r ((1 + (D.R.t : ℝ)) / 2) x ∧ ConjStable T x ∧ X.LsS μ j π = eulerProd T Finset.univ x
def TieD : Prop := X.dFin D.R.r = dPart (F := D.host.F) ∅ (quadSign D.host.E) D.R.r D.R.t
def TieReal : Prop :=
  ∀ (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m), ∃ z : D.what₂.Tau → ℝ,
    (∀ τ, IsRealFactor (sig_lt D.R h1 h2) (rowsP D j τ) (rowsM D j τ) (z τ)) ∧ X.ZSbR j = ∏ τ, z τ
def TieMass : Prop :=
  ∀ j, 1 ≤ j → j ≤ D.R.m → X.cSb j = 1 ∧ X.massSb j = Formalism.HermitianLatticesTheory.mass (D.sp.V j).hT (D.sp.V j).L0
def Ties : Prop := TieL X ∧ TieD X ∧ TieReal X ∧ TieMass X
def WindowsLe (L : SizeData₂ D) : Prop := L.etaSz ≤ L.sc.b ∧ L.Sc ≤ L.sc.b
end GlobalTheory.BlockSizes
end


