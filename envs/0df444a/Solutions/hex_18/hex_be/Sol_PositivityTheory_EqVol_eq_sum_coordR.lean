-- Prove2me | solution 1 for PositivityTheory.EqVol.eq_sum_coordR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:33:47.735807+00:00
-- url     : https://prove2.me/submissions/c5f66706-385a-4653-94af-57d3aac605e3

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Theorems.hex_ee.hex_ca.Thm_PositivityTheory_EqVol_coordR_add
import Theorems.hex_9b.hex_98.Thm_PositivityTheory_EqVol_coordR_zero
import Theorems.hex_68.hex_20.Thm_PositivityTheory_EqVol_coordR_tmul
import Theorems.hex_48.hex_0a.Thm_PositivityTheory_EqVol_pi_induction
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.conj_conj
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



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
variable (l : (Fin N → E) →ₗ[F] F) (R : Type) [CommRing R] [Algebra F R]
variable {R}
namespace PositivityTheory.EqVol
theorem _root_.solution {k : ℕ} {y : Fin k → Fin N → E} {l : Fin k → (Fin N → E) →ₗ[F] F}
    (h : ∀ x, x = ∑ j, l j x • y j) (z : Fin N → R ⊗[F] E) : z = ∑ j, fun i => coordR (l j) R z ⊗ₜ[F] y j i := by
  induction z using pi_induction with
  | h0 =>
    funext i
    simp [coordR_zero, Finset.sum_apply]
  | h1 a x =>
    funext i
    simp only [coordR_tmul, Finset.sum_apply, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    have hx := congrFun (h x) i
    simpa [Finset.sum_apply] using hx
  | h2 u v hu hv =>
    funext i
    have hu' := congrFun hu i
    have hv' := congrFun hv i
    simp only [Pi.add_apply, Finset.sum_apply, coordR_add, TensorProduct.add_tmul,
      Finset.sum_add_distrib] at hu' hv' ⊢
    rw [← hu', ← hv']
end PositivityTheory.EqVol
