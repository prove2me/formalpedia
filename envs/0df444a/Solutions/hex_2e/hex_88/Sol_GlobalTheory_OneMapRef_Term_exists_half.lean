-- Prove2me | solution 1 for GlobalTheory.OneMapRef.Term.exists_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:51:43.922318+00:00
-- url     : https://prove2.me/submissions/85862218-6344-46c3-b533-3c1d20f0958c

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_b5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignExists
import Definitions.hex_32.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjectionStatement
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormPeriodRelation
import Definitions.hex_a7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicThetaOfTestFunctionExistsLawsFockVectorsStatement
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_c0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionFixesLevelVectorUpToUnit
import Definitions.hex_98.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HostElementIdempotentModTwo
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignIndependent
import Theorems.hex_46.hex_47.Thm_GlobalTheory_Dict_DualMark_nsmul_mem
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_1d.hex_c3.Thm_GlobalTheory_SW_Emb_sub_mem
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Term
open GlobalTheory.Ker GlobalTheory.TensLatMove
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.OneMapRef.Term
theorem _root_.solution {R W A : Type} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup A] (B : W →+ W →+ A)
    (c : R → R) (hc : ∀ a p q, B (a • p) q = B p (c a • q)) (K : AddSubgroup A) {H : AddSubgroup W}
    (hH : ∀ u ∈ H, ∀ u' ∈ H, B u u' ∈ K) {σ τ : R} {k M : ℕ} (h1 : σ + (2 * k * k : ℕ) * τ = 1)
    (hτ : ∀ u ∈ H, τ • u ∈ H) {x y : W}
    (hk : k • (x - y) ∈ H) (hM : k • M • y ∈ H) (hx : ∃ u ∈ H, σ • x = 2 • u) (hy : ∃ u ∈ H, σ • y = 2 • u)
    (hx' : ∃ u ∈ H, c τ • x = (2 * M) • u) (hy' : ∃ u ∈ H, k • c τ • y = (2 * M) • u) :
    ∃ u ∈ H, x = y + 2 • u ∧ B y u ∈ K := by
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hy
  obtain ⟨a', ha', ec⟩ := hx'
  obtain ⟨d, hd, ed⟩ := hy'
  have dec (z : W) : z = σ • z + (2 * k * k) • τ • z := by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← add_smul, h1, one_smul]
  have hu : a - b + k • τ • k • (x - y) ∈ H := add_mem (sub_mem ha hb) (nsmul_mem (hτ _ hk) _)
  have e : x - y = 2 • (a - b + k • τ • k • (x - y)) := by
    conv_lhs => rw [dec (x - y), smul_sub, ea, eb]
    rw [smul_comm τ k, smul_add, smul_sub 2, smul_smul 2, smul_smul (2 * k)]
  generalize a - b + k • τ • k • (x - y) = u at hu e
  refine ⟨u, hu, by rw [← e, add_sub_cancel], ?_⟩
  have nl (n : ℕ) (p q : W) : B (n • p) q = B p (n • q) := by
    rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply]
  have e2 : B ((2 * k * k) • τ • y) u = B (k • M • y) (2 • (k • a' - d)) := by
    have e3 : k • c τ • (2 • u) = M • 2 • (k • a' - d) := by
      rw [← e, smul_sub, smul_sub, ec, ed, smul_comm k, ← smul_sub, smul_smul M, mul_comm M]
    rw [nl k, nl M, smul_comm M k, ← e3, nl, hc, smul_comm (c τ), smul_comm (c τ), smul_smul k, smul_smul]
    congr 2
    ring
  rw [dec y, map_add, AddMonoidHom.add_apply, eb, e2]
  exact add_mem (hH _ (nsmul_mem hb 2) _ hu) (hH _ hM _ (nsmul_mem (sub_mem (nsmul_mem ha' k) hd) 2))
end GlobalTheory.OneMapRef.Term
