-- Prove2me | solution 1 for GlobalTheory.OneMapRef.Term.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:51:48.433683+00:00
-- url     : https://prove2.me/submissions/27646422-6b6e-464c-be92-86703a2ec62e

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
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_00.hex_c2.Thm_GlobalTheory_LevelPairing_bar_mem_Mb
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
theorem _root_.solution {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (l : Level H) {k : ℕ} (hk : Nat.Coprime k l.M) (j : ℕ) :
    ∃ s ∈ l.Mb ^ j, ∃ t : 𝓞 D.host.E, H.bar t ∈ l.Mb ^ j ∧ s + (2 * k * k : ℕ) * t = 1 := by
  have hM : (l.M : 𝓞 D.host.E) ∈ l.Mb := by
    have hMM : (l.M : 𝓞 D.host.E) ∈ l.Mb * Mfr l := l.prod.ge (Ideal.subset_span rfl)
    exact Ideal.mul_le_left hMM
  have c1 : IsCoprime l.Mb (Mfr l) := Ideal.isCoprime_iff_sup_eq.2 l.coprime
  have c2 : IsCoprime l.Mb (Ideal.span {((2 * k * k : ℕ) : 𝓞 D.host.E)}) := by
    have h2 : Nat.Coprime (2 * k * k) l.M :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.coprime_two_left.2 l.odd) hk) hk
    obtain ⟨a, b, e⟩ : IsCoprime ((2 * k * k : ℕ) : 𝓞 D.host.E) (l.M : 𝓞 D.host.E) := h2.cast
    exact Ideal.isCoprime_iff_exists.2 ⟨_, l.Mb.mul_mem_left b hM, _, Ideal.mem_span_singleton'.2 ⟨a, rfl⟩,
      (add_comm _ _).trans e⟩
  obtain ⟨s, hs, t, ht, e⟩ := Ideal.isCoprime_iff_exists.1 ((c2.mul_right (c1.pow_right (n := j))).pow_left (m := j))
  obtain ⟨t', ht', rfl⟩ := Ideal.mem_span_singleton_mul.1 ht
  refine ⟨s, hs, t', ?_, e⟩
  have h1 : (Mfr l ^ j).map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) ≤ l.Mb ^ j := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => LevelPairing.bar_mem_Mb ha) j
  exact h1 (Ideal.mem_map_of_mem _ ht')
end GlobalTheory.OneMapRef.Term
