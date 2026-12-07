-- Prove2me | solution 1 for GlobalTheory.ClassSumRule.datum_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:54:55.502845+00:00
-- url     : https://prove2.me/submissions/b8227c1e-b038-4182-b9ca-ee98bb4d663e

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelFormCompatBaseEmbedding
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DatEqOfPhiHat
import Definitions.hex_03.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCuspIsThClsDUnique
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_8b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitCOfCXiAt
import Definitions.hex_00.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmulEntry
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesSixth
import Theorems.hex_f8.hex_df.Thm_GlobalTheory_ClassSumRule_natCast_mem
import Theorems.hex_7d.hex_c0.Thm_GlobalTheory_ClassSumRule_latGHat_one_eq
import Theorems.hex_c7.hex_fe.Thm_GlobalTheory_ClassSumRule_conj_mem
import Theorems.hex_fd.hex_59.Thm_GlobalTheory_ClassSumRule_omegaK_congr
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3b.hex_67.Thm_GlobalTheory_AdjMove_redM_uMat_move
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LevelPoints_natCast_mem
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_86.hex_78.Thm_GlobalTheory_TwistDatumRight_omegaQ_mul_right
import Theorems.hex_70.hex_a4.Thm_GlobalTheory_redM_adj_congr
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ClassSumRule
open GlobalTheory.LevelActionPinned GlobalTheory.GeoLevel GlobalTheory.DatumInverseCharacter
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m} {t : T0}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
set_option maxHeartbeats 1600000
namespace GlobalTheory.ClassSumRule
theorem _root_.solution {l₂ : Level H} {ι : Dw.La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)} (hι : LatEmb (Wc D i) ι)
    {K' : Type} [Field K'] {σ' : K' →+* ℂ} {φ : (Fin (Vc D i).rank → LevQc Dw l₂) → K'}
    (hφ : PhiIs R i σ' t ι (Mfr l₂ • ⊤) φ) (hPg : ∀ P ∈ R.Pg, l.Mb ≤ P.asIdeal) (hQ : ∀ P ∈ R.Q t, l₂.Mb ≤ P.asIdeal)
    {u : GA D (Wc D i)} {y : GL (Fin (Wc D i).rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)}
    (hy : frGL (R.βW i) y = Lev.finE (Wc D i) u) {f : Dw.La →ₗ[𝓞 D.host.E] Dw.La}
    (hf : ∀ a, ∃ w ∈ latGHat (Wc D i) 1,
      (finHom (Wc D i) u).1.mulVec (finVec (Wc D i) (ι a)) = finVec (Wc D i) (ι (f a)) + l₂.M • w)
    (hf' : ∀ a, f a - a ∈ (Mfr l • ⊤ : Submodule (𝓞 D.host.E) Dw.La)) (v : ∀ P : R.Q t, (kP P.1)ˣ)
    (hv : ∀ P : R.Q t, (v P : kP P.1) = resS D.host.F P.1 y.1.det) (x : Fin (Vc D i).rank → Dw.La) :
    σ' (φ fun b => Submodule.Quotient.mk (x b)) = ((∏ P : R.Q t, R.xiR t P.1 (v P) : ℂˣ) : ℂ)⁻¹ *
      σ' (φ fun b => Submodule.Quotient.mk (f (x b))) := by
  obtain ⟨e, -, he⟩ := hφ
  have hint := fun x => (he x).1
  rw [latGHat_one_eq hι] at hf
  have h1 := GlobalTheory.TwistDatumRight.omegaQ_mul_right D _ _ (R.Q t) (R.xiR t)
    (fun P => Matrix.GeneralLinearGroup.map (resS D.host.F P) y) _ _ fun P hP =>
      GlobalTheory.AdjMove.redM_uMat_move D _ _ _ _ e _ ι hint u y hy l₂.M P (hQ P hP (natCast_mem l₂).1) (fun b => f (x b)) x
        fun b => hf (x b)
  have h2 : omegaK R.Pg (fun PP => redM PP (uMat (Vc D i) (Wc D i) (R.βV i) (R.βW i) e fun b => ι (x b))) =
      omegaK R.Pg (fun PP => redM PP (uMat (Vc D i) (Wc D i) (R.βV i) (R.βW i) e fun b => ι (f (x b)))) :=
    omegaK_congr fun P hP =>
      GlobalTheory.redM_adj_congr D _ _ _ _ e _ ι hint (Mfr l) P (conj_mem (hPg P hP)) (fun b => f (x b)) x fun b => hf' (x b)
  have h3 : ∏ P ∈ R.Q t, R.xiR t P (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (resS D.host.F P) y)) =
      ∏ P : R.Q t, R.xiR t P.1 (v P) := by
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun P _ => congrArg _ (Units.ext ?_)
    rw [hv, RingHom.map_det]
    rfl
  rw [(he x).2, (he fun b => f (x b)).2, h1, h2, h3, mul_left_comm]
end GlobalTheory.ClassSumRule
