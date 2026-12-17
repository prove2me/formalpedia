-- Prove2me | solution 1 for GlobalTheory.Core.Mi.LatMatch.loc_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:43.63257+00:00
-- url     : https://prove2.me/submissions/91093210-4f02-413c-8b7c-503a391e5efd

import Mathlib
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_05.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LatNotSelfDual
import Definitions.hex_b3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstanceIotaReadoutRealTrivialStabilizerUnitary
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslation
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanSingletonMulIdealCompletionIff
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoprimeScalingIdealValuationLe
import Definitions.hex_a2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeRationalLineTraceFractionalIdealStatement
import Definitions.hex_77.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowLatticeSelfDualComponentsRescaledWordFrameStatement
import Definitions.hex_59.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLineStableLatticeSplitsAlongWittSelfDualStatement
import Definitions.hex_83.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLevelLineVectorPrimitiveRowLatticeNormStatement
import Definitions.hex_97.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowLineIdealEqInverseDifferentPowStatement
import Definitions.hex_d7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TransportCorrectionCarriesColumnLatticeRowTraceStatement
import Definitions.hex_f7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiPrimitiveOfInverseDifferentLinesStatement
import Definitions.hex_66.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomotheticOfMonomialPrimitiveSelfDualCoresStatement
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceComponentMonomialLatticeSplitCoreStatement
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlaceStatement
import Definitions.hex_df.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeSplitsOffUnitNormLineAtPlaceStatement
import Definitions.hex_3a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesSameSplitShapeCarriedByCentralStatement
import Definitions.hex_9d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastWittLineOfBesselJacobiLatticesGoodStatement
import Definitions.hex_e6.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilShapeOfFrameMovesStatement
import Definitions.hex_cf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemChainLevelIffCarriesLatticeOffLevelStatement
import Definitions.hex_2c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCentralElementHomotheticGluedCoresStatement
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColumnLevelIffRowLatticeKeptAtPlaceStatement
import Definitions.hex_e8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingStabilisesIffCoreStabilisesStatement
import Definitions.hex_31.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthogonalSumCoresHomotheticOffLevelStatement
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCentralGlueLocalHomothetiesStatement
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFrameFinitePartMulOfCarriesLatticeStatement
import Definitions.hex_4f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabMatch
import Theorems.hex_8d.hex_16.Thm_GlobalTheory_Core_Mi_LatMatch_emb_fix
import Theorems.hex_c3.hex_0f.Thm_GlobalTheory_Core_Mi_LatMatch_pow_mul_mem_iff
import Theorems.hex_cf.hex_cb.Thm_GlobalTheory_Core_Mi_LatMatch_rows_shape
import Theorems.hex_7e.hex_fd.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_fix
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_df.hex_ca.Thm_Formalism_MainNotions_G_Joints_HomD_sign
import Theorems.hex_7a.hex_db.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sign
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_43.hex_a9.Thm_GlobalTheory_T_besselLevelLineVector_primitive_rowLattice_norm
import Theorems.hex_bd.hex_72.Thm_GlobalTheory_T_psi_primitive_of_inverseDifferent_lines
import Theorems.hex_84.hex_1b.Thm_GlobalTheory_T_sMoves_emb0_of_sMoves_selfDual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.LatMatch
variable {D : D7}
variable {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D} {u : D.what₂.Word}
  {ψ : AddChar (AF D.host.F) ℂ} {B : SBes X h u ψ (D.sp.X 0)} {μ lam : D.host.E}
variable {F : Formalism.L2.Forms.Forms0 D u} {tr : Formalism.L2.SG.ColDict.Transport X u F} {hK : X.LevelSubgroupCharacter} {a₀ : GA D (D.sp.X 0)}
namespace GlobalTheory.Core.Mi.LatMatch
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hE : GlobalTheory.Core.Mi.IdE X) (hF : B.FrameAt μ lam) {v : GlobalTheory.FinPl.Pl D}
    (hg : ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.F) ∉ v.asIdeal) {L : Lat (D.sp.Y 0)} {M : Lat B.V₀}
    (hL : IsSelfDualC (D.sp.Y 0) L) (hM : IsSelfDualC B.V₀ M) (h1 : MonoAt B.d L M v) (h2 : PrimAt ψ B.d L v)
    (h3 : LastAt ψ B.d (vecB B.o B.ζ) L M v)
    (hc : ∃ (a : GA D (D.sp.X 0)) (c : AE D), CenAt (D.sp.X 0) v a ∧ NormOneAt v c ∧
      SMoves B.V₀ c (B.o.emb (a₀ * a, 1)) M (coreLat B.d (latS D)) v) :
    ∃ (a : GA D (D.sp.X 0)) (c : AE D), CenAt (D.sp.X 0) v a ∧ NormOneAt v c ∧
      SMoves (D.sp.Y 0) c (embA B.d B.o (a₀ * a)) L (latS D) v := by
  obtain ⟨a, c, ha, hc, hm⟩ := hc
  obtain ⟨s1, s2, s3, s4, -, s6⟩ := rows_shape hE hF
  have hl : lam = ((D.host.g 0 * D.host.g 1 : ℕ) : D.host.E) ∨ lam = -((D.host.g 0 * D.host.g 1 : ℕ) : D.host.E) := by
    rw [← X.g_eq]; exact hF.sign
  obtain ⟨p1, p2⟩ := GlobalTheory.T.psi_primitive_of_inverseDifferent_lines D ψ hψ _ _ _ B.d (vecB B.o B.ζ) (latS D) _ μ v hF.ne (s6 v) (fun i x hx => by
    rw [s4 v i x hx, GlobalTheory.Core.SBesEx.scl, mul_comm μ, map_mul, mul_assoc, pow_mul_mem_iff hg hl])
  exact ⟨a, c, ha, hc, GlobalTheory.T.sMoves_emb0_of_sMoves_selfDual D ψ _ _ _ B.d (vecB B.o B.ζ) L (latS D) M _ v c _ hL s1 hM
    (GlobalTheory.T.besselLevelLineVector_primitive_rowLattice_norm D X h u ψ _ B μ lam hE hF).2.2 h1 (s3 v) h2 p1 h3 p2 hc (emb_fix _ _ _) hm⟩
end GlobalTheory.Core.Mi.LatMatch
