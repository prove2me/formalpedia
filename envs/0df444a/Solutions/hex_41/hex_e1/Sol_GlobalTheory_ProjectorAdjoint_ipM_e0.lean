-- Prove2me | solution 1 for GlobalTheory.ProjectorAdjoint.ipM_e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:49.814257+00:00
-- url     : https://prove2.me/submissions/00887312-56ce-4e06-94b2-f9e5dca121e0

import Mathlib
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_1a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevChiFlagLEqOne
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfAdjointIdempotentPosType
import Definitions.hex_ab.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLiftFlagGroupInv
import Theorems.hex_36.hex_2e.Thm_GlobalTheory_ProjectorAdjoint_ipM_gaL
import Theorems.hex_2f.hex_24.Thm_GlobalTheory_ProjectorAdjoint_eC_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ProjectorAdjoint
open Formalism.IndefR.Lev
namespace GlobalTheory.ProjectorAdjoint
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), ∀ F : Face D A, R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → ∀ U ∈ Mult R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (Formalism.IndefR.Lev.levChi _ (R.βY 0) (R.dat0 R.triv)), ∀ U' ∈ R.EEat R.triv, ipM (R.MY 0) R.ν0 R.fd0 (postOn (R.MY 0) R.e0 U) U' = ipM (R.MY 0) R.ν0 R.fd0 U U' := by
  intro hP D G _ _ Pl0 T A Ks _ _ _ R F _ hG hM U hU U' hU'
  have h : postOn (R.MY 0) R.e0 U' = U' := sub_eq_zero.1 (LinearMap.mem_ker.1 hU'.2)
  exact (ipM_gaL (L := R.dat0 R.triv) hP hM.inf hM.ν0.1.1 hM.ν0.2 R.eG _ (eC_inv R hG.record) hU hU'.1).trans
    (congrArg (ipM (R.MY 0) R.ν0 R.fd0 U) h)
end GlobalTheory.ProjectorAdjoint
