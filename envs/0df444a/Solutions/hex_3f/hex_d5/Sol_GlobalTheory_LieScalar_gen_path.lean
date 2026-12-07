-- Prove2me | solution 1 for GlobalTheory.LieScalar.gen_path
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:21.126512+00:00
-- url     : https://prove2.me/submissions/409f2764-00c9-4760-a5ca-eeef79514476

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_5a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignaturesStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_53.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toB
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_4f.hex_77.Thm_GlobalTheory_Ker_isWeak_of_datum
import Theorems.hex_c9.hex_02.Thm_GlobalTheory_Mem_LiftGen_hasDerivAt_om
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart
import Theorems.hex_83.hex_c0.Thm_GlobalTheory_RealWeil_coe_toB
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_27.hex_14.Thm_GlobalTheory_T_exists_ccr_operators_thetaFunctions
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.LieFock
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LieScalar
open scoped Classical
variable {D : D7}
local notation "cc" => MvPolynomial.constantCoeff
variable {V W : HSp D} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
namespace GlobalTheory.LieScalar
theorem _root_.solution (hθ : IsInfFam θ) (hω : IsWeilDatumO ψ V W χS χT ω) (γ : ℝ → GA D V × GA D W) (h1 : Continuous γ)
    (h2 : ∀ s t, γ (s + t) = γ s * γ t) (h3 : ∀ t, (γ t).1 ∈ GinfC V ∧ (γ t).2 ∈ GinfC W)
    (X : Matrix (Ix V W) (Ix V W) ℂ) (h4 : ∀ k l, HasDerivAt (fun t => mM θ V W (γ t) k l) (X k l) 0)
    (f : WO V W → ℂ) (hf : IsThetaFunO ψ V W f) :
    ∃ G, IsThetaFunO ψ V W G ∧ ∀ p z, HasDerivAt (fun t : ℝ => ω (p * γ t) f z) (ω p G z) 0 := by
  have hψ := hω.std
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  obtain ⟨lam, hl⟩ := GlobalTheory.Mem.LiftGen.hasDerivAt_om D θ σ h ψ hψ V W ω (GlobalTheory.Ker.isWeak_of_datum hω) hω.om_cont
    γ h1 h2 h3 X h4
  have e := coe_toB hψ f hf
  have hF : IsThetaFunO ψ V W (toB hψ f hf).1 := e.symm ▸ hf
  obtain ⟨x, d, -, hxd⟩ := GlobalTheory.T.exists_ccr_operators_thetaFunctions D θ σ h ψ hψ V W
  have hA : IsThetaFunO ψ V W (nOp (rhoV hψ σ V W) (HM V W) X (toB hψ f hf) + lam • toB hψ f hf).1 := by
    have h5 := ((∑ k, ∑ l, X k l • (x k * d l)) ⟨(toB hψ f hf).1, hF⟩).2
    rw [hxd X ⟨(toB hψ f hf).1, hF⟩ (toB hψ f hf) rfl] at h5
    exact (thetaSub ψ V W).add_mem h5 ((thetaSub ψ V W).smul_mem lam hF)
  refine ⟨_, hA, fun p z => ?_⟩
  have h6 := hl (toB hψ f hf) hF p z
  rwa [e] at h6
end GlobalTheory.LieScalar
