-- Prove2me | solution 1 for GlobalTheory.ConjLiftUnique.vec_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:27:09.124865+00:00
-- url     : https://prove2.me/submissions/7b2a5791-518f-4ef5-ba21-f76033064b8c

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_98.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryRealPointsActFockSubstitution
import Definitions.hex_dc.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumUniqueAll
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_ea.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftUniqueUpToUnit
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_64.hex_86.Thm_GlobalTheory_vacuum_unique_all
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjLiftUnique
open Matrix Formalism.MainNotions.S
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
  {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {S : D.what₂.Tau → SPar} {M : DSModel W S}
namespace GlobalTheory.ConjLiftUnique
theorem _root_.solution (kV : V.SigOK) (kW : W.SigOK) {sS : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
    {sT : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ} (hS : ∀ τ, IsCartanInv (gramAt D V τ) (sS τ))
    (hT : ∀ τ, IsCartanInv (gramAt D W τ) (sT τ)) {ΛS : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)} (dS : IsSelfDualC V ΛS) (dT : IsSelfDualC W ΛT)
    {βS βT Pg Q ξ} {f₀ f f₀' f' : WO V W → ℂ} (h : IsThPVecOf ψ θ V W sS sT ΛS ΛT βS βT Pg Q ξ f₀ f)
    (h' : IsThPVecOf ψ θ V W sS sT ΛS ΛT βS βT Pg Q ξ f₀' f') : ∃ a : ℂ, ‖a‖ = 1 ∧ f' = a • f := by
  obtain ⟨h₀, e, he, ⟨T, hT₀⟩, hall⟩ := h
  obtain ⟨h₀', e', he', -, hall'⟩ := h'
  obtain rfl : e' = e := by
    obtain ⟨⟨es, hes, rfl⟩, -⟩ := he
    obtain ⟨⟨es', hes', rfl⟩, -⟩ := he'
    exact Finset.sum_congr rfl fun PP hPP =>
      (((GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V).2.2.1 PP _ _ (Or.inl ⟨hes PP hPP, rfl⟩)).2.2.2.1 _ _
        (Or.inl ⟨hes' PP hPP, rfl⟩)).1
  obtain ⟨a, ha, rfl⟩ := GlobalTheory.vacuum_unique_all D ψ θ h₀.1 h₀.2.inf V W sS sT kV kW hS hT ΛS ΛT dS dT f₀ f₀' h₀ h₀'
  refine ⟨a, ha, ?_⟩
  rw [hall T hT₀]
  exact hall' (a • T)
    { trans := fun Φ hΦ x hx => by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, hT₀.trans Φ hΦ x hx, GlobalTheory.SplitScalar.heisO_smul]
      modul := fun Φ hΦ y hy => by
        rw [LinearMap.smul_apply, LinearMap.smul_apply, hT₀.modul Φ hΦ y hy, GlobalTheory.SplitScalar.heisO_smul]
      vac := by rw [LinearMap.smul_apply, hT₀.vac] }
end GlobalTheory.ConjLiftUnique
