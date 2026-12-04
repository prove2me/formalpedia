-- Prove2me | solution 1 for GlobalTheory.AdTh.PairModel.exists_isPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:37.380481+00:00
-- url     : https://prove2.me/submissions/1f7b195e-712c-42dc-b161-0421f94d8d91

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_20.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ConstantUniqueOfEqProduct
import Theorems.hex_c6.hex_8b.Thm_GlobalTheory_AdTh_PairModel_hecke_pow
import Theorems.hex_b2.hex_2f.Thm_GlobalTheory_AdTh_PairModel_res_pow
import Theorems.hex_3c.hex_01.Thm_GlobalTheory_AdTh_PairModel_isPair_pow
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_Ker_exists_infFam_and_stdChar
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT GlobalTheory.WeilParts
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.PairModel
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.AdTh.PairModel
theorem _root_.solution (hη : ∃ η, IsEtaTilde D η)
    (hex : ∀ ψ : AddChar (AF D.host.F) ℂ, IsStdChar D ψ (-1) → ∀ (S T : HSp D) (χS χT : (AE D)ˣ →* Circle),
      IsHeckeChar D χS → IsHeckeChar D χT → ResEta D χS S.rank → ResEta D χT T.rank → ∃ om, IsWeilDatumO ψ S T χS χT om)
    (k : ℕ) (W : HSp D) (hW : W.SigOK) :
    ∃ (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V : HSp D) (χV χW : (AE D)ˣ →* Circle)
      (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), V.rank = 2 * k ∧ IsPair ψ θ V W χV χW om := by
  obtain ⟨η, hη⟩ := hη
  obtain ⟨⟨θ, hθ⟩, ψ, hψ⟩ := GlobalTheory.Ker.exists_infFam_and_stdChar D
  obtain ⟨om, hom⟩ := hex ψ hψ (Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral (2 * k)) W (η ^ (2 * k)) (η ^ W.rank)
    (hecke_pow hη.1 _) (hecke_pow hη.1 _) (res_pow hη.2.2.1 _) (res_pow hη.2.2.1 _)
  exact ⟨ψ, θ, _, _, _, om, rfl, isPair_pow hη hθ k W hW om hom⟩
end GlobalTheory.AdTh.PairModel
