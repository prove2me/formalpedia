-- Prove2me | solution 1 for GlobalTheory.AdTh.PairModel.isPair_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:54:35.950209+00:00
-- url     : https://prove2.me/submissions/c857fa7a-3bfa-43a4-b806-81498c463d94

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_20.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ConstantUniqueOfEqProduct
import Theorems.hex_2a.hex_7e.Thm_GlobalTheory_AdTh_PairModel_exp_pow
import Theorems.hex_34.hex_b1.Thm_GlobalTheory_AdTh_PairModel_unramAt_of_everywhere
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {η : (AE D)ˣ →* Circle} (hη : IsEtaTilde D η) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (hθ : IsInfFam θ)
    (k : ℕ) (W : HSp D) (hW : W.SigOK)
    (om : GA D (Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral (2 * k)) × GA D W →*
      Module.End ℂ (WO (D := D) (Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral (2 * k)) W → ℂ))
    (hom : IsWeilDatumO ψ (Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral (2 * k)) W (η ^ (2 * k)) (η ^ W.rank) om) :
    IsPair ψ θ (Examples₂.posSpace (E := D.host.E) Examples₂.star_isIntegral (2 * k)) W (η ^ (2 * k)) (η ^ W.rank) om where
  weil := hom
  inf := hθ
  std := Matrix.ext fun i j => by
    refine (Examples₂.stdSpace_gram_apply (E := D.host.E) Examples₂.star_isIntegral (2 * k) (fun _ => false) (2 * k) 0 i j).trans ?_
    exact (Matrix.one_apply (i := i) (j := j)).symm
  even := ⟨k, two_mul k⟩
  sigV := Examples₂.posSpace_sigOK _ _
  sigW := hW
  expV τ := ⟨k, by have := exp_pow (hη.2.2.2 τ) (2 * k); convert this using 1; push_cast; ring⟩
  expW τ := ⟨0, by have := exp_pow (hη.2.2.2 τ) W.rank; convert this using 1; push_cast; ring⟩
  unr v ε h := by
    have h1 := unramAt_of_everywhere hη.2.1 h.1
    exact ⟨fun x a b c => by rw [MonoidHom.pow_apply, h1 x a b c, one_pow],
      fun x a b c => by rw [MonoidHom.pow_apply, h1 x a b c, one_pow]⟩
  eta := ⟨η, hη⟩
end GlobalTheory.AdTh.PairModel
