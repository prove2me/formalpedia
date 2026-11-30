-- Prove2me | solution 1 for GlobalTheory.Reg.NormalCharts.values_of_catches
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:18:16.821028+00:00
-- url     : https://prove2.me/submissions/ba0d32a2-b1fb-4b30-859d-c8da6e484ca5

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_9e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsMulEqOfSubfieldClosureEqTop
import Definitions.hex_29.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsExtendOfPowDenom
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_InjectiveAlgebraMapOfDvrOfIsIntegral
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnramifiedExtension
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringLeDominatingOfFractionFiel
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Theorems.hex_ce.hex_00.Thm_GlobalTheory_Reg_NormalCharts_evR_generic
import Theorems.hex_6e.hex_7f.Thm_Formalism_L2_Pj_unitIndep_of
import Theorems.hex_60.hex_6e.Thm_GlobalTheory_Reg_evR_baseChange_of_isReduced
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.PlaceCompletion
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.NormalCharts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Reg.NormalCharts
theorem _root_.solution {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} (P : PChart Xo c β)
    (hE : EvLaws Xo c) (hU : IntDiagUnit Xo c) (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io)
    (W : ValuationSubring T.Fr) (hW : ∀ x ∈ W, x ∈ Set.range (algebraMap T.V T.Fr))
    (hβ : ∀ a, io (β a) ∈ W) (h : letI := io.toAlgebra; P.Catches W y.1) :
    ∃ (e : P.Ω) (_ : e ∈ P.es) (ψ : P.R e →+* T.Fr), (∀ k, ψ (algebraMap c.F _ k) = io k) ∧
      (∀ g : P.R e, (g : P.Ω) ∈ P.gens → ψ g ∈ W) ∧
      ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n, ∃ r : P.R e,
        evR Xo c f P.yg = r ∧ ∀ d : ℕ, nval T.V d (evI y f) = nval T.V d (ψ r) := by
  letI := io.toAlgebra
  obtain ⟨e, he, ψ, z, t, hg, hz, ht⟩ := h
  have hint : Integral T io z :=
    P.int e he T io ψ (fun a => hW _ (hβ a)) (fun g hg' => hW _ (hg g hg')) z hz
  let z' : IntFr Xo c T io := ⟨z, hE.test _ z, hint⟩
  refine ⟨e, he, ψ.toRingHom, ψ.commutes, hg, fun a n f hf =>
    ⟨evR Xo c f (P.y e he), evR_generic P hE hf e he, fun d => ?_⟩⟩
  rw [unitIndep_of hE.wt hU a n f hf T io y z' t ht d]
  have : evI z' f = ψ (evR Xo c f (P.y e he)) :=
    evR_baseChange_of_isReduced E H Dw l Xo c hE a n f hf _ _ ψ _ _ hz
  rw [this]; rfl
end GlobalTheory.Reg.NormalCharts
