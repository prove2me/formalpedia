-- Prove2me | solution 1 for GlobalTheory.CtTypGlob.eq_or_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:31.99612+00:00
-- url     : https://prove2.me/submissions/6d0451de-0e62-4878-810d-656cf3d8b665

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOneStatement
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOneStatement
import Definitions.hex_04.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedAtGoodPlaces
import Theorems.hex_32.hex_4d.Thm_GlobalTheory_CtTypGlob_eq_twAbs
import Theorems.hex_e3.hex_e7.Thm_GlobalTheory_CtTypGlob_exists_log_norm
import Theorems.hex_9e.hex_1d.Thm_GlobalTheory_CtTypGlob_exp_eq
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_4e.hex_14.Thm_Formalism_L2_Col_HasBlocks_galois
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_e4.hex_2d.Thm_GlobalTheory_T_fully_split_primes_density_one
import Theorems.hex_d2.hex_77.Thm_P2M_GlobalTheory_PlaceAbove_exists_under_eq__3c866df85f76


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CtTypGlob
open GlobalTheory.IdeleLogHom GlobalTheory.CtTyp GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CtTypGlob
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W)
    (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ χ : (AE F E)ˣ →* ℂˣ, Continuous (fun t => ((χ t : ℂˣ) : ℂ)) →
    (∀ x : Eˣ, χ (Units.map (inclR (F := F) (AF F)).toMonoidHom x) = 1) →
    (∀ v, X.Good v → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v →
      (∀ x, χ (locIdele F w x) = GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) (locIdele F w x)) ∨
        ∀ x, χ (locIdele F w x) = GlobalTheory.CtTyp.twAbs X.β ((a : ℝ) / 2) (locIdele F w x)) →
    χ = GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) ∨ χ = GlobalTheory.CtTyp.twAbs X.β ((a : ℝ) / 2) := by
  intro _ F E _ _ _ _ _ σ B a a' G X om om' hT χ hc hE h
  obtain ⟨s, hs⟩ := exists_log_norm χ hc hE
  have hS := GlobalTheory.T.fully_split_primes_density_one F E hT.base.galois X.T
  have hlt : (a' : ℝ) < a := by exact_mod_cast hT.geo.lt
  by_cases h1 : s = (a' : ℝ) / 2
  · subst h1
    refine Or.inl (eq_twAbs χ hc hE hT.chars.heckeα hs hS fun w hw => (h _ hw w rfl).resolve_right fun h2 => ?_)
    have := exp_eq hs h2
    linarith
  · have h2 : ∀ v, X.Good v → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v →
        ∀ x, χ (locIdele F w x) = twAbs X.β ((a : ℝ) / 2) (locIdele F w x) :=
      fun v hv w hw => (h v hv w hw).resolve_left fun h3 => h1 (exp_eq hs h3)
    obtain ⟨w₁, hw₁⟩ := GlobalTheory.PlaceAbove.exists_under_eq' (E := E) B.v₁
    obtain rfl := exp_eq hs (h2 _ hT.chars.good w₁ hw₁)
    exact Or.inr (eq_twAbs χ hc hE hT.chars.heckeβ hs hS fun w hw => h2 _ hw w rfl)
end GlobalTheory.CtTypGlob
