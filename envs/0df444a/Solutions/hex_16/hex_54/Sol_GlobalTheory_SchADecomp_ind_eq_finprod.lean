-- Prove2me | solution 1 for GlobalTheory.SchADecomp.ind_eq_finprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:16.022669+00:00
-- url     : https://prove2.me/submissions/1b0835f1-c062-48ba-ae5c-b5993ea93818

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqFinsetSumPureTensorCosetIndicator
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Theorems.hex_53.hex_68.Thm_GlobalTheory_SchADecomp_locInd_std
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_59.hex_5c.Thm_GlobalTheory_PureFactor_mulSupport_finite
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e1.hex_64.Thm_PI_VolStabS_AdmissibleCompactSupport_mulSupport_finite
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchADecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SchADecomp
theorem _root_.solution {κ : Type} [Fintype κ] {N : ℕ} {c : FiniteAdeleRing (𝓞 F) F}
    (hNc : (N : FiniteAdeleRing (𝓞 F) F) * c = 1) (r : κ → FiniteAdeleRing (𝓞 F) F) (x : κ → AF F) :
    Set.indicator {y | c • (y - r) ∈ intP F κ} (fun _ => (1 : ℂ)) (fun i => (x i).2) =
      ∏ᶠ v, locInd c r v (fun i => evFin F v (x i)) := by
  by_cases hy : (fun i => (x i).2) ∈ {y | c • (y - r) ∈ intP F κ}
  · rw [Set.indicator_of_mem hy]
    symm
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    have hy' : c • ((fun i => (x i).2) - r) ∈ intP F κ := hy
    have hm : (fun i => evFin F v (x i)) ∈
        {x' : κ → Fv F v | ∀ i, c v * (x' i - r i v) ∈ v.adicCompletionIntegers F} := by
      intro i
      exact (AddSubgroup.mem_pi _).1 hy' i (Set.mem_univ i) v
    unfold locInd
    rw [Set.indicator_of_mem hm]
    rfl
  · rw [Set.indicator_of_notMem hy]
    have hex : ∃ v, (fun i => evFin F v (x i)) ∉
        {x' : κ → Fv F v | ∀ i, c v * (x' i - r i v) ∈ v.adicCompletionIntegers F} := by
      by_contra hcon
      push_neg at hcon
      refine hy ((AddSubgroup.mem_pi _).2 fun i _ => ?_)
      intro v
      exact hcon v i
    obtain ⟨v, hv⟩ := hex
    symm
    refine finprod_eq_zero _ v ?_ (GlobalTheory.PureFactor.mulSupport_finite _ (locInd_std hNc r) x)
    unfold locInd
    rw [Set.indicator_of_notMem hv]
end GlobalTheory.SchADecomp
