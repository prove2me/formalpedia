-- Prove2me | solution 1 for GlobalTheory.QuasiPshTransfer.isPshExt_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:19:23.883711+00:00
-- url     : https://prove2.me/submissions/ca9d3782-2000-44dc-bc74-f1665b6eee6e

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshOfLocallyIsPsh
import Definitions.hex_01.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalytic
import Definitions.hex_3d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCongrOn
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_1b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPshFormPsh
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_12.hex_c1.Thm_GlobalTheory_PshLocal_isPsh_of_local
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry CategoryTheory MeasureTheory Set GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ProjVar Formalism.L2.Pj Formalism.L2.Geo GlobalTheory
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.QuasiPshTransfer
open GlobalTheory.Published (IsPshExt)
namespace GlobalTheory.QuasiPshTransfer
theorem _root_.solution {d : ℕ} {U : Set (Fin d → ℂ)} {v : (Fin d → ℂ) → EReal} (hU : IsOpen U)
    (h : ∀ z ∈ U, ∃ V : Set (Fin d → ℂ), IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ IsPshExt V v) :
    IsPshExt U v := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun κ => ?_⟩
  · obtain ⟨V, -, hz', -, hV⟩ := h z hz
    exact hV.1 z hz'
  · obtain ⟨V, hVo, hz', -, hV⟩ := h z hz
    have hat : UpperSemicontinuousAt v z := fun y hy => by
      have := hV.2.1 z hz' y hy
      rwa [nhdsWithin_eq_nhds.2 (hVo.mem_nhds hz')] at this
    exact hat.upperSemicontinuousWithinAt U
  · obtain ⟨V, -, hz', hVU, hV⟩ := h z hz
    exact closure_mono (s := {z ∈ V | v z ≠ ⊥}) (t := {z ∈ U | v z ≠ ⊥})
      (fun y hy => ⟨hVU hy.1, hy.2⟩) (hV.2.2.1 hz')
  · exact GlobalTheory.PshLocal.isPsh_of_local d U _ hU fun z hz => by
      obtain ⟨V, hVo, hz', -, hV⟩ := h z hz
      exact ⟨V, hVo, hz', hV.2.2.2 κ⟩
end GlobalTheory.QuasiPshTransfer
