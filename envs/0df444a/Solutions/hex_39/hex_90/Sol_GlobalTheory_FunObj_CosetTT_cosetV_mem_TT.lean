-- Prove2me | solution 1 for GlobalTheory.FunObj.CosetTT.cosetV_mem_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:57:13.45348+00:00
-- url     : https://prove2.me/submissions/96aed197-32d0-4a7e-86d8-8552f79fc3d0

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_0e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosure
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_cf.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetThetaVectorMemThetaFunctions
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_FunObj_CosetTT_la_skew_nsmul
import Theorems.hex_a8.hex_e4.Thm_GlobalTheory_FunObj_CosetTT_sd_stdL
import Theorems.hex_63.hex_9f.Thm_GlobalTheory_FunObj_CosetTT_iop_mem_TT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ff.hex_f1.Thm_GlobalTheory_ThetaLevels_levels_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open scoped nonZeroDivisors
open GlobalTheory.InertSign
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.CosetTT
variable {D : D7}
namespace GlobalTheory.FunObj.CosetTT
theorem _root_.solution : ∀ (D : D7) (δ : ℂ), Crv D ⊤ δ → ∀ (𝔪 : Ideal (𝓞 D.host.E)), 𝔪 ≠ ⊥ →
    ∀ (o a d : ℕ) (e0 : VC D a d → ℂ), e0 ∈ Th D (tor0 D ⊤ δ) (stdL D a) (stdL D d) →
      cosetV D δ 𝔪 o a d e0 ∈ TT D (tor0 D ⊤ δ) a d := by
  intro D δ hc 𝔪 _ o a d e0 he
  have hT := GlobalTheory.ThetaLevels.levels_closed D ⊤ δ hc a d
  have he' : e0 ∈ TT D (tor0 D ⊤ δ) a d := hT.1 _ _ (sd_stdL a) (sd_stdL d) e0 he
  obtain ⟨M, hM, hx⟩ := la_skew_nsmul (D := D) ⊤ δ 𝔪 a d
  have hI := iop_mem_TT hc (La D (tor0 D ⊤ δ) (stdL D a) (skewLat D 𝔪 d)) (fun x hx' => ⟨M, hM, hx x hx'⟩) he'
  exact hT.2.2.2 _ _ (hT.2.1 _ _ hI)
end GlobalTheory.FunObj.CosetTT
