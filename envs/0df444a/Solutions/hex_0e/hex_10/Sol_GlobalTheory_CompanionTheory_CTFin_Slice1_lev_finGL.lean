-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice1.lev_finGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:27:24.249897+00:00
-- url     : https://prove2.me/submissions/eef59998-da04-4ae4-aa62-64c87b9eee34

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Theorems.hex_ff.hex_8f.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_map_lev
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
namespace GlobalTheory.CompanionTheory.CTFin.Slice1
theorem _root_.solution (k₁ : GL (Fin r) (Af E)) (k₂ : GL (Fin s) (Af E)) :
    lev (Ad E) r s (finGL E r k₁, finGL E s k₂) = finGL E (r + s) (lev (Af E) r s (k₁, k₂)) := by
  refine ga_ext ?_ ?_
  · rw [map_lev, pInf_finGL, pInf_finGL, pInf_finGL]
    exact map_one _
  · rw [map_lev, pFin_finGL, pFin_finGL, pFin_finGL]
end GlobalTheory.CompanionTheory.CTFin.Slice1
