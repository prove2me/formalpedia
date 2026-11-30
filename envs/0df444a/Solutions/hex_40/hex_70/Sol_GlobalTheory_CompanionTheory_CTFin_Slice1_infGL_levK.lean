-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.Slice1.infGL_levK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:03:05.828424+00:00
-- url     : https://prove2.me/submissions/f592fed9-b715-4516-843b-9eb385b98e4a

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Theorems.hex_98.hex_51.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_infGL
import Theorems.hex_e7.hex_31.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_toUnits_levK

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
theorem _root_.solution (k : Kinf E r) :
    infGL E (r + s) (Unitary.toUnits (levK E r s k)) = lev (Ad E) r s (infGL E r (Unitary.toUnits k), 1) := by
  rw [toUnits_levK, ← lev_infGL, map_one]
end GlobalTheory.CompanionTheory.CTFin.Slice1
