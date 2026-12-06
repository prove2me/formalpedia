-- Prove2me | solution 1 for PositivityTheory.Xgf.Diag.crt_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:38:29.015027+00:00
-- url     : https://prove2.me/submissions/e1162874-70fb-4c28-ab12-49ec7ec652d7

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.Diag
open PositivityTheory.Xgf.Aniso
variable {R : Type} [CommRing R] [StarRing R]
namespace PositivityTheory.Xgf.Diag
theorem _root_.solution [Finite (MaximalSpectrum R)] (t : MaximalSpectrum R → R) :
    ∃ r : R, ∀ P : MaximalSpectrum R, r - t P ∈ P.asIdeal := by
  have hI : Pairwise (Function.onFun IsCoprime fun P : MaximalSpectrum R => P.asIdeal) := by
    intro P Q hPQ
    haveI := P.isMaximal
    haveI := Q.isMaximal
    exact Ideal.isCoprime_of_isMaximal (fun h => hPQ (MaximalSpectrum.ext h))
  exact Ideal.exists_forall_sub_mem_ideal hI t
end PositivityTheory.Xgf.Diag
