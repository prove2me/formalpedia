-- Prove2me | Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:34:06.837142+00:00
-- url     : https://prove2.me/theorems/d3e55897-eb89-51ed-93fa-9c74ed9fbf44
-- title:
--   Exists Unit Value Skew Hermitian
-- statement:
--   Definitions and structural lemmas for Exists Unit Value Skew Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsUnitValueSkewHermitian.lean

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap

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
namespace PositivityTheory.Xgf.Aniso
variable {R : Type} [CommRing R] [StarRing R] {I : Type} [Fintype I] [DecidableEq I]
def hf (G : Matrix I I R) (x y : I → R) : R := x ⬝ᵥ G *ᵥ star y
def starI (m : Ideal R) : Ideal R := m.comap (starRingEnd R)
def orb (m : Ideal R) : Set (Ideal R) := {m, starI m}
open Classical in

noncomputable def wit (G : Matrix I I R) (S : Set (Ideal R)) : I → R := Classical.epsilon fun x => ∀ n ∈ S, hf G x x ∉ n
end PositivityTheory.Xgf.Aniso
namespace PositivityTheory.Xgf.Diag
open PositivityTheory.Xgf.Aniso
variable {R : Type} [CommRing R] [StarRing R]
end PositivityTheory.Xgf.Diag
namespace PositivityTheory.Xgf.LocGen
end PositivityTheory.Xgf.LocGen


