-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_cocycle_comp_hom_evaluation_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:08:56.940139+00:00
-- url     : https://prove2.me/submissions/99c7cf49-1d59-47cf-a961-bbf575a74cbe

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d2.hex_ba.Def_Development_EtaleCohomology_TateTwists_EtaleCupProductNaturalInCoefficients
import Definitions.hex_a0.hex_5b.Def_Development_EtaleCohomology_TateTwists_EtaleCupCompatibleWithCoefficientMapsOfSpec
import Theorems.hex_82.hex_17.Thm_LateralTheory_EtaleFoundations_etale_cochain_comp_hom_evaluation_eq_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution {R : Type} [CommRing R] {E : Spc} {I J : Cx R} {n : ℤ} (m : I ⟶ J)
    (α : Cocycle ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0})
    (x : Sx E p U) :
    ev (zcomp α (Cocycle.ofHom m) (add_zero n)).1 p s h U x = Sec.map (m.f s) (ev α.1 p s h U x) :=
  etale_cochain_comp_hom_evaluation_eq_map m α.1 p s h U x
end LateralTheory.EtaleFoundations
