-- Prove2me | solution 1 for GlobalTheory.UnramIdem.prod_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:42.009953+00:00
-- url     : https://prove2.me/submissions/288562ef-ec95-4aad-8cab-1a938f982d2e

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {O ι : Type} [CommRing O] [Fintype ι]
namespace GlobalTheory.UnramIdem
theorem _root_.solution {a : ι → O} (h : ∀ i j, i ≠ j → IsUnit (a i - a j)) {p : O[X]}
    (hp : ∀ i, p.eval (a i) = 0) : ∏ i, (X - C (a i)) ∣ p :=
  Finset.prod_dvd_of_coprime (fun i _ j _ hij => isCoprime_X_sub_C_of_isUnit_sub (h i j hij))
    fun i _ => dvd_iff_isRoot.2 (hp i)
end GlobalTheory.UnramIdem
