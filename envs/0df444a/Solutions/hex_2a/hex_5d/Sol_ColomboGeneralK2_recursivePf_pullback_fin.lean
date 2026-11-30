-- Prove2me | solution 1 for ColomboGeneralK2.recursivePf_pullback_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:29:15.629875+00:00
-- url     : https://prove2.me/submissions/aeed60ae-6062-48d7-aee4-fa3375a2bf45

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_bb.hex_dd.Thm_ColomboGeneralK2_recursivePf_pullbackFinset
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol


attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply

set_option autoImplicit true
open ColomboGeneralK2
variable {R I : Type*} [CommRing R] [LinearOrder I]
namespace ColomboGeneralK2
theorem _root_.solution {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (w : Fin s → R) :
    recursivePf m (pullbackFinset Z w Finset.univ) =
      ∑ S ∈ Finset.univ.powersetCard m,
        (∏ t ∈ S, w t) * selectedPairDetFinset Z S := by
  simpa only [finsetADMSRhs] using
    (recursivePf_pullbackFinset m Z w (Finset.univ : Finset (Fin s)))
end ColomboGeneralK2
