-- Prove2me | solution 1 for GlobalTheory.BKReal.eq_crisP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:41.456458+00:00
-- url     : https://prove2.me/submissions/4ca0db1f-9c7a-4baf-b9a7-57fe81841913

import Mathlib
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCanonicalAcrisToBdRPlus
import Definitions.hex_ca.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApprox
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrisToODToOCr
import Theorems.hex_7d.hex_42.Thm_GlobalTheory_MemLoc_crisP_unique_equivariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.BKReal
theorem _root_.solution {j : Per.Acris l →+* Per.BdRp l} (h : GlobalTheory.MemLoc.IsCrisP j) : j = crisP l :=
  (GlobalTheory.MemLoc.crisP_unique_equivariant l _ (isCrisP_crisP l)).1 j h
end GlobalTheory.BKReal
