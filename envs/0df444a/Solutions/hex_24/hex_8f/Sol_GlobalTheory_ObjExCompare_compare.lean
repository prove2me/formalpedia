-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:36:01.320574+00:00
-- url     : https://prove2.me/submissions/365f4371-c114-47f0-b50b-952fb5591950

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_f3.hex_2f.Thm_GlobalTheory_ObjExCompare_objEx_iff_scheme
import Theorems.hex_ae.hex_70.Thm_GlobalTheory_ObjExCompare_objOn_narrow_iff_scheme
import Theorems.hex_a0.hex_78.Thm_GlobalTheory_ObjExCompare_objectsExist_iff_scheme
import Theorems.hex_17.hex_c2.Thm_GlobalTheory_ObjExCompare_Scheme_of_covers
import Theorems.hex_56.hex_73.Thm_GlobalTheory_ObjExCompare_scheme_canonOff_iff
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_ObjExCompare_objEx_iff_split
import Theorems.hex_aa.hex_2b.Thm_GlobalTheory_ObjExCompare_objOn_narrow_of_objectsExist
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution (Q : PtProp) :
    (ObjEx Q ↔ Scheme first Q) ∧ (ObjectsExist Q ↔ Scheme second Q) ∧
    (∀ w w' : Switch, w.Covers w' → Scheme w Q → Scheme w' Q) ∧
    (∀ w : Switch, Scheme { w with canonOff := true } Q ↔ Scheme { w with canonOff := false } (Q.and OffCanon)) ∧
    (ObjEx Q ↔ ObjOn NarrowHost Q ∧ ObjOn OtherHost Q) ∧ (ObjOn NarrowHost Q ↔ Scheme firstNarrow Q) ∧
    (ObjectsExist (Q.and OffCanon) → ObjOn NarrowHost Q) ∧
    (ObjectsExist (Q.and OffCanon) → (ObjEx Q ↔ ObjOn OtherHost Q)) :=
  ⟨objEx_iff_scheme Q, objectsExist_iff_scheme Q, fun _ _ hw h => h.of_covers hw, fun w => scheme_canonOff_iff w Q,
    objEx_iff_split NarrowHost Q, objOn_narrow_iff_scheme Q, objOn_narrow_of_objectsExist,
    fun h => (objEx_iff_split NarrowHost Q).trans (and_iff_right (objOn_narrow_of_objectsExist h))⟩
end GlobalTheory.ObjExCompare
