-- Prove2me | solution 1 for GlobalTheory.MemLoc.Model.isLogA_sigA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:31:53.431202+00:00
-- url     : https://prove2.me/submissions/9d714c5d-21c7-483e-8a10-adf7e258c7c3

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_MemLoc_Model_isLogA_extends
import Theorems.hex_79.hex_27.Thm_GlobalTheory_CrisMaps_sigA_extends
import Theorems.hex_1b.hex_c8.Thm_GlobalTheory_RingIface_sigA_teich
import Theorems.hex_14.hex_bb.Thm_TeichmullerAction_Bridge_sigA_teich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.Model
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.Model
theorem _root_.solution (g : Per.Gq l) {e : Per.Fl l} {y : Per.Acris l} (hy : IsLogA e y) :
    IsLogA (Per.σF g e) (sigA g y) :=
  isLogA_extends (GlobalTheory.CrisMaps.sigA_extends g) (GlobalTheory.RingIface.sigA_teich l g e) hy
end GlobalTheory.MemLoc.Model
