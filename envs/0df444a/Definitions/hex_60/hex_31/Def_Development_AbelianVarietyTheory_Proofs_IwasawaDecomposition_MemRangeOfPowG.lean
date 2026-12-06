-- Prove2me | Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRangeOfPowG
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRangeOfPowG
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:44:55.318876+00:00
-- url     : https://prove2.me/theorems/60312f88-e584-5ee6-b051-5e7ad74b7452
-- title:
--   Mem Range Of Pow G
-- statement:
--   Definitions and structural lemmas for Mem Range Of Pow G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemRangeOfPowG.lean

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_1d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NoRamifiedNorm
import Definitions.hex_69.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeUOperatorRationalInvertibleRamifiedFormsStatement
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DGamDvdOfMinkMult
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_LevelHecke_Main_herm
import Theorems.hex_40.hex_9b.Thm_GlobalTheory_Mem_ErrTies_exists_errX
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Top.ColOwe
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def levOf (C : ColsTiedSym D) : LevelData D := C.herm.base.lev0
def formsOf (C : ColsTiedSym D) (u : D.what₂.Word) : Forms0 D u := (C.forms u).to0
def errOf (H : Formalism.L2.Herm.ColsHermS D) : ErrX D := (GlobalTheory.Mem.ErrTies.exists_errX D H).choose
end GlobalTheory.Mem.Top.ColOwe
end


