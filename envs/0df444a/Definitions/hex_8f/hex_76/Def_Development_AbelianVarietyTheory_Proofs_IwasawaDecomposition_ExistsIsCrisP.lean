-- Prove2me | Definitions.hex_8f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCrisP
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCrisP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:47:39.344849+00:00
-- url     : https://prove2.me/theorems/8f763459-e894-5a46-9729-5748e381b436
-- title:
--   Exists Is Cris P
-- statement:
--   Definitions and structural lemmas for Exists Is Cris P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsCrisP.lean

import Mathlib
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_bd.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfKernelPowerClosed
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
namespace GlobalTheory.MemLoc.CrisMap
variable (l : ℕ) [Fact l.Prime]
noncomputable def gA (n : ℕ) : Per.Ainf l →+* Per.AinfP l ⧸ Per.kerP l ^ n :=
  (Ideal.Quotient.mk _).comp (algebraMap (Per.Ainf l) (Per.AinfP l))
noncomputable def fD (n : ℕ) : Per.Acris0 l →+* Per.AinfP l ⧸ Per.kerP l ^ n :=
  (Ideal.Quotient.mk _).comp (Per.Acris0 l).val.toRingHom
end GlobalTheory.MemLoc.CrisMap


