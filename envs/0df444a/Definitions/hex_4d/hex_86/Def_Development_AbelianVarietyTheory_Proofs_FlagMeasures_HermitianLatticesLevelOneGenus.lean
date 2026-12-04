-- Prove2me | Definitions.hex_4d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticesLevelOneGenus
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticesLevelOneGenus
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:27:44.980494+00:00
-- url     : https://prove2.me/theorems/4d860f98-a8ab-5af1-a759-504a0fbd0dab
-- title:
--   Hermitian Lattices Level One Genus
-- statement:
--   Definitions and structural lemmas for Hermitian Lattices Level One Genus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLatticesLevelOneGenus.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSpanOfLatticeAtPlaceEqForAlmostAllPlacesStatement
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryOfFiniteSupportStatement
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlaceStatement
import Definitions.hex_46.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocallySelfDualOfHermitianLatticeOfLevelStatement
import Definitions.hex_31.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryLatticesOfLevelStatement
import Definitions.hex_47.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G
end GlobalTheory.St.G


