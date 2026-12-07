-- Prove2me | Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIwasawaMajorantFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIwasawaMajorantFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T20:55:14.98905+00:00
-- url     : https://prove2.me/theorems/d0ee503a-1543-590d-b741-fd983193d897
-- title:
--   Archimedean Iwasawa Majorant Frame
-- statement:
--   Definitions and structural lemmas for Archimedean Iwasawa Majorant Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanIwasawaMajorantFrame.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicColumnsRingIsoComplex
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open Formalism.UG (cT bc)
namespace GlobalTheory.IwArchLine
end GlobalTheory.IwArchLine


