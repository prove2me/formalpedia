-- Prove2me | Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T09:11:16.189059+00:00
-- url     : https://prove2.me/theorems/fcb13c15-682e-4fb6-9ab2-e7ca300a507b
-- title:
--   Diamond Comm Distinct Places
-- statement:
--   Definitions and structural lemmas for Diamond Comm Distinct Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiamondCommDistinctPlaces.lean

import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Gen
variable {D : D7} {u : D.what₂.Word}
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end


