-- Prove2me | Definitions.hex_43.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HatKMConjImp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HatKMConjImp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:13:39.467138+00:00
-- url     : https://prove2.me/theorems/43f7a338-df48-54cd-87f1-1c29ba93f594
-- title:
--   Hat KMConj Imp
-- statement:
--   Definitions and structural lemmas for Hat KMConj Imp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HatKMConjImp.lean

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UCls.KGrp
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
end GlobalTheory.UCls.KGrp


