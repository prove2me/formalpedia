-- Prove2me | Definitions.hex_09.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinates
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:40:46.589884+00:00
-- url     : https://prove2.me/theorems/09429267-cfcc-5f3f-813b-7b35512a256a
-- title:
--   Adelic Relation Classes Coordinates
-- statement:
--   Definitions and structural lemmas for Adelic Relation Classes Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicRelationClassesCoordinates.lean

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.HAt
open scoped TensorProduct
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {D : D7}
end Gen
end GlobalTheory.Mem.Col2.HAt


