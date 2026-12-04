-- Prove2me | Definitions.hex_ac.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianSideClassesEqFormClasses
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianSideClassesEqFormClasses
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:41:03.194166+00:00
-- url     : https://prove2.me/theorems/ac7dd8ff-cb4d-5c60-865a-4dcca5d9cbe8
-- title:
--   Hermitian Side Classes Eq Form Classes
-- statement:
--   Definitions and structural lemmas for Hermitian Side Classes Eq Form Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianSideClassesEqFormClasses.lean

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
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
noncomputable section
namespace GlobalTheory.Mem.Col2.HAt
section GenP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open scoped TensorProduct
end GenP
section Tr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open scoped TensorProduct
end Tr
end GlobalTheory.Mem.Col2.HAt


