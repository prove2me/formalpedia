-- Prove2me | Definitions.hex_11.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:02:47.75355+00:00
-- url     : https://prove2.me/theorems/1113487e-1ecf-5beb-8196-ccdb5e5bd61e
-- title:
--   Lattice Unitary Normal Form
-- statement:
--   Definitions and structural lemmas for Lattice Unitary Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeUnitaryNormalForm.lean

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
noncomputable section
namespace GlobalTheory.ThKUTrCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThKUTrCont


