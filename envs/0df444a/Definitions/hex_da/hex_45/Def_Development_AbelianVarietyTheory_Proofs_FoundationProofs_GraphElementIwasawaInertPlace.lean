-- Prove2me | Definitions.hex_da.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaInertPlace
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaInertPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:31:19.945797+00:00
-- url     : https://prove2.me/theorems/da452ab3-e5fd-5ba4-9bd7-c4a1ca05dfb7
-- title:
--   Graph Element Iwasawa Inert Place
-- statement:
--   Definitions and structural lemmas for Graph Element Iwasawa Inert Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GraphElementIwasawaInertPlace.lean

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
noncomputable section
namespace GlobalTheory.InertIwasawaGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.InertIwasawaGen


