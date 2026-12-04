-- Prove2me | Definitions.hex_5b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryLocalPointLatticeGraphNormIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryLocalPointLatticeGraphNormIdentity
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T19:14:48.544223+00:00
-- url     : https://prove2.me/theorems/5bee1847-9ab4-5764-b061-56c4dfd13fdf
-- title:
--   Unitary Local Point Lattice Graph Norm Identity
-- statement:
--   Definitions and structural lemmas for Unitary Local Point Lattice Graph Norm Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryLocalPointLatticeGraphNormIdentity.lean

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaSplitPlaceStatement
import Definitions.hex_6c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaInertPlaceStatement
import Definitions.hex_27.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetSplitPlaceLatticeIntersectionStatement
import Definitions.hex_62.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoublingNormDetInertPlaceLatticeLengthStatement
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
namespace GlobalTheory.GraphNorm
end GlobalTheory.GraphNorm
end


