-- Prove2me | Definitions.hex_21.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnnihilatorSubsetCompact
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnnihilatorSubsetCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T08:23:37.304176+00:00
-- url     : https://prove2.me/theorems/21d10b62-541a-50d9-91cd-207d118a9b92
-- title:
--   Annihilator Subset Compact
-- statement:
--   Definitions and structural lemmas for Annihilator Subset Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AnnihilatorSubsetCompact.lean

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOneStatement
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceAnnihilatorRelativelyCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PosLinVec
end GlobalTheory.PosLinVec


