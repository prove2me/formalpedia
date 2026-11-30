-- Prove2me | Definitions.hex_53.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigIdxFiniteTypesCOf
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigIdxFiniteTypesCOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:05:39.764603+00:00
-- url     : https://prove2.me/theorems/53e476bd-3444-5e06-b905-dbdcd933ddb9
-- title:
--   Eig Idx Finite Types COf
-- statement:
--   Definitions and structural lemmas for Eig Idx Finite Types COf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigIdxFiniteTypesCOf.lean

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
namespace GlobalTheory
def eigIdxFiniteTypes (D : D7) (X : DivX D) : EigIdx D X where
  Pi := D.what₂.FT
  fin := D.what₂.instFT
  dec := D.what₂.instFTd
  cOf := id
  lam_const := by
    intro j _ π π' e _ _ h
    have h' : π = π' := h
    rw [h']
end GlobalTheory


