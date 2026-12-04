-- Prove2me | Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:46:51.16417+00:00
-- url     : https://prove2.me/theorems/975bc34f-4211-5964-b0e7-d0105ed8e301
-- title:
--   Unimodular Lattice Local Conj Symm
-- statement:
--   Definitions and structural lemmas for Unimodular Lattice Local Conj Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnimodularLatticeLocalConjSymm.lean

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.GO
noncomputable section
namespace GlobalTheory.GO.UniExt
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end GlobalTheory.GO.UniExt


