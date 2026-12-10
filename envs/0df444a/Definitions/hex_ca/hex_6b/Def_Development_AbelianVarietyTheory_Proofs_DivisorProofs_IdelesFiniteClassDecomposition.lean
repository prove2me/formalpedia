-- Prove2me | Definitions.hex_ca.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecomposition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T14:46:57.531661+00:00
-- url     : https://prove2.me/theorems/ca6bdbc1-7e4e-500a-8432-9992a0510198
-- title:
--   Ideles Finite Class Decomposition
-- statement:
--   Definitions and structural lemmas for Ideles Finite Class Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesFiniteClassDecomposition.lean

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowNormOneIdeleEqPrincipalMulIntegralUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
noncomputable section
namespace GlobalTheory.ClassCover
variable {L : Type} [Field L] [NumberField L]
def toIdeles : (FiniteAdeleRing (𝓞 L) L)ˣ →* Neutral.B1.Ideles L :=
  Units.map (MonoidHom.inr (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L))
end GlobalTheory.ClassCover


