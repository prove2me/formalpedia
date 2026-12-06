-- Prove2me | Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PLocPrjGOfNotMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PLocPrjGOfNotMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:02:05.265495+00:00
-- url     : https://prove2.me/theorems/24f83bb7-2ab7-5fb1-90fd-61642201ab70
-- title:
--   PLoc Prj GOf Not Mem
-- statement:
--   Definitions and structural lemmas for PLoc Prj GOf Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PLocPrjGOfNotMem.lean

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_30.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnitaryGroupIsoGlStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.EulerTw.Transport
open GlobalTheory.BCT
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
end GlobalTheory.EulerTw.Transport
namespace GlobalTheory.EulerTw.Transport
open GlobalTheory.BCT GlobalTheory.TwOrbConj
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
end GlobalTheory.EulerTw.Transport
namespace GlobalTheory.EulerTw.Transport
open GlobalTheory.BCT GlobalTheory.TwOrbConj
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
def dcMap (e : G ≃ₜ* H) (T K : Subgroup G) (T' K' : Subgroup H) :
    DoubleCoset.Quotient (T : Set G) (K : Set G) → DoubleCoset.Quotient (T' : Set H) (K' : Set H) :=
  fun q => DoubleCoset.mk T' K' (e (Quotient.out q))
end GlobalTheory.EulerTw.Transport
namespace GlobalTheory.EulerTw.Transport
open GlobalTheory.BCT GlobalTheory.TwOrbConj
end GlobalTheory.EulerTw.Transport
namespace GlobalTheory.EulerTw.Inert
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end GlobalTheory.EulerTw.Inert
namespace GlobalTheory.EulerTw.Inert
open GlobalTheory.EulerTw
end GlobalTheory.EulerTw.Inert


