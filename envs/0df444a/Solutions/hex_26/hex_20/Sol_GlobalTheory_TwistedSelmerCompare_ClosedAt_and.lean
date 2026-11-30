-- Prove2me | solution 1 for GlobalTheory.TwistedSelmerCompare.ClosedAt.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:58.379197+00:00
-- url     : https://prove2.me/submissions/c0fccc0d-73a9-462b-b418-97e15eb22399

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_c6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepTraceNondegenerateStatement
import Definitions.hex_34.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSSRepOfTraceNondegenerateStatement
import Definitions.hex_4a.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormSpanRepNondegenerateMapRepIffStatement
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicAutomorphismUnique
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompare
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalCoefficientChangeCompareIntegral
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Definitions.hex_48.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SameCharacterCommonExtension
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalHomOfNatCast
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open GlobalTheory GlobalTheory.TwistedSelmerCompare
variable (D : D7)
namespace GlobalTheory.TwistedSelmerCompare
namespace ClosedAt
theorem _root_.solution {𝒞 : FamClass} {P Q : D7 → Prop} (hP : ClosedAt 𝒞 P) (hQ : ClosedAt 𝒞 Q) :
    ClosedAt 𝒞 fun D => P D ∧ Q D := by
  obtain ⟨e, he, h⟩ := Closed.and hP hQ
  refine ⟨e, he, fun eps h1 h2 => (h eps h1 h2).imp fun K hK Fm CH c1 c2 => ?_⟩
  obtain ⟨⟨x1, a1⟩, x2, a2⟩ := hK Fm CH c1 c2
  exact ⟨max x1 x2, fun x hx i => ⟨a1 x (le_of_max_le_left hx) i, a2 x (le_of_max_le_right hx) i⟩⟩
end ClosedAt
end GlobalTheory.TwistedSelmerCompare
