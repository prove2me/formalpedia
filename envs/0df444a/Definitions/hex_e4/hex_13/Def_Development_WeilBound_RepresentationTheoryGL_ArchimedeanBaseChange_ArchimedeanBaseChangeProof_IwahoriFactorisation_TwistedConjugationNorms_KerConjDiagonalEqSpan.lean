-- Prove2me | Definitions.hex_e4.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_KerConjDiagonalEqSpan
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_KerConjDiagonalEqSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:47:16.283484+00:00
-- url     : https://prove2.me/theorems/e413a64c-331c-5a03-bf6b-bb5f81b7b45c
-- title:
--   Ker Conj Diagonal Eq Span
-- statement:
--   Definitions and structural lemmas for Ker Conj Diagonal Eq Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/TwistedConjugationNorms/KerConjDiagonalEqSpan.lean

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_37.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetChangeOfBasesStatement
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap
section Lin
variable {K : Type} [Field K] {n : ℕ}
def revOn (S : Finset (Fin n)) (hS : ∀ i ∈ S, Fin.rev i ∈ S) : Equiv.Perm S where
  toFun i := ⟨Fin.rev i.1, hS _ i.2⟩
  invFun i := ⟨Fin.rev i.1, hS _ i.2⟩
  left_inv i := Subtype.ext (Fin.rev_rev _)
  right_inv i := Subtype.ext (Fin.rev_rev _)
end Lin
section Ord
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Ord
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end PositivityTheory.Rg.Bc.ArchbcB.B.M4.Kap


