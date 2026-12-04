-- Prove2me | Definitions.hex_5d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaCellSemisimplificationGL
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaCellSemisimplificationGL
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T18:09:12.61683+00:00
-- url     : https://prove2.me/theorems/5df0135d-f23f-52da-a59c-499cde91c71e
-- title:
--   Geometric Lemma Cell Semisimplification GL
-- statement:
--   Definitions and structural lemmas for Geometric Lemma Cell Semisimplification GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GeometricLemmaCellSemisimplificationGL.lean

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_ff.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducibleStatement
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorProductDeterminesFactorClassesStatement
import Definitions.hex_42.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLeviStatement
import Definitions.hex_23.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelativeJacquetFunctorPiTensorEquivStatement
import Definitions.hex_19.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensorStatement
import Definitions.hex_b4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorDoublyIndexedSwapBlocksEquivStatement
import Definitions.hex_53.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultNormalisedInductionExactStatement
import Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorSmoothRepsExactEachFactorStatement
import Definitions.hex_47.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdditiveFamilyFunctionDeterminedConstituentsStatement
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JHMult
open scoped TensorProduct
namespace GlobalTheory.SmGL.CellSemis
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def relIndEquiv {α β : Type} [Fintype α] [Fintype β] [LinearOrder β] {m : α → Type}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {c : α → β → Type} [∀ i j, Fintype (c i j)]
    [∀ i j, DecidableEq (c i j)] (f : ∀ i, (Σ j, c i j) ≃ m i) {V W : Type} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (∀ i, Levi k (c i)) V}
    {σ : Representation ℂ (∀ i, Levi k (c i)) W} (φ : ρ.Equiv σ) : (relInd f ρ).Equiv (relInd f σ) :=
  GlobalTheory.LocGL.equivOfBijective (smIndMap (compMap (twistMap φ.toIntertwiningMap _) _))
    (Function.bijective_iff_has_inverse.2
      ⟨smIndMap (compMap (twistMap φ.symm.toIntertwiningMap _) _),
        fun F => Subtype.ext (Subtype.ext (funext fun x => φ.symm_apply_apply (F.1.1 x))),
        fun F => Subtype.ext (Subtype.ext (funext fun x => φ.apply_symm_apply (F.1.1 x)))⟩)
end GlobalTheory.SmGL.CellSemis


