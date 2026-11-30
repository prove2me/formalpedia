-- Prove2me | Definitions.hex_ab.hex_b6.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_IrreducibleSegments_SegmentRepresentationLit
-- name    : CompanionTheory_AutomorphicTheory_SegmentRepresentations_IrreducibleSegments_SegmentRepresentationLit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:59:19.359337+00:00
-- url     : https://prove2.me/theorems/abb69a9e-6c7a-5e33-bd6f-5ab72a8cac6c
-- title:
--   Segment Representation Lit
-- statement:
--   Definitions and structural lemmas for Segment Representation Lit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/SegmentRepresentations/IrreducibleSegments/SegmentRepresentationLit.lean

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published
namespace CompanionTheory.Lit1.SegRep
set_option synthInstance.maxHeartbeats 400000 in

def SegmentRepresentationLit : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (d l : ℕ), 0 < d → 0 < l → ∀ σ : IrrRep (GL (Fin d) k), IsCuspidal σ.ρ →
      ∃ Z : Subrepresentation (multiProd (consecBlocks l d) (segTerm σ.ρ l)),
        Z.toSubmodule = ⨆ (S : Subrepresentation (multiProd (consecBlocks l d) (segTerm σ.ρ l)))
            (_ : S.toRepresentation.IsIrreducible), S.toSubmodule ∧
        Z.toRepresentation.IsIrreducible ∧
        HasFiniteLength (jac (consecBlocks l d) Z.toRepresentation) ∧
        ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
          (τ : Representation ℂ (Levi k (fun _ : Fin l => Fin d)) W), τ.IsIrreducible →
          jhMult τ (jac (consecBlocks l d) Z.toRepresentation) = jhMult τ (piTensor (segTerm σ.ρ l))
end CompanionTheory.Lit1.SegRep
end


