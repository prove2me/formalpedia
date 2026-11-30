-- Prove2me | Definitions.hex_9a.hex_51.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_SegmentRepresentationLit
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_SegmentRepresentationLit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:39:54.745092+00:00
-- url     : https://prove2.me/theorems/9a511a55-300a-5420-a6b0-cd83c64716fe
-- title:
--   Segment Representation Lit
-- statement:
--   Definitions and structural lemmas for Segment Representation Lit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SegmentRepresentations/SegmentRepresentationLit.lean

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
namespace PositivityTheory.Lit1.SegRep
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
end PositivityTheory.Lit1.SegRep
end


