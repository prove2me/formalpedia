-- Prove2me | solution 1 for GlobalTheory.PrimLift.SphericalEisensteinCover.mem_graph_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:39:52.301554+00:00
-- url     : https://prove2.me/submissions/b4840c85-5577-49e0-aa2d-26707fd61195

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_f0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PrimLift
open GlobalTheory GlobalTheory.PrimLift GlobalTheory.PrimLift.SphericalEisensteinCover
variable {X : Type} [TopologicalSpace X] {P : Set X → (X → ℂ) → Prop}
namespace GlobalTheory.PrimLift.SphericalEisensteinCover
theorem _root_.solution {O : Set X} {g : X → ℂ} (e : Etale P) :
    e ∈ (fun y => Etale.mk P y (g y)) '' O ↔ Etale.proj P e ∈ O ∧ e.val = g (Etale.proj P e) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Etale.proj P e, h1, ?_⟩
    show Etale.mk P _ (g _) = e
    rw [← h2]
    rfl
end GlobalTheory.PrimLift.SphericalEisensteinCover
