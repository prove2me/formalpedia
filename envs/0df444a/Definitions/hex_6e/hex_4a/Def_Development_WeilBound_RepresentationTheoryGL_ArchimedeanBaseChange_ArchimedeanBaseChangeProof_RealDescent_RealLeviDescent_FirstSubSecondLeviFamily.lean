-- Prove2me | Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:10:27.675265+00:00
-- url     : https://prove2.me/theorems/6e4a3de6-07f9-56c1-9196-ac363d9eea2a
-- title:
--   First Sub Second Levi Family
-- statement:
--   Definitions and structural lemmas for First Sub Second Levi Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean

import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
section Intw
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : V →ₗ[ℂ] W)
def Intw (f : Module.End ℂ V) (g : Module.End ℂ W) : Prop := ∀ x, g (π x) = π (f x)
variable {π}
end Intw
def qOp {V : Type} [AddCommGroup V] [Module ℂ V] (B : Submodule ℂ V) (f : Module.End ℂ V) : Module.End ℂ (V ⧸ B) :=
  open Classical in if h : B ≤ B.comap f then B.mapQ B f h else 0
section Chains
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Chains
end PositivityTheory.RgBcC.RealD


