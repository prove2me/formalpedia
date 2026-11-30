-- Prove2me | Definitions.hex_71.hex_7e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_TopEig
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_TopEig
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:05.515456+00:00
-- url     : https://prove2.me/theorems/717e3d19-7fe3-56f7-b5aa-2eb7c67deffe
-- title:
--   Top Eig
-- statement:
--   Definitions and structural lemmas for Top Eig, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/AffineGLForms/TopEig.lean

import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
namespace PositivityTheory.Affgl.TopEig
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def Jc (c : (E →+* ℂ) → ℂ → ℂ) : Set (Module.End ℂ (Sm E a)) :=
  {z | ∃ τ u, z = cap τ u - c τ u • (1 : Module.End ℂ (Sm E a))}
end PositivityTheory.Affgl.TopEig


