-- Prove2me | Definitions.hex_3e.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfEcut
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfEcut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:28.654796+00:00
-- url     : https://prove2.me/theorems/3e8f35b4-96f0-4c31-b5ba-3f32dd495cf7
-- title:
--   Pf Ecut
-- statement:
--   Definitions and structural lemmas for Pf Ecut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfEcut.lean

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
namespace UpperTheory.Esk.TruncationKernelLemmas
open UpperTheory.Esk
def iN : P := ⟨-Complex.I, by simp⟩
def bs {I : Type} (e : I → Bool) : X I := fun v => if e v then iP else iN
open Classical in

def uX {I : Type} [Fintype I] (z : X I) : ℝ := ∑ e : I → Bool, Kap (fun _ => 4) (bs e) z
end UpperTheory.Esk.TruncationKernelLemmas


