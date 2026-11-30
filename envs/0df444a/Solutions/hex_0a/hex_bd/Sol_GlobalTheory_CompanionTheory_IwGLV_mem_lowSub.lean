-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.mem_lowSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:48.22698+00:00
-- url     : https://prove2.me/submissions/5161c40e-6873-4af0-9640-1d4d6ae9076a

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution {g : GL (Fin n) L} : g ∈ lowSub ↔ IsLowUniM g :=
  ⟨fun h => ⟨fun _ _ hij => h.1 hij, h.2⟩, fun h => ⟨fun i j hij => h.1 i j hij, h.2⟩⟩
end GlobalTheory.CompanionTheory.IwGLV
