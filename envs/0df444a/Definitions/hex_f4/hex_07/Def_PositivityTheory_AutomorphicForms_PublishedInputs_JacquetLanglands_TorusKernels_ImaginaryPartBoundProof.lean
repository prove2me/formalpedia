-- Prove2me | Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:20:22.276254+00:00
-- url     : https://prove2.me/theorems/f407dcec-7a98-4992-9016-e7464db21597
-- title:
--   Imaginary Part Bound Proof
-- statement:
--   Definitions and structural lemmas for Imaginary Part Bound Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/ImaginaryPartBoundProof.lean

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
namespace UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
end UpperTheory.Esk.ImaginaryPartBound
namespace UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
end UpperTheory.Esk.ImaginaryPartBound
namespace UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
def W (S0 : Finset Gf) : Set D.Om := (fun x : Gf => (show D.Om from ((x : Gf) : Gf ⧸ D.H))) '' (S0 : Set Gf)
def T (a : Gf) (ω : D.Om) : Set D.Om := {ω3 | ∃ h ∈ D.H, ω3 = (show D.Om from ((D.rep ω * h * a : Gf) : Gf ⧸ D.H))}
def Good (C c Cm : ℝ) (W : Set D.Om) (a : Gf) (q : (D.Cj × D.Om) × D.Xs) : Prop :=
  D.el q.1.1 • q.2 = q.2 ∧ Sg C c q.2 ∧ q.1.2 ∈ W ∧ D.HtY ![0, 1] (q.1.2, q.2) ^ 2 ≤ Cm ∧ D.el q.1.1 • q.1.2 ∈ T D a q.1.2
end UpperTheory.Esk.ImaginaryPartBound
namespace UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
def key (q : (D.Cj × D.Om) × D.Xs) : D.Om × D.Om × (I → Bool) :=
  (q.1.2, D.el q.1.1 • q.1.2, fun v => decide (0 < ((q.2 : X I) v).1.im))
end UpperTheory.Esk.ImaginaryPartBound
namespace UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
end UpperTheory.Esk.ImaginaryPartBound


