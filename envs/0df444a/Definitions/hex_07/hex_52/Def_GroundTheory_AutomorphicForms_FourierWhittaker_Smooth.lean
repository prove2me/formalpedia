-- Prove2me | Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
-- name    : GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:56.633761+00:00
-- url     : https://prove2.me/theorems/0752b475-5415-4bf4-8414-31b9bf4856c3
-- title:
--   Smooth
-- statement:
--   Definitions and structural lemmas for Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
structure IsUSmooth (ϕ : AdelicGLn.AdelicGL K n → ℂ) : Prop where
  arch : IsArchSmooth ϕ
  fin : ∃ V : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n),
    ∀ g, ∀ v ∈ V, ϕ (g * finEmb K n v) = ϕ g
  left : IsLeftInvariant ϕ
def rDeriv (Y : archLie K n) (ϕ : AdelicGLn.AdelicGL K n → ℂ) : AdelicGLn.AdelicGL K n → ℂ :=
  fun g => (isExpLieAlgebra K n).rightDeriv Y (archSlice ϕ g) 1
def oneParam (Y : archLie K n) (s : ℝ) : AdelicGLn.AdelicGL K n :=
  infEmb K n ((isExpLieAlgebra K n).expG (s • Y))
def dirMat (k : ℕ) (p : Fin k × BIdx K) : ArchMatrix K n :=
  Matrix.of fun a b => if a.val = p.1.val ∧ b.val = k then latticeBasis K p.2 else 0
def archPt (g : AdelicGLn.AdelicGL K n) : archGroup K n :=
  archEquiv K n (AdelicGLn.prodEquiv K n g).1
def dirY (k : ℕ) (g : AdelicGLn.AdelicGL K n) (p : Fin k × BIdx K) : archLie K n :=
  ⟨(((((archPt g)⁻¹ : archGroup K n) : (ArchMatrix K n)ˣ) : ArchMatrix K n) * dirMat k p *
    (((archPt g : archGroup K n) : (ArchMatrix K n)ˣ) : ArchMatrix K n)), Submodule.mem_top⟩
end FourierWhittaker
end
end GroundTheory.Automorphic


