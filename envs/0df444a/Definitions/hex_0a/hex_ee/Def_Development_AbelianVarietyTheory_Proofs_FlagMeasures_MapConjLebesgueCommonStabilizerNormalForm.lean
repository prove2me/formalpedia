-- Prove2me | Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:24:33.413367+00:00
-- url     : https://prove2.me/theorems/0aee1bb5-4be5-5541-a18b-920f63d8aadd
-- title:
--   Map Conj Lebesgue Common Stabilizer Normal Form
-- statement:
--   Definitions and structural lemmas for Map Conj Lebesgue Common Stabilizer Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapConjLebesgueCommonStabilizerNormalForm.lean

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
def shearInv (j : ℕ) (β : Fin r → ℕ) (x : UTin β → ℂ) : UTin β → ℂ := fun p =>
  if p.1.1.1.val < j then -(upperIn β x)⁻¹ p.1.1.1 p.1.1.2 else x p
def HasBlocks (g : Mat k r) (D Y Z : Matrix (Fin r) (Fin r) ℂ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Prop :=
  (∀ a b, g (eI k r a) (eI k r b) = D a b) ∧ (∀ a n, g (eI k r a) (wI k r n) = 0) ∧
  (∀ a b, g (eI k r a) (esI k r b) = Y a b) ∧ (∀ n b, g (wI k r n) (eI k r b) = 0) ∧
  (∀ m n, g (wI k r m) (wI k r n) = M m n) ∧ (∀ n b, g (wI k r n) (esI k r b) = 0) ∧
  (∀ a b, g (esI k r a) (eI k r b) = Z a b) ∧ (∀ a n, g (esI k r a) (wI k r n) = 0) ∧
  (∀ a b, g (esI k r a) (esI k r b) = D a b)
section
variable (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))
end
def Fj (r j : ℕ) : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun a => if j ≤ a.val then 1 else 0
end GlobalTheory.Amp.RConj


