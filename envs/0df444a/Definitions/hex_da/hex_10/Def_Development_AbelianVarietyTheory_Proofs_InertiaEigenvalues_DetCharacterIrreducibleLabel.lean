-- Prove2me | Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T21:03:25.618806+00:00
-- url     : https://prove2.me/theorems/da10fb94-813c-4817-8650-7ced7085916f
-- title:
--   Det Character Irreducible Label
-- statement:
--   Definitions and structural lemmas for Det Character Irreducible Label, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetCharacterIrreducibleLabel.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GLq.LabelDet
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Formalism.CyclotomicNorms Polynomial
open scoped Classical ComplexOrder
variable {g : ℕ} [hg : Fact g.Prime]
def PosMul (χ : (ZMod g)ˣ →* ℂˣ) {n : ℕ} (F : Gn g n → ℂ) : Prop :=
  ∃ r : Gn g n → ℂ, (∀ x, 0 ≤ r x) ∧ 0 < r 1 ∧
    ∀ x, F x = r x * ((χ (Matrix.GeneralLinearGroup.det x) : ℂˣ) : ℂ)
end GlobalTheory.GLq.LabelDet


