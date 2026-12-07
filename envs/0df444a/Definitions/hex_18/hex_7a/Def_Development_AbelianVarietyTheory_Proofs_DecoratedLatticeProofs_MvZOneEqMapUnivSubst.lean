-- Prove2me | Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MvZOneEqMapUnivSubst
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MvZOneEqMapUnivSubst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:14.835592+00:00
-- url     : https://prove2.me/theorems/187a84af-5d37-540e-9078-f1d35ed2181c
-- title:
--   Mv ZOne Eq Map Univ Subst
-- statement:
--   Definitions and structural lemmas for Mv ZOne Eq Map Univ Subst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MvZOneEqMapUnivSubst.lean

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentitiesStatement
import Definitions.hex_13.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweSpanFamiliesOfPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.KJAvg
def univSubst {ι : Type} [Fintype ι] {a b : ℕ} (P : FP ι a b) :
    MvPolynomial (ι × Fin b × Fin a) (MvPolynomial (ι × Fin a × Fin a) ℂ) :=
  aeval (fun v => ∑ j, C (X (v.1, v.2.2, j)) * X (v.1, v.2.1, j)) P
section
variable {ι : Type} [Fintype ι] {a : ℕ} {K : Type} [Group K] [TopologicalSpace K]
  {r : K → ι → Matrix (Fin a) (Fin a) ℂ}
end
end GlobalTheory.KJAvg


