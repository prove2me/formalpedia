-- Prove2me | Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:32:24.767085+00:00
-- url     : https://prove2.me/theorems/2fd1960e-441d-5ed0-a46c-96c15217bab9
-- title:
--   Xi Of Depth2
-- statement:
--   Definitions and structural lemmas for Xi Of Depth2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/XiOfDepth2.lean

import Definitions.hex_fb.hex_f6.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrbPiSingleCast
import Definitions.hex_99.hex_63.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrcFockZeroRight
import Definitions.hex_be.hex_e5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_FsDivMem
import Definitions.hex_a1.hex_85.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LowerTriangularIntegral
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply


set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
def MV (p q w : ℕ) (lam2 : Fin q → ℕ) : AddSubgroup (VQ p q w lam2) :=
  ((weyl ℤ (p + q) (p + q) le_rfl (LD.blockWt p q w lam2)).map (intQ (p + q) (p + q))).toAddSubgroup.comap
    (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype.toAddMonoidHom
def LevZ (p q w : ℕ) (lam2 : Fin q → ℕ) : Submodule ℤ (MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) :=
  Submodule.span ℤ (Set.range fun ω : List (Fin q × Fin q × ℕ) =>
    applyWord ℚ (liftWord p ω) (hw ℚ le_rfl (LD.blockWt p q w lam2)))
def MW (p q w : ℕ) (lam2 : Fin q → ℕ) : AddSubgroup (rationalBlockModuleSetting p q w lam2).W :=
  (LevZ p q w lam2).toAddSubgroup.comap
    (((dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype.comp
      (rationalBlockModuleSetting p q w lam2).W.subtype).toAddMonoidHom)
def DelLR (l : ℕ) (hl : l.Prime) (p q w : ℕ) (lam2 : Fin q → ℕ) : Submodule (Zl l) (rationalBlockModuleSetting p q w lam2).W :=
  locSpan l hl (MW p q w lam2)
def xiOf {p q : ℕ} (ξ : Fin (p + q) → ℤ) : (Fin p ⊕ Fin q → ℤ) →+ ℤ where
  toFun κ := ∑ a, ξ (idx p q a) * κ a
  map_zero' := by simp
  map_add' κ κ' := by simp [mul_add, Finset.sum_add_distrib]
def lamOf (p q w : ℕ) (lam2 : Fin q → ℕ) : Fin p ⊕ Fin q → ℤ := fun a => (LD.blockWt p q w lam2 (idx p q a) : ℤ)
end Formalism.CohomologicalDescent.LR


