-- Prove2me | Definitions.hex_16.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebra
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:04:19.685891+00:00
-- url     : https://prove2.me/theorems/16aac1a2-906f-5c71-88a0-4f2755c29bc5
-- title:
--   Divided Power Row Operator Mem Dual Weyl End Subalgebra
-- statement:
--   Definitions and structural lemmas for Divided Power Row Operator Mem Dual Weyl End Subalgebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerRowOperatorMemDualWeylEndSubalgebra.lean

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Theorems.hex_d1.hex_c8.Thm_Formalism_FourierDecayAlt_P_BranchingSystems_Sys_box
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RowDivMem
variable {O : Type} [CommRing O] {N : ℕ}
def wZ (N : ℕ) : Fin N × Fin N → (Fin N → ℤ) := fun v => Pi.single v.1 1
def δ (a b : Fin N) : Fin N → ℤ := Pi.single a 1 - Pi.single b 1
def PSh (a b : Fin N) (u : Fin N → ℤ) (P : Polynomial (MvPolynomial (Fin N × Fin N) O)) : Prop :=
  ∀ j : ℕ, IsWeightedHomogeneous (wZ N) (P.coeff j) (u + (j : ℤ) • δ a b)
def shiftW (a b : Fin N) (k : ℕ) (w : Fin N → ℕ) : Fin N → ℕ :=
  fun c => w c + (if c = a then k else 0) - (if c = b then k else 0)
def box (ν : Fin N → ℕ) : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun _ : Fin N => Finset.range (∑ s, ν s + 1)
end GlobalTheory.RowDivMem
namespace GlobalTheory.GenCoef
open GlobalTheory.RowDivMem
end GlobalTheory.GenCoef


