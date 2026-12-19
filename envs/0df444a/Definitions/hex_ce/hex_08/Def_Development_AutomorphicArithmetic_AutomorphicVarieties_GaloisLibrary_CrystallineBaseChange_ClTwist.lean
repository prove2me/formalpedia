-- Prove2me | Definitions.hex_ce.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_ClTwist
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_ClTwist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T16:44:18.050267+00:00
-- url     : https://prove2.me/theorems/ce08c624-bebd-5221-9139-731de2162072
-- title:
--   Cl Twist
-- statement:
--   Definitions and structural lemmas for Cl Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/CrystallineBaseChange/ClTwist.lean

import Definitions.hex_90.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_RnStmt
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CongruenceSubgroup UpperHalfPlane ModularForm UpperTheory.V.Af Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm Manifold
namespace UpperTheory.V.Br
def tG (N : ℕ) (u : ℤ) : GL (Fin 2) ℝ := upperRightHom ((u : ℝ) / N)
def tw (N : ℕ) [NeZero N] (k : ℕ) (c : ZMod N → ℂ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ u : ZMod N, c u • f ∣[(k : ℤ)] tG N (u.val : ℤ)
end UpperTheory.V.Br


