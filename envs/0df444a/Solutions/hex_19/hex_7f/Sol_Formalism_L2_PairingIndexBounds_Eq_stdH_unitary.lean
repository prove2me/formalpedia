-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.stdH_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:25:51.398113+00:00
-- url     : https://prove2.me/submissions/13974da7-2ac5-46eb-a096-fd1ccc584abb

import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Matrix
variable (D : D7)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution {N : ℕ} (γ : Matrix (Fin N) (Fin N) D.host.E)
    (hu' : (letI := D.host.cmStar; star γ * γ) = 1) (a b : Fin N → D.host.E) :
    (letI := D.host.cmStar; stdH D.host.E N (γ *ᵥ a) (γ *ᵥ b)) = (letI := D.host.cmStar; stdH D.host.E N a b) := by
  letI := D.host.cmStar
  have key : ∀ v w : Fin N → D.host.E, stdH D.host.E N v w = star v ⬝ᵥ w := fun v w => rfl
  rw [key, key, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, hu', Matrix.vecMul_one]
end Formalism.L2.PairingIndexBounds.Eq
