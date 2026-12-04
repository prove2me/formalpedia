-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinLeviPf.Hm_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:43:43.020151+00:00
-- url     : https://prove2.me/submissions/bc0eca7e-6c3e-456c-989c-424a11322cb2

import Mathlib
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Theorems.hex_56.hex_66.Thm_Formalism_L2_SG_Pf_FinLeviPf_PW_f
import Theorems.hex_66.hex_a1.Thm_Formalism_L2_SG_Pf_FinLeviPf_Hm_fix
import Theorems.hex_19.hex_81.Thm_Formalism_L2_SG_Pf_Level_Hm_fix
import Theorems.hex_d4.hex_5c.Thm_Formalism_L2_SG_Pf_Level_PW_f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open scoped TensorProduct
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinLeviPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}
variable {G G' : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)}
namespace Formalism.L2.SG.Pf.FinLeviPf
theorem _root_.solution (a : Fin D.R.rS) : Hm X u G *ᵥ fA X a = fA X a := by
  exact Hm_fix _ (PW_f X u a)
end Formalism.L2.SG.Pf.FinLeviPf
