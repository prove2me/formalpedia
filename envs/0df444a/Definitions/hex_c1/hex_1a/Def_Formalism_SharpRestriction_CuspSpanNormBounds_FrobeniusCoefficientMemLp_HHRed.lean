-- Prove2me | Definitions.hex_c1.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHRed
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHRed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:10:22.240046+00:00
-- url     : https://prove2.me/theorems/c11a9340-a2d6-4c69-a838-2bbb34701243
-- title:
--   HHRed
-- statement:
--   Definitions and structural lemmas for HHRed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/HHRed.lean

import Definitions.hex_63.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Definitions.hex_4c.hex_e0.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_CoveringOfTransferenceVariant
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.MainNotions.S.Pv.HH
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
def rho0 : ℝ := Real.sqrt (finrank ℚ D.host.E) * D.host.rdE
def boxS : Set D.host.E := {x | ∀ τ, ‖embS D τ x‖ ≤ rho0 D}
def liftO {N : ℕ} (n : Matrix (Fin N) (Fin N) D.host.E) (h : ∀ i j, n i j ∈ intS D) :
    Matrix (Fin N) (Fin N) (𝓞 D.host.E) :=
  fun i j => ⟨n i j, h i j⟩
end Formalism.MainNotions.S.Pv.HH
end


