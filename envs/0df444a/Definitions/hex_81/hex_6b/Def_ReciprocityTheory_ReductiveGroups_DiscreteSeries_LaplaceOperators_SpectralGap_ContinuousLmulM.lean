-- Prove2me | Definitions.hex_81.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousLmulM
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousLmulM
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:52:24.558427+00:00
-- url     : https://prove2.me/theorems/816ba3dc-d1be-4d30-9498-665e572bb9d1
-- title:
--   Continuous Lmul M
-- statement:
--   Definitions and structural lemmas for Continuous Lmul M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousLmulM.lean

import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_20.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_Groups
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace ReciprocityTheory.ChartRestriction.DS.Lap
def ptsOf {k r : ℕ} (U : Set (Mat k r)) : Set (Formalism.QuantumDeterminants.Mt k r) := {x | Matrix.of x ∈ U}
def ptsGroup {k r : ℕ} {U : Set (Mat k r)} (hU : Formalism.FourierDecayAlt.B2.IsClosedSubgroup U) : Group (ptsOf U) where
  mul a b := ⟨(Matrix.of a.1 * Matrix.of b.1 : Mat k r), hU.mul_mem (Matrix.of a.1) a.2 (Matrix.of b.1) b.2⟩
  one := ⟨(1 : Mat k r), hU.one_mem⟩
  inv a := ⟨((Matrix.of a.1)⁻¹ : Mat k r), hU.inv_mem (Matrix.of a.1) a.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc (Matrix.of a.1) (Matrix.of b.1) (Matrix.of c.1))
  one_mul a := Subtype.ext (Matrix.one_mul (Matrix.of a.1))
  mul_one a := Subtype.ext (Matrix.mul_one (Matrix.of a.1))
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul (Matrix.of a.1) (hU.unit (Matrix.of a.1) a.2))
end ReciprocityTheory.ChartRestriction.DS.Lap


