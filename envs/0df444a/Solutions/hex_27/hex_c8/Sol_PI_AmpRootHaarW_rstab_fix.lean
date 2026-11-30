-- Prove2me | solution 1 for PI.AmpRootHaarW.rstab_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:28:59.946614+00:00
-- url     : https://prove2.me/submissions/42b27d36-f6ba-4bc5-8c2f-c1cf73a29aad

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Theorems.hex_40.hex_24.Thm_PI_AmpRootHaarW_nset_fix
import Theorems.hex_90.hex_41.Thm_PI_AmpRootHaarW_cap_zero
import Theorems.hex_bc.hex_98.Thm_PI_AmpRootCommon_uh_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
namespace PI.AmpRootHaarW
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {g a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UH (Hpk k r)) {p : Point ℂ (r + 1)}
    (hP : ZhatO k r z z' g = ptMat p) (ha : a ∈ RStab k r g) {v : Fin (2 * r + k + 1) → ℂ}
    (h1 : ∀ b : Fin r, v (esI k r b) = 0) (h2 : ∀ b : Fin r, (g⁻¹ *ᵥ v) (esI k r b) = 0) : a *ᵥ v = v := by
  have hgg : g * g⁻¹ = 1 := uh_mul_inv hg
  have hd1 : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → (a *ᵥ v - v) i = 0 := by
    intro i hi
    rw [Pi.sub_apply, nset_fix ha.1 h1 i hi, sub_self]
  have hd2 : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → (g⁻¹ *ᵥ (a *ᵥ v - v)) i = 0 := by
    intro i hi
    have e : g⁻¹ *ᵥ (a *ᵥ v) = (g⁻¹ * a * g) *ᵥ (g⁻¹ *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (g⁻¹ * a), hgg, Matrix.mul_one]
    rw [Matrix.mulVec_sub, Pi.sub_apply, e, nset_fix ha.2 h2 i hi, sub_self]
  exact sub_eq_zero.mp (cap_zero hz hg hP hd1 hd2)
end PI.AmpRootHaarW
