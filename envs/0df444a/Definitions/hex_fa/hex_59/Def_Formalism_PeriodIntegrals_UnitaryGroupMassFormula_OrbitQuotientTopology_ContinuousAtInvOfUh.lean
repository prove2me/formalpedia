-- Prove2me | Definitions.hex_fa.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfUh
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:16:01.582487+00:00
-- url     : https://prove2.me/theorems/fa59af1c-9590-5da0-a0e2-001330ef99bc
-- title:
--   Continuous At Inv Of Uh
-- statement:
--   Definitions and structural lemmas for Continuous At Inv Of Uh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitQuotientTopology/ContinuousAtInvOfUh.lean

import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Theorems.hex_35.hex_94.Thm_PI_AmpOrbQuot_isClosed_RStab
import Theorems.hex_34.hex_94.Thm_PI_AmpOrbQuot_rstab_inv
import Theorems.hex_95.hex_8a.Thm_PI_AmpOrbQuot_rstab_mul
import Theorems.hex_94.hex_5d.Thm_PI_AmpOrbQuot_rstab_one
import Theorems.hex_52.hex_01.Thm_PI_AmpRootCommon_uh_inv_mul
import Theorems.hex_6a.hex_94.Thm_PI_AmpRootCommon_uh_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure Topology
open scoped ENNReal
noncomputable section
namespace PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
theorem det_ne_of_uh {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (ha : a ∈ UH (Hpk k r)) :
    a.det ≠ 0 := by
  exact (Matrix.isUnit_det_of_left_inverse (uh_left ha)).ne_zero
theorem continuousAt_inv_of_uh {a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (ha : a ∈ UH (Hpk k r)) : ContinuousAt (Inv.inv : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → _) a := by
  refine continuousAt_matrix_inv a ?_
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (det_ne_of_uh ha)
def RS (k r : ℕ) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Set (Mt k r) :=
  {x | Matrix.of x ∈ RStab k r g}
theorem isClosed_RS (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : IsClosed (RS k r g) := IsClosed.preimage (f := fun x : Mt k r => Matrix.of x) continuous_id (isClosed_RStab g)
abbrev RT (k r : ℕ) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Type := RS k r g
section Grp
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} [hg : Fact (g ∈ UH (Hpk k r))]
def toM (x : RT k r g) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ := Matrix.of x.1
theorem toM_mem (x : RT k r g) : toM x ∈ RStab k r g := x.2
theorem toM_inj {x y : RT k r g} (h : toM x = toM y) : x = y := Subtype.ext (Matrix.of.injective h)
instance : Mul (RT k r g) := ⟨fun x y => ⟨fun i j => (toM x * toM y) i j, rstab_mul hg.out x.2 y.2⟩⟩
instance : One (RT k r g) := ⟨⟨fun i j => (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) i j, rstab_one hg.out⟩⟩
instance : Inv (RT k r g) := ⟨fun x => ⟨fun i j => (toM x)⁻¹ i j, rstab_inv hg.out x.2⟩⟩
theorem toM_mul (x y : RT k r g) : toM (x * y) = toM x * toM y := rfl
theorem toM_one : toM (1 : RT k r g) = 1 := rfl
theorem toM_inv (x : RT k r g) : toM x⁻¹ = (toM x)⁻¹ := rfl
instance instGroupRT : Group (RT k r g) where
  mul_assoc x y z := toM_inj (by rw [toM_mul, toM_mul, toM_mul, toM_mul, Matrix.mul_assoc])
  one_mul x := toM_inj (by rw [toM_mul, toM_one, Matrix.one_mul])
  mul_one x := toM_inj (by rw [toM_mul, toM_one, Matrix.mul_one])
  inv_mul_cancel x := toM_inj (by rw [toM_mul, toM_inv, toM_one, uh_inv_mul (toM_mem x).1.1])
theorem continuous_toM : Continuous (toM : RT k r g → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) := continuous_subtype_val
instance : IsTopologicalGroup (RT k r g) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_toM.comp continuous_fst).matrix_mul (continuous_toM.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.2 fun x => ?_
    exact (continuousAt_inv_of_uh (toM_mem x).1.1).comp continuous_toM.continuousAt
instance : LocallyCompactSpace (RT k r g) := (isClosed_RS g).locallyCompactSpace
end Grp
section Meas
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} {μR : Measure (Mt k r)}
end Meas
end PI.AmpOrbQuot


