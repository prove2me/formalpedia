-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.hA_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:43:33.470705+00:00
-- url     : https://prove2.me/submissions/8f1833b1-b357-40c0-b6c0-f36fd5cdfcb1

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_29.hex_92.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_mem
import Theorems.hex_6e.hex_ca.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_inclE_mem
import Theorems.hex_27.hex_0b.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_add_left
import Theorems.hex_5e.hex_ee.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_smul_left
import Theorems.hex_3e.hex_05.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_incl
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_e7.hex_b7.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution {u v : VA I} (hu : u ∈ I.Lf) (hv : v ∈ I.Lf) : hA I u v ∈ IntAf I.F I.E := by
  have gen : ∀ x ∈ I.L, ∀ y ∈ I.L, hA I (incl I x) (incl I y) ∈ IntAf I.F I.E := by
    intro x hx y hy
    rw [hA_incl]
    exact inclE_mem I ((I.L_dual y).1 hy x hx)
  have h1 : ∀ x ∈ I.L, ∀ w ∈ I.Lf, hA I (incl I x) w ∈ IntAf I.F I.E := by
    intro x hx w hw
    let P : Submodule (IntAf I.F I.E) (VA I) :=
      { carrier := {w | hA I (incl I x) w ∈ IntAf I.F I.E}
        add_mem' := fun {a b} ha hb => by
          show hA I (incl I x) (a + b) ∈ IntAf I.F I.E
          rw [hA_add_right]
          exact add_mem ha hb
        zero_mem' := by
          show hL I (incl I x) 0 ∈ IntAf I.F I.E
          rw [map_zero]
          exact zero_mem _
        smul_mem' := fun c w hw => by
          show hA I (incl I x) ((c : I.E ⊗[I.F] Af I.F) • w) ∈ IntAf I.F I.E
          rw [hA_smul_right]
          exact mul_mem c.2 hw }
    have hle : I.Lf ≤ P := by
      show Submodule.span _ _ ≤ P
      rw [Submodule.span_le]
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      exact gen x hx y hy
    exact hle hw
  let Q : Submodule (IntAf I.F I.E) (VA I) :=
    { carrier := {w | hA I w v ∈ IntAf I.F I.E}
      add_mem' := fun {a b} ha hb => by
        show hA I (a + b) v ∈ IntAf I.F I.E
        rw [hA_add_left]
        exact add_mem ha hb
      zero_mem' := by
        show hA I 0 v ∈ IntAf I.F I.E
        have h0 := hA_smul_left I 0 v 0
        rw [zero_smul, map_zero, zero_mul] at h0
        rw [h0]
        exact zero_mem _
      smul_mem' := fun c w hw => by
        show hA I ((c : I.E ⊗[I.F] Af I.F) • w) v ∈ IntAf I.F I.E
        rw [hA_smul_left]
        exact mul_mem (sigA_mem I c.2) hw }
  have hle : I.Lf ≤ Q := by
    show Submodule.span _ _ ≤ Q
    rw [Submodule.span_le]
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    exact h1 y hy v hv
  exact hle hu
end PI.UnitaryDimensionFormula.unitaryCongruence
