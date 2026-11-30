-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.rightRegular_toL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T14:33:46.475753+00:00
-- url     : https://prove2.me/submissions/88034fea-1a48-47f4-9c02-aed91653cf7d

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
import Theorems.hex_ba.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_exists_unitary_preimage
import Theorems.hex_a0.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegular_unitary_eq
import Theorems.hex_3f.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_rightRegularGroup_eq_comp
import Theorems.hex_0f.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_eq_memLp_toLp
import Theorems.hex_8b.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_toL2_eq_zero_of_not_memLp
import Theorems.hex_33.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_measurePreserving_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (F : Matrix (Fin n) (Fin n) ℂ → ℂ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) : rreg ε g (toL2 ε F) = toL2 ε (fun x => F (x * g)) := by
  obtain ⟨y, rfl⟩ := exists_unitary_preimage ε hg
  by_cases hF : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε)
  · have hFy : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g * Formalism.MainNotions.S.umat y)) 2
        (Formalism.REAL.muG ε) := hF.comp_measurePreserving (measurePreserving_mul_right ε y)
    rw [toL2_eq_memLp_toLp ε hF, toL2_eq_memLp_toLp ε (F := fun x => F (x * Formalism.MainNotions.S.umat y)) hFy,
      rightRegular_unitary_eq, rightRegularGroup_eq_comp]
    refine Lp.ext ?_
    refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
    refine (hF.coeFn_toLp.comp_tendsto
      (measurePreserving_mul_right ε y).quasiMeasurePreserving.tendsto_ae).trans ?_
    exact hFy.coeFn_toLp.symm
  · have hFy : ¬ MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g * Formalism.MainNotions.S.umat y)) 2
        (Formalism.REAL.muG ε) := by
      intro h
      apply hF
      have h2 := h.comp_measurePreserving (measurePreserving_mul_right ε y⁻¹)
      have e : ((fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g * Formalism.MainNotions.S.umat y)) ∘
          fun x => x * y⁻¹) = fun g => F (Formalism.MainNotions.S.umat g) := by
        funext g
        show F (Formalism.MainNotions.S.umat (g * y⁻¹ * y)) = F (Formalism.MainNotions.S.umat g)
        rw [inv_mul_cancel_right]
      rwa [e] at h2
    rw [toL2_eq_zero_of_not_memLp ε hF, toL2_eq_zero_of_not_memLp ε (F := fun x => F (x * Formalism.MainNotions.S.umat y)) hFy,
      map_zero]
end ReciprocityTheory.ChartRestriction.DS
