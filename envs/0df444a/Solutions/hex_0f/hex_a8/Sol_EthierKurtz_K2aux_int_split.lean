-- Prove2me | solution 1 for EthierKurtz.K2aux.int_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:32:24.327987+00:00
-- url     : https://prove2.me/submissions/74a7077d-8404-4b92-b989-e605651c2f77

import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
import Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Theorems.hex_63.hex_b7.Thm_EthierKurtz_diffusion_stopped_modulus
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section gen
variable {E : Type*} [NormedAddCommGroup E]

variable [MeasurableSpace E] [BorelSpace E]

end gen

section incr
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

end incr

section extra
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

end extra

section k2h
variable {d : ℕ}

section mart
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}

end mart

end k2h

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section path
variable {d : ℕ}

end path

section riem
variable {d : ℕ}

end riem

section incr2
variable {d : ℕ}

end incr2

section pmain
variable {d : ℕ}

end pmain

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section martz
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end martz

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2e
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2e

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2f
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2f

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2s
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2s

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section gen
variable {d : ℕ}

end gen

end EthierKurtz.K2aux

open EthierKurtz EthierKurtz.K2aux
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {g Tm : Ω → ℝ}
    (hg : Integrable g P) (hTm : Integrable Tm P) (hTmm : Measurable Tm) (hT0 : ∀ w, 0 ≤ Tm w)
    (J : Ω → ℝ≥0∞) (hJ : ∫⁻ w, J w ∂P ≠ ∞) (c : ℝ) (hc : 0 ≤ c)
    (hle : ∀ w, |g w| ≤ Tm w + c * (J w).toReal) :
    ∫ w, |g w| ∂P ≤ ∫ w, Tm w ∂P + c * (∫⁻ w, J w ∂P).toReal := by
  have hpt : ∀ w, ENNReal.ofReal |g w| ≤ ENNReal.ofReal (Tm w) + ENNReal.ofReal c * J w := by
    intro w
    calc ENNReal.ofReal |g w| ≤ ENNReal.ofReal (Tm w + c * (J w).toReal) :=
          ENNReal.ofReal_le_ofReal (hle w)
      _ = ENNReal.ofReal (Tm w) + ENNReal.ofReal c * ENNReal.ofReal (J w).toReal := by
          rw [ENNReal.ofReal_add (hT0 w) (mul_nonneg hc ENNReal.toReal_nonneg),
            ENNReal.ofReal_mul hc]
      _ ≤ ENNReal.ofReal (Tm w) + ENNReal.ofReal c * J w := by
          gcongr; exact ENNReal.ofReal_toReal_le
  have hlint : ∫⁻ w, ENNReal.ofReal |g w| ∂P ≤
      ENNReal.ofReal (∫ w, Tm w ∂P) + ENNReal.ofReal c * ∫⁻ w, J w ∂P := by
    calc ∫⁻ w, ENNReal.ofReal |g w| ∂P ≤
          ∫⁻ w, (ENNReal.ofReal (Tm w) + ENNReal.ofReal c * J w) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (∫ w, Tm w ∂P) + ENNReal.ofReal c * ∫⁻ w, J w ∂P := by
          rw [lintegral_add_left (f := fun w => ENNReal.ofReal (Tm w)) (ENNReal.measurable_ofReal.comp hTmm),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ofReal_integral_eq_lintegral_ofReal hTm (Eventually.of_forall hT0)]
  have hfin : ENNReal.ofReal (∫ w, Tm w ∂P) + ENNReal.ofReal c * ∫⁻ w, J w ∂P ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => abs_nonneg _)
    hg.abs.aestronglyMeasurable]
  calc (∫⁻ w, ENNReal.ofReal |g w| ∂P).toReal ≤
        (ENNReal.ofReal (∫ w, Tm w ∂P) + ENNReal.ofReal c * ∫⁻ w, J w ∂P).toReal :=
        ENNReal.toReal_mono hfin hlint
    _ = ∫ w, Tm w ∂P + c * (∫⁻ w, J w ∂P).toReal := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg hT0),
          ENNReal.toReal_ofReal hc]

