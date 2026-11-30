-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI.sE_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:45:11.058221+00:00
-- url     : https://prove2.me/submissions/195e540b-eda4-4966-8898-d4ad91be9c57

import Mathlib
import Definitions.hex_3e.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfArith
import Definitions.hex_af.hex_92.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrdUnimod
import Definitions.hex_e3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonicAevalEqZero
import Definitions.hex_b8.hex_ae.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfInt
import Theorems.hex_c2.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_add_left
import Theorems.hex_48.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_add_right
import Theorems.hex_0e.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_zero_left
import Theorems.hex_6e.hex_63.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_zero_right
import Theorems.hex_c2.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_smul_left
import Theorems.hex_c7.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_smul_right
import Theorems.hex_ab.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_TI_sE_hom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits Matrix
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
theorem _root_.solution {N N' : ℕ} (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hL : letI := D.host.cmStar; IsSDLat D.host.E N L)
    (hL' : letI := D.host.cmStar; IsSDLat D.host.E N' L')
    (A B : Matrix (Fin N') (Fin N) D.host.E) (hA : A ∈ homL D L L') (hB : B ∈ homL D L L') :
    IsIntegral ℤ (sE D A B) := by
  have h1 : ∀ A ∈ homL D L L', ∀ B, (∀ x ∈ L, B *ᵥ x ∈ L') → IsIntegral ℤ (sE D A B) := by
    intro A hA B hB
    induction hA using Submodule.span_induction with
    | mem A hA => exact sE_hom_gen D L L' hL hL' A B hA hB
    | zero => rw [sE_zero_left]; exact isIntegral_zero
    | add A A' _ _ h1 h2 => rw [sE_add_left]; exact h1.add h2
    | smul o A _ h1 => rw [sE_smul_left]; exact o.isIntegral_coe.mul h1
  induction hB using Submodule.span_induction with
  | mem B hB => exact h1 A hA B hB
  | zero => rw [sE_zero_right]; exact isIntegral_zero
  | add B B' _ _ h2 h3 => rw [sE_add_right]; exact h2.add h3
  | smul o B _ h2 => rw [sE_smul_right]; exact (conj_int D o).mul h2
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.TI
