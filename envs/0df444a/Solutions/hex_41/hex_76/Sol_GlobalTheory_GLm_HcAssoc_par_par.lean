-- Prove2me | solution 1 for GlobalTheory.GLm.HcAssoc.par_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:16:31.370996+00:00
-- url     : https://prove2.me/submissions/59d68591-1c14-4925-8943-9e7385b797ac

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
import Theorems.hex_67.hex_0a.Thm_GlobalTheory_GLm_HcAssoc_entN_tl
import Theorems.hex_d6.hex_0d.Thm_GlobalTheory_GLm_HcAssoc_entN_br
import Theorems.hex_6c.hex_a5.Thm_GlobalTheory_GLm_HcAssoc_inPar_iff
import Theorems.hex_87.hex_29.Thm_GlobalTheory_GLm_ParBasic_inPar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.HcAssoc
theorem _root_.solution {a b c n : ℕ} (hn : n = a + b + c) (M : Mt g n) :
    (InPar (a + b) M ∧ InPar a (tl (a + b) M)) ↔ (InPar a M ∧ InPar b (br a (b + c) M)) := by
  rw [inPar_iff, inPar_iff, inPar_iff, inPar_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj hai => ?_, fun i j hi hj hbi => ?_⟩
    · by_cases hab : i < a + b
      · rw [← entN_tl (i := i) (j := j) M hab (by omega)]
        exact h2 i j hab hj hai
      · exact h1 i j hi (by omega) (by omega)
    · rw [entN_br (i := i) (j := j) M hi (by omega)]
      exact h1 (a + i) (a + j) (by omega) (by omega) (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj hi' => ?_, fun i j hi hj hai => ?_⟩
    · by_cases hja : j < a
      · exact h1 i j hi hja (by omega)
      · have h3 := h2 (i - a) (j - a) (by omega) (by omega) (by omega)
        rw [entN_br (i := i - a) (j := j - a) M (by omega) (by omega)] at h3
        rwa [show a + (i - a) = i by omega, show a + (j - a) = j by omega] at h3
    · rw [entN_tl (i := i) (j := j) M hi (by omega)]
      exact h1 i j (by omega) hj hai
end GlobalTheory.GLm.HcAssoc
