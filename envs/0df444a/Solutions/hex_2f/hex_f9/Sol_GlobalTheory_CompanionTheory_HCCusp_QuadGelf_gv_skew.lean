-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HCCusp.QuadGelf.gv_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:09.157694+00:00
-- url     : https://prove2.me/submissions/3f9381e7-953f-453c-a2bf-d2b73ad74fea

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_d5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefinite
import Definitions.hex_a3.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraSpannedByCompactAndFrame
import Theorems.hex_f9.hex_55.Thm_GlobalTheory_CompanionTheory_HCCusp_QuadGelf_Jm_herm
import Theorems.hex_f1.hex_3b.Thm_GlobalTheory_CompanionTheory_HCCusp_QuadGelf_Jm_unit
import Theorems.hex_f7.hex_7c.Thm_GlobalTheory_CompanionTheory_HCCusp_QuadGelf_gv_true
import Theorems.hex_6f.hex_f8.Thm_GlobalTheory_CompanionTheory_HCCusp_QuadGelf_gv_false
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_96.hex_42.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_Jm_herm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCCusp GlobalTheory.CompanionTheory.HCCusp.QuadGelf
open GlobalTheory.UnitaryLieComplexification
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.HCCusp.QuadGelf
theorem _root_.solution (e : Fin n → Bool) (p : Fin n × Fin n × Bool) :
    (gv e p)ᴴ * Formalism.REAL.Jm e + Formalism.REAL.Jm e * gv e p = 0 := by
  obtain ⟨a, b, c⟩ := p
  cases c
  · rw [gv_false]
    exact (imPart (Jm_herm e) (Jm_unit e) (single a b 1)).2
  · rw [gv_true]
    exact (rePart (Jm_herm e) (Jm_unit e) (single a b 1)).2
end GlobalTheory.CompanionTheory.HCCusp.QuadGelf
