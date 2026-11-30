-- Prove2me | solution 1 for GlobalTheory.ProdHaar.isClosed_Sset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:46:43.663736+00:00
-- url     : https://prove2.me/submissions/fe103083-89f9-44a6-9de5-52a41211ecf6

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EqSmulOfTwoSided
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaar
import Theorems.hex_64.hex_96.Thm_GlobalTheory_ProdHaar_isClosed_Nset
import Theorems.hex_fb.hex_c0.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_inv_eq_UH
import Theorems.hex_75.hex_29.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_inv_mul_UH
import Theorems.hex_64.hex_70.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_mul_inv_UH
import Theorems.hex_e0.hex_8d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_unitary_weyl_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.ProdHaar
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ}
namespace GlobalTheory.ProdHaar
theorem _root_.solution (hz : inWb k r z) (hT : 0 < Tz k r z) : IsClosed (Sset k r z) := by
  haveI : CompactSpace (UWset k r z) := isCompact_iff_compactSpace.1 (unitary_weyl_compact k r z hz hT)
  have hc : Continuous fun p : UWset k r z × Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ =>
      Hpk k r * (p.1.1)ᴴ * Hpk k r * p.2 :=
    ((continuous_const.matrix_mul (continuous_subtype_val.comp
      continuous_fst).matrix_conjTranspose).matrix_mul continuous_const).matrix_mul continuous_snd
  have h := isClosedMap_snd_of_compactSpace _ (isClosed_Nset.preimage hc)
  convert h using 1
  ext s
  constructor
  · rintro ⟨h, hh, n, hn, rfl⟩
    refine ⟨(⟨h, hh⟩, h * n), ?_, rfl⟩
    show Hpk k r * hᴴ * Hpk k r * (h * n) ∈ Nset k r
    rw [← Matrix.mul_assoc, inv_mul_UH hh.1, Matrix.one_mul]; exact hn
  · rintro ⟨⟨⟨h, hh⟩, s'⟩, hp, rfl⟩
    refine ⟨h, hh, _, hp, ?_⟩
    show s' = h * (Hpk k r * hᴴ * Hpk k r * s')
    rw [← inv_eq_UH hh.1, ← Matrix.mul_assoc, mul_inv_UH hh.1, Matrix.one_mul]
end GlobalTheory.ProdHaar
