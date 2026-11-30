-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.locDensSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:26:28.593451+00:00
-- url     : https://prove2.me/submissions/24b4902a-62e5-4e80-9518-92cd1860698b

import Mathlib
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Definitions.hex_86.hex_38.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensSplit
import Definitions.hex_72.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGS
import Theorems.hex_4a.hex_3a.Thm_bilinearDensityFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (h : SplitCount) : LocDensSplit := by
  intro F E _ _ _ _ _ _ _ M hF hc0 he V _ _ H Λ hΛ ϖ hϖ ι _ _ G₀ hG1 hG2 hG3 hle
  obtain ⟨Ph, Gm, hPh, hrk, heq⟩ := h F E M hF hc0 he V H Λ hΛ ϖ hϖ ι G₀ hG1 hG2 hG3 hle
  haveI := hF
  haveI : Fintype 𝓀[F] := Fintype.ofFinite _
  have hd := bilinearDensityFormula 𝓀[F] (Module.finrank E V) (Fintype.card ι) Ph Gm hPh
  rw [hrk, Nat.sub_self, ← Nat.card_eq_fintype_card (α := 𝓀[F])] at hd
  rw [← hd, ← heq]
  have hq : (Nat.card 𝓀[F] : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := 𝓀[F])).ne'
  have hz : ((2 * Module.finrank E V * Fintype.card ι : ℤ) - (Fintype.card ι : ℤ) ^ 2) =
      ((2 * Module.finrank E V * Fintype.card ι : ℕ) : ℤ) - ((Fintype.card ι ^ 2 : ℕ) : ℤ) := by
    first | (push_cast; ring) | push_cast
  rw [hz, zpow_sub₀ hq, zpow_natCast, zpow_natCast, mul_div_assoc,
    div_self (div_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hq)), mul_one]
end PI.UnitaryGroupMassFormula.CntFormula
