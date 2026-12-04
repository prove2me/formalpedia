-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.isFat_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:05:09.461508+00:00
-- url     : https://prove2.me/submissions/d39da503-9fe1-4402-8e1f-b6879d9f5f50

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {K : Type} [NormedField K]
variable {P : Set L} {Val : L → LaurentSeries K → Prop} {χ : Module.Dual ℤ L}
namespace GlobalTheory.LocM.FJ
theorem _root_.solution : IsFat {n : ℤ | 0 < n} := ⟨1, one_pos, fun γ hγ δ => ⟨δ.natAbs + 1, fun N hN => by
  have h : (0 : ℤ) < γ := hγ
  have hN' : |δ| + 1 ≤ (N : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hN
  change (0 : ℤ) < N • γ + 1 • δ
  rw [nsmul_eq_mul, one_smul]
  nlinarith [neg_abs_le δ, abs_nonneg δ]⟩⟩
end GlobalTheory.LocM.FJ
