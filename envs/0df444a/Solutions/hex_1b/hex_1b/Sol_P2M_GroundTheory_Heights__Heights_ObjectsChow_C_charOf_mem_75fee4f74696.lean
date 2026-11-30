-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_C_charOf_mem_75fee4f74696
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:27.93624+00:00
-- url     : https://prove2.me/submissions/5b94d523-1ee0-4562-bad5-fd2590d4f6cb

import Mathlib
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_f5.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeGeoNum
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ac.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PObjectsVertPartEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial NumberField VerticalPartMultiplicity
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk)
namespace GroundTheory.Heights₂.Heights.ObjectsChow
theorem _root_.solution {n : ℕ} (W : Ideal (MRing (PBlk n))) :
    (C ((ReciprocityTheory.ChartRestriction.G.Geo.charOf W : ℕ) : ℤ) : MRing (PBlk n)) ∈ W := by
  have hg := Submodule.IsPrincipal.generator_mem (W.comap (C : ℤ →+* MRing (PBlk n)))
  obtain ⟨c, hc⟩ : Submodule.IsPrincipal.generator (W.comap (C : ℤ →+* MRing (PBlk n))) ∣
      ((ReciprocityTheory.ChartRestriction.G.Geo.charOf W : ℕ) : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
  have : ((ReciprocityTheory.ChartRestriction.G.Geo.charOf W : ℕ) : ℤ) ∈ W.comap (C : ℤ →+* MRing (PBlk n)) := by
    rw [hc]
    exact Ideal.mul_mem_right _ _ hg
  exact this
end GroundTheory.Heights₂.Heights.ObjectsChow
