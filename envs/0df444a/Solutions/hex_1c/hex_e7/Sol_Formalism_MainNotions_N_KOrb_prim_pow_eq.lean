-- Prove2me | solution 1 for Formalism.MainNotions.N.KOrb.prim_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:44:52.715283+00:00
-- url     : https://prove2.me/submissions/5254dd9d-9501-4d96-8675-45b0438b926d

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
namespace Formalism.MainNotions.N.KOrb
theorem _root_.solution {F : Type} [Field F] {z : F} {k a b : ℕ} (hk : k ≠ 0) (hz : IsPrimitiveRoot z k)
    (h : z ^ a = z ^ b) : ∃ q : ℤ, (b : ℤ) - a = k * q := by
  have hz0 : z ≠ 0 := hz.ne_zero hk
  have h1 : z ^ ((b : ℤ) - (a : ℤ)) = 1 := by
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, h, div_self (pow_ne_zero _ hz0)]
  obtain ⟨q, hq⟩ := (hz.zpow_eq_one_iff_dvd _).1 h1
  exact ⟨q, hq⟩
end Formalism.MainNotions.N.KOrb
