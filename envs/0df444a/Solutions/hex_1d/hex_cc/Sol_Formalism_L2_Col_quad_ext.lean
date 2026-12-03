-- Prove2me | solution 1 for Formalism.L2.Col.quad_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:33:35.490018+00:00
-- url     : https://prove2.me/submissions/170fca35-492a-4eeb-a2da-2f0d19b621c3

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_50.hex_d0.Thm_Formalism_L2_DIV_sqrts_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (d : ℕ) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ d ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution {w : Qb} (hw : w ∈ sqrts (-(d : ℤ))) (s s' : KQ d →ₐ[ℚ] Qb)
    (h : s ⟨w, sqrts_sub _ hw⟩ = s' ⟨w, sqrts_sub _ hw⟩) : s = s' := by
  refine algHom_ext_of_eq_adjoin _ (rfl : KQ d = adjoin ℚ (sqrts (-(d : ℤ)))) ?_
  intro z hz
  have hz' : z ^ 2 = w ^ 2 := by
    rw [show z ^ 2 = ((-(d : ℤ) : ℤ) : Qb) from hz, show w ^ 2 = ((-(d : ℤ) : ℤ) : Qb) from hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz' with h1 | h1
  · subst h1; exact h
  · subst h1
    exact (map_neg s ⟨w, sqrts_sub _ hw⟩).trans ((congrArg Neg.neg h).trans (map_neg s' ⟨w, sqrts_sub _ hw⟩).symm)
end Formalism.L2.Col
