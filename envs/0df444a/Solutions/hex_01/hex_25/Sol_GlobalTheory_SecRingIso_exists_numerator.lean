-- Prove2me | solution 1 for GlobalTheory.SecRingIso.exists_numerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:47:46.922266+00:00
-- url     : https://prove2.me/submissions/c8a32113-ca46-4799-8ecd-7bed75c36f2d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_3b.hex_09.Thm_GlobalTheory_SecRingIso_sv_mul
import Theorems.hex_fb.hex_39.Thm_GlobalTheory_SecRingIso_sv_pow
import Theorems.hex_72.hex_9c.Thm_GlobalTheory_mem_wchart_oneTerm
import Theorems.hex_8d.hex_1d.Thm_GlobalTheory_sec_extend_of_nonzeroLocus
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)}
namespace GlobalTheory.SecRingIso
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (σ : H0 L n)
    (f : Γ(X, nonzeroLocus σ)) : ∃ (m : ℕ) (t : H0 L (n * (m + 1))), ∀ u : H0 L (n * (m + 1)),
      (∀ j, fn u j = fn σ j ^ (m + 1)) → IsQuot t u _ f := by
  obtain ⟨m, τ, hτ⟩ := (sec_extend_of_nonzeroLocus X L hL n σ).1 f
  obtain ⟨t, ht⟩ := exists_mul τ σ
  refine ⟨m, t, fun u hu x j hx hj => ?_⟩
  have e : sv (𝟙 X) x τ j = sv (𝟙 X) x σ j ^ m * gs (𝟙 X) x _ f := hτ x j hx ((mem_wchart_oneTerm 0).1 hj)
  refine (sv_mul ht (𝟙 X) x hj).trans ?_
  rw [sv_pow hu (𝟙 X) x hj, e]
  ring
end GlobalTheory.SecRingIso
