-- Prove2me | solution 1 for GlobalTheory.LB.invertible_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:40.062548+00:00
-- url     : https://prove2.me/submissions/9527e194-683c-4def-90dc-0220102e7b61

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_9a.hex_c8.Thm_GlobalTheory_invertible_of_isLocalizedModule_span
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_QCoh_isLocalizedModule_resBasicOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {F : X.Modules} {U : X.Opens} {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution (hL : L.IsLB) (hU : IsAffineOpen U) :
    Module.Invertible Γ(X, U) Γ(toMod L, U) := by
  have := isQuasicoherent_toMod hL
  let s : Set Γ(X, U) := {f | ∃ i, X.basicOpen f ≤ L.U i}
  have hs : Ideal.span s = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hL.cover.ge (Opens.mem_top x))
    obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le (V := L.U i) ⟨x, hi⟩ hx
    exact Opens.mem_iSup.2 ⟨⟨f, i, hf⟩, hxf⟩
  have (f : s) := hU.isLocalization_basicOpen f.1
  have (f : s) := QCoh.isLocalizedModule_resBasicOpen (toMod L) hU f.1
  exact invertible_of_isLocalizedModule_span s hs (fun f => Γ(X, X.basicOpen f.1))
    (fun f => Γ(toMod L, X.basicOpen f.1)) (fun f => QCoh.resBasicOpen (toMod L) f.1)
    fun f => .congr (chartEquiv hL _ f.2.choose_spec).symm
end GlobalTheory.LB
