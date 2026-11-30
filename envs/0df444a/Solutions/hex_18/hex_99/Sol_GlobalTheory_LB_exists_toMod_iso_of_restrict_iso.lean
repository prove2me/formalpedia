-- Prove2me | solution 1 for GlobalTheory.LB.exists_toMod_iso_of_restrict_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:08:33.964811+00:00
-- url     : https://prove2.me/submissions/d953473d-c350-4b60-8945-cb5956b3646f

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_01.hex_c9.Thm_GlobalTheory_LB_exists_isFrame_of_iso
import Theorems.hex_8c.hex_f8.Thm_GlobalTheory_LB_exists_toMod_iso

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
variable {F : X.Modules} {ι : Type} {U : ι → X.Opens} {e : ∀ i, Γ(F, U i)}
namespace GlobalTheory.LB
theorem _root_.solution (F : X.Modules)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U),
      Nonempty (unitMod U.toScheme ≅ F.restrict U.ι)) :
    ∃ L : LB X, L.IsLB ∧ Nonempty (toMod L ≅ F) :=
  exists_toMod_iso F fun x =>
    let ⟨U, hx, ⟨φ⟩⟩ := h x
    ⟨U, hx, exists_isFrame_of_iso φ⟩
end GlobalTheory.LB
