-- Prove2me | solution 1 for GlobalTheory.NefNumericsModel.product_nonneg_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:43.777757+00:00
-- url     : https://prove2.me/submissions/f35a8385-e6ba-4a9e-b90d-90c765b53124

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_68.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LbH0EqChiStructureModuleOfKrullDimZero_eee0851dcddfa887
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_5a.hex_66.Thm_GlobalTheory_isNef_iff_isClosedImmersion
import Theorems.hex_9d.hex_61.Thm_GlobalTheory_isProjOver_iff_isProper_and_exists_isAmpleLB
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.interNumOn_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.NefNumericsModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)]
namespace GlobalTheory.NefNumericsModel
theorem _root_.solution [IsIntegral X] (hp : IsProjOver (strHom k X))
    (hD : topologicalKrullDim X = (1 : ℕ)) (N : Fin 1 → LB X) (hN : ∀ i, IsNef k (N i)) :
    0 ≤ interNum k (structureModule X) N := by
  have hpr : IsProper (strHom k X) := ((isProjOver_iff_isProper_and_exists_isAmpleLB _).1 hp).1
  have e : N = ![N 0] := by
    funext i; fin_cases i; rfl
  rw [e, ← interNumOn_id]
  exact (isNef_iff_isClosedImmersion.1 (hN 0)).2 X (𝟙 X) inferInstance inferInstance
    (by rw [hD]; rfl) (by rw [Category.id_comp]; exact hpr)
end GlobalTheory.NefNumericsModel
