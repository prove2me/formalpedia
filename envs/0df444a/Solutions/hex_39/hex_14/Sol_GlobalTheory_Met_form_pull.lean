-- Prove2me | solution 1 for GlobalTheory.Met.form_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:44.781484+00:00
-- url     : https://prove2.me/submissions/2aa8634f-c0ea-42a4-a812-36b65cb10a1e

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_Met_form_eq
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Adelic_projSys_form_eq
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (pullbackSections)
open scoped ContDiff ComplexOrder
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {σ σ' : k →+* ℂ}
open GlobalTheory.Met
variable {E E' : X.Modules} {r : ℕ} (h : Met p σ E r) {V W : X.Opens} {y : CxPts p σ}
namespace GlobalTheory.Met
theorem _root_.solution {q : Y ⟶ Sp k} (π : Y ⟶ X) (hπ : π ≫ p = q) (s t : Γ(E, V)) {T : Y.Opens}
    (hT : T ≤ π ⁻¹ᵁ V) {z : CxPts q σ} (hz : z ∈ ptsIn q σ T) :
    (h.pull π hπ).form (pullbackSections π E hT s) (pullbackSections π E hT t) z =
      h.form s t (PtsOver.map π hπ _ z) := by
  have hc := h.isVB.mem_pick (PtsOver.map π hπ _ z)
  rw [(h.pull π hπ).form_eq (Chart.pull _ h.isVB π) hc _ _ hz, h.pull_G π hπ _ hc,
    Chart.crd_pull _ _ π hπ _ _ hz hc, Chart.crd_pull _ _ π hπ _ _ hz hc, form]
end GlobalTheory.Met
