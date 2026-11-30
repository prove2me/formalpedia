-- Prove2me | solution 1 for GlobalTheory.FlagMod.Frames.step_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:09:41.877687+00:00
-- url     : https://prove2.me/submissions/3f10c07e-6396-4cea-94d9-4d0b4e9d9aee

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_da.hex_22.Thm_GlobalTheory_FlagMod_Frames_tanPull_vecAt
import Theorems.hex_3b.hex_26.Thm_GlobalTheory_FlagMod_Frames_initSpan_vecAt_eq
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_11.hex_27.Thm_GlobalTheory_FlagMod_tanPull_left
import Theorems.hex_8d.hex_75.Thm_GlobalTheory_FlagMod_tan_ext_left
import Theorems.hex_f7.hex_3b.Thm_GlobalTheory_ModelChart_spMap_dualMapR_id
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.Frames
variable {Z : Scheme.{0}} {π : Z ⟶ Y.X} (F : Frames Y π) {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.FlagMod.Frames
theorem _root_.solution (k : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) {x : Sp S ⟶ Y.X} (hx : z ≫ π = x) (σ : E →+* ℂ)
    (i : ℕ) : F.step z hx σ i = initSpan S (F.vecAt k z hz hx σ) i := by
  have hid : spMap (RingHom.id S) = 𝟙 _ := Spec.map_id _
  refine le_antisymm (fun v hv => ?_) (fun v hv S' _ φ x' e k' z' ez hz' hx' => ?_)
  · have := hv S (RingHom.id S) x (by rw [hid, Category.id_comp]) k z (by rw [hid, Category.id_comp]) hz hx
    convert this using 1
    apply tan_ext_left
    rw [tanPull_left]
    exact ((congrArg (· ≫ (tv v).left) (GlobalTheory.ModelChart.spMap_dualMapR_id S)).trans (Category.id_comp _)).symm
  · subst ez
    rw [F.initSpan_vecAt_eq k' k _ hz' (le_preimage_comp _ hz)]
    obtain ⟨a, ha, rfl⟩ := mem_initSpan.1 hv
    refine mem_initSpan.2 ⟨fun j => φ (a j), fun j hj => (congrArg φ (ha j hj)).trans (map_zero φ), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smulₛₗ, F.tanPull_vecAt k φ z hz _ hx hx' e]
end GlobalTheory.FlagMod.Frames
