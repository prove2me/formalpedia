-- Prove2me | solution 1 for GlobalTheory.FlagMod.Frames.mem_step_iff_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:17:24.86514+00:00
-- url     : https://prove2.me/submissions/fa519987-fa60-4d2d-b63c-4f8db1491e10

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_30.hex_66.Thm_GlobalTheory_FlagMod_Frames_uAt_spMap
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_FlagMod_Frames_step_eq
import Theorems.hex_d5.hex_b0.Thm_GlobalTheory_FlagMod_Frames_tanPull_mem_step
import Theorems.hex_82.hex_c4.Thm_GlobalTheory_FlagMod_exists_chart_of_isLocalRing
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_8a.hex_dd.Thm_GlobalTheory_FlagMod_tanPull_vec
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {V K : Type} [CommRing V] [IsLocalRing V] [CommRing K] (φ : V →+* K)
    (hφ : Function.Injective φ) (z : Sp V ⟶ Z) {x : Sp V ⟶ Y.X} (hx : z ≫ π = x) {zK : Sp K ⟶ Z}
    (ez : spMap φ ≫ z = zK) {xK : Sp K ⟶ Y.X} (hxK : zK ≫ π = xK) (e : spMap φ ≫ x = xK) (σ : E →+* ℂ) (i : ℕ)
    (v : TanM x Y.t.G) : v ∈ F.step z hx σ i ↔ tanPull φ e v ∈ F.step zK hxK σ i := by
  refine ⟨F.tanPull_mem_step φ z hx ez hxK e σ i, fun h => ?_⟩
  obtain ⟨k, hz⟩ := exists_chart_of_isLocalRing F.cover z
  subst ez
  have hz' := le_preimage_comp (spMap φ) hz
  rw [F.step_eq k _ hz'] at h
  rw [F.step_eq k z hz]
  obtain ⟨a, ha, h⟩ := mem_initSpan.1 h
  obtain ⟨cv, rfl⟩ := (vec (F.M k).toMChart x (F.inM hz hx)).surjective v
  rw [sum_vecAt, tanPull_vec _ φ e _ (F.inM hz' hxK), F.uAt_spMap k φ z hz] at h
  have h1 := (vec _ _ _).injective h
  obtain ⟨w, hw⟩ := F.uAt_split k z hz σ
  have hm : ∀ {n n' : ℕ} (A : Matrix (Fin n) (Fin n') V) (b : Fin n' → V),
      (A.map φ).mulVec (fun j => φ (b j)) = fun j => φ (A.mulVec b j) := fun A b =>
    funext fun j => (RingHom.map_mulVec φ A b j).symm
  have h2 : a = fun j => φ (w.mulVec cv j) := by
    rw [← hm, ← h1, Matrix.mulVec_mulVec, ← Matrix.map_mul, hw, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mulVec]
  refine mem_initSpan.2 ⟨w.mulVec cv, fun j hj => hφ ?_, ?_⟩
  · rw [map_zero, ← ha j hj, h2]
  · rw [sum_vecAt]
    congr 1
    funext j
    apply hφ
    rw [h2, hm] at h1
    exact congrFun h1 j
end GlobalTheory.FlagMod.Frames
