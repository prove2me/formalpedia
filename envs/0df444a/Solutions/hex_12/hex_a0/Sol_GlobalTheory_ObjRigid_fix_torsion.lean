-- Prove2me | solution 1 for GlobalTheory.ObjRigid.fix_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:59:51.071183+00:00
-- url     : https://prove2.me/submissions/2656beb8-a06f-4dd8-834c-f8886e696085

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_ObjRigid_exists_eq_nsmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.ObjRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ObjRigid
theorem _root_.solution {D : Datum H} (l : Level H) {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q}
    {e : ℕ → Q → Q → kˣ → Prop} (I : TateIso D k Q act e) (θ : Q →* Q)
    (θ_act : ∀ a x, θ (act a x) = act a (θ x))
    (θ_iso : ∀ x y c c', e l.M x y c → e l.M (θ x) (θ y) c' → c = c')
    (θ_fix : ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La), θ (I.ev l.M a) = I.ev l.M a)
    (x : Q) (hx : x ^ l.M = 1) : θ x = x := by
  have hM : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  obtain ⟨a, rfl⟩ := (I.onto _ hM x).1 hx
  obtain ⟨a', ha'⟩ := (I.onto _ hM (θ (I.ev l.M a))).1 (by rw [← map_pow, hx, map_one])
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp l.coprime)
  have hj' : I.ev l.M (j • a') = I.ev l.M (j • a) := by
    rw [← θ_fix (j • a) (Submodule.smul_mem_smul hj trivial), I.lin, I.lin, θ_act, ha']
  obtain ⟨z, hz⟩ := exists_eq_nsmul D l.M (i • (a' - a)) fun b => by
    have hb : H.bar i • b ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La) :=
      Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hi) trivial
    have h := θ_iso _ _ _ _ (I.isom _ hM a (H.bar i • b)) (by
      rw [θ_fix _ hb, ← ha']; exact I.isom _ hM a' (H.bar i • b))
    rw [D.adj, map_sub, LinearMap.sub_apply, ← (I.ζ_prim _ hM).zpow_eq_one_iff_dvd, zpow_sub, h, mul_inv_cancel]
  have hi' : I.ev l.M (i • a') = I.ev l.M (i • a) := by
    have h : i • a' = i • (a' - a) + i • a := by rw [← smul_add, sub_add_cancel]
    rw [h, I.add, (I.ker _ hM _).2 ⟨z, hz⟩, _root_.one_mul]
  have split : ∀ v, I.ev l.M v = I.ev l.M (i • v) * I.ev l.M (j • v) := fun v => by
    rw [← I.add, ← add_smul, hij, one_smul]
  rw [← ha', split a', split a, hi', hj']
end GlobalTheory.ObjRigid
