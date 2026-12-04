-- Prove2me | solution 1 for GlobalTheory.PowUnif.change_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:32:04.993068+00:00
-- url     : https://prove2.me/submissions/6714afd4-f03b-4697-a1dd-7a289a0f1b4e

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
import Theorems.hex_ea.hex_e8.Thm_GlobalTheory_UnifPullRig_pt_of_eq
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig
variable {B B' G G' T T' T₁ T₁' : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}
private theorem gm_pull_transition_eq_gm_comp {X T Z : Scheme.{0}} (L : LB X) (f : T ⟶ X) (r : Z ⟶ T) (z : Z) (a b : L.ι)
    (h : r z ∈ (L.pull f).U (fun _ => a) ⊓ (L.pull f).U (fun _ => b)) :
    gm r z _ ((L.pull f).g (fun _ => a) (fun _ => b)) = gm (r ≫ f) z (L.U a ⊓ L.U b) (L.g a b) :=
  (gm_linComb L (fun _ : PUnit => f) (fun _ => 1) r z (fun _ => a) (fun _ => b) h.1 h.2).trans (by simp)
private theorem gw_mul_gm_transition_eq_gw_of_isGen {B G T Z : Scheme.{0}} {M : LB B} {L : LB G} {p : T ⟶ B} {f : T ⟶ G}
    (hM : M.IsLB) {we : LB.Iso (L.pull f) (M.pull p)} (hwe : we.IsGen) (r : Z ⟶ T) (z : Z) (c : M.ι)
    (a b : L.ι) (h1 : p (r z) ∈ M.U c) (h2 : f (r z) ∈ L.U a) (h3 : f (r z) ∈ L.U b) :
    Geo.Tor.gw we r z c (fun _ => a) * gm (r ≫ f) z (L.U a ⊓ L.U b) (L.g a b) =
      Geo.Tor.gw we r z c (fun _ => b) := by
  have hz : r z ∈ ((M.pull p).div (L.pull f)).U (fun _ => c, fun _ => a) ⊓
      ((M.pull p).div (L.pull f)).U (fun _ => c, fun _ => b) :=
    ⟨⟨mem_pull.mpr h1, mem_pull.mpr h2⟩, ⟨mem_pull.mpr h1, mem_pull.mpr h3⟩⟩
  have hp : (r ≫ p) z ∈ M.U c := h1
  have gM : gm (r ≫ p) z (M.U c ⊓ M.U c) (M.g c c) = 1 := by
    have e0 := congrArg (gm (r ≫ p) z _) (hM.g_self c)
    rw [gm_res (r ≫ p) z _ hp, map_one] at e0
    exact e0
  have e := congrArg (gm r z _) (hwe (fun _ => c, fun _ => a) (fun _ => c, fun _ => b))
  rw [map_mul, gm_res r z _ hz, gm_res r z _ hz] at e
  have eg : gm r z _ (((M.pull p).div (L.pull f)).g (fun _ => c, fun _ => a) (fun _ => c, fun _ => b)) =
      (gm (r ≫ f) z (L.U a ⊓ L.U b) (L.g a b))⁻¹ := by
    refine (map_mul (gm r z _) _ _).trans ?_
    refine (congrArg₂ (· * ·) (gm_res r z _ hz _)
      ((map_inv (gm r z _) _).trans (congrArg (·⁻¹) (gm_res r z _ hz _)))).trans ?_
    have hzM : r z ∈ (M.pull p).U (fun _ => c) ⊓ (M.pull p).U (fun _ => c) := ⟨mem_pull.mpr h1, mem_pull.mpr h1⟩
    have hzL : r z ∈ (L.pull f).U (fun _ => a) ⊓ (L.pull f).U (fun _ => b) := ⟨mem_pull.mpr h2, mem_pull.mpr h3⟩
    refine (congrArg₂ (· * ·) (gm_pull_transition_eq_gm_comp M p r z c c hzM)
      (congrArg (·⁻¹) (gm_pull_transition_eq_gm_comp L f r z a b hzL))).trans ?_
    exact (congrArg (· * _) gM).trans (one_mul _)
  rw [eg] at e
  change Geo.Tor.gw we r z c (fun _ => a) = _ * Geo.Tor.gw we r z c (fun _ => b) at e
  rw [e, mul_comm]
  exact mul_inv_cancel_left _ _
end GlobalTheory.PowUnif
end
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig
variable {B B' G G' T T' T₁ T₁' : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}
namespace GlobalTheory.PowUnif
theorem _root_.solution (hM : M.IsLB) {we : LB.Iso (L.pull f) (M.pull p)} (hwe : we.IsGen) {K : Type} [Fintype K]
    {ε : K → ℤ} {Z Y : Scheme.{0}} (z : Z) (P : K → (Z ⟶ T)) {φ : K → (Y ⟶ G)} {t : LB.Gen (LB.LinComb L φ ε)}
    (ht : t.IsGen) (m : Z ⟶ Y) (c : ∀ k, P k ≫ f = m ≫ φ k) (jM : K → M.ι) (a b : K → L.ι)
    (hM' : ∀ k, p (P k z) ∈ M.U (jM k)) (ha : ∀ k, φ k (m z) ∈ L.U (a k)) (hb : ∀ k, φ k (m z) ∈ L.U (b k)) :
    (∏ k, Geo.Tor.gw we (P k) z (jM k) (fun _ => a k) ^ ε k) * gm m z (LB.wchart L φ a) (t.s a) =
      (∏ k, Geo.Tor.gw we (P k) z (jM k) (fun _ => b k) ^ ε k) * gm m z (LB.wchart L φ b) (t.s b) := by
  have hf : ∀ k, f (P k z) = φ k (m z) := fun k => pt_of_eq (c k) z
  have ma : m z ∈ LB.wchart L φ a := Set.mem_iInter.2 fun k => ha k
  have mb : m z ∈ LB.wchart L φ b := Set.mem_iInter.2 fun k => hb k
  rw [gen_trans ht m z ma mb]
  unfold trF
  rw [← _root_.mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_)
  rw [← mul_zpow]
  refine congrArg (· ^ ε k) ?_
  have e := gw_mul_gm_transition_eq_gw_of_isGen hM hwe (P k) z (jM k) (a k) (b k) (hM' k) (by rw [hf k]; exact ha k)
    (by rw [hf k]; exact hb k)
  rw [c k] at e
  exact e
end GlobalTheory.PowUnif
