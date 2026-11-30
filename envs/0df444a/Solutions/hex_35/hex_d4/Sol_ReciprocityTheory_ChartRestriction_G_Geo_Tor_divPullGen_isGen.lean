-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.divPullGen_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:13:30.829789+00:00
-- url     : https://prove2.me/submissions/35884db5-6ef0-4f23-808b-70bedd164ccb

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
import Theorems.hex_ba.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
section DivPull
variable {X Y : Scheme.{0}}
private theorem pullU_res_eq_res_preimage_mono {A B : Scheme.{0}} (g : A ⟶ B) {U V : B.Opens} (h : V ≤ U) (u : Γ(B, U)ˣ) :
    pullU g V (res h u) = res (g.preimage_mono h) (pullU g U u) := by
  apply Units.ext
  have := congrArg (fun φ => φ.hom u.val) (g.naturality (homOfLE h).op)
  simpa [pullU, res] using this
private theorem res_res_eq_res_trans' {Z : Scheme.{0}} {U V W : Z.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (a : Γ(Z, U)ˣ) :
    res h₂ (res h₁ a) = res (h₂.trans h₁) a := by
  apply Units.ext
  first
    | (simp [res]; done)
    | (simp only [res, Units.coe_map, MonoidHom.coe_coe]
       rw [← CommRingCat.comp_apply, ← Functor.map_comp]
       rfl)
private theorem pull_U_inf_le_preimage_inf {P : LB X} (f : Y ⟶ X) (j j' : PUnit → P.ι) :
    (P.pull f).U j ⊓ (P.pull f).U j' ≤ f ⁻¹ᵁ (P.U (j ⟨⟩) ⊓ P.U (j' ⟨⟩)) :=
  fun y hy => show f y ∈ P.U (j ⟨⟩) ⊓ P.U (j' ⟨⟩) from
    Opens.mem_inf.2 ⟨(mem_pull_iff f j y).1 (Opens.mem_inf.1 hy).1,
      (mem_pull_iff f j' y).1 (Opens.mem_inf.1 hy).2⟩
private theorem pull_g_eq_res_pullU_g {P : LB X} (f : Y ⟶ X) (j j' : PUnit → P.ι)
    (hle : (P.pull f).U j ⊓ (P.pull f).U j' ≤ f ⁻¹ᵁ (P.U (j ⟨⟩) ⊓ P.U (j' ⟨⟩))) :
    (P.pull f).g j j' = res hle (pullU f _ (P.g (j ⟨⟩) (j' ⟨⟩))) := by
  show (∏ _k : PUnit, _) = _
  simp only [zpow_one]
  exact Fintype.prod_unique _
private theorem res_pullU_res_mul_inv_res (f : Y ⟶ X) {W U₁ U₂ : X.Opens} (h₁ : W ≤ U₁) (h₂ : W ≤ U₂)
    {V : Y.Opens} (h0 : V ≤ f ⁻¹ᵁ W) (k₁ : V ≤ f ⁻¹ᵁ U₁) (k₂ : V ≤ f ⁻¹ᵁ U₂)
    (a : Γ(X, U₁)ˣ) (b : Γ(X, U₂)ˣ) :
    res h0 (pullU f W (res h₁ a * (res h₂ b)⁻¹)) = res k₁ (pullU f U₁ a) * (res k₂ (pullU f U₂ b))⁻¹ := by
  rw [map_mul, map_inv, pullU_res_eq_res_preimage_mono, pullU_res_eq_res_preimage_mono, map_mul, map_inv, res_res_eq_res_trans', res_res_eq_res_trans']
end DivPull
section GenericGen
variable {X A K₀ : Scheme.{0}} {L₁ : LB X} {L₂ : LB X} {L₀ : LB K₀}
end GenericGen
section RigPull
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
end RigPull
section Germs
variable {X Y Z : Scheme.{0}}
end Germs
section GermsRig
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
variable {S S' Z : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
end GermsRig
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {L M : LB X} (f : Y ⟶ X) (a : LB.Gen (L.pull f)) (b : LB.Gen (M.pull f)) (ha : a.IsGen)
    (hb : b.IsGen) : (divPullGen f a b).IsGen := by
  intro J J'
  have hVM : ((LB.div M L).pull f).U J ⊓ ((LB.div M L).pull f).U J' ≤
      (M.pull f).U (fun _ => (J ⟨⟩).1) ⊓ (M.pull f).U (fun _ => (J' ⟨⟩).1) :=
    inf_le_inf (le_div_left f J) (le_div_left f J')
  have hVL : ((LB.div M L).pull f).U J ⊓ ((LB.div M L).pull f).U J' ≤
      (L.pull f).U (fun _ => (J ⟨⟩).2) ⊓ (L.pull f).U (fun _ => (J' ⟨⟩).2) :=
    inf_le_inf (le_div_right f J) (le_div_right f J')
  have hb' := congrArg (res hVM) (hb (fun _ => (J ⟨⟩).1) (fun _ => (J' ⟨⟩).1))
  have ha' := congrArg (res hVL) (ha (fun _ => (J ⟨⟩).2) (fun _ => (J' ⟨⟩).2))
  rw [map_mul, res_res_eq_res_trans', res_res_eq_res_trans'] at hb' ha'
  have hG : ((LB.div M L).pull f).g J J' =
      res hVM ((M.pull f).g (fun _ => (J ⟨⟩).1) (fun _ => (J' ⟨⟩).1)) *
        (res hVL ((L.pull f).g (fun _ => (J ⟨⟩).2) (fun _ => (J' ⟨⟩).2)))⁻¹ := by
    rw [pull_g_eq_res_pullU_g (P := LB.div M L) f J J' (pull_U_inf_le_preimage_inf (P := LB.div M L) f J J'),
      pull_g_eq_res_pullU_g (P := M) f _ _ (pull_U_inf_le_preimage_inf (P := M) f _ _),
      pull_g_eq_res_pullU_g (P := L) f _ _ (pull_U_inf_le_preimage_inf (P := L) f _ _), res_res_eq_res_trans', res_res_eq_res_trans']
    exact res_pullU_res_mul_inv_res f _ _ _ _ _ _ _
  show res _ (res _ (b.s _) * (res _ (a.s _))⁻¹) =
    _ * res _ (res _ (b.s _) * (res _ (a.s _))⁻¹)
  rw [hG, map_mul, map_inv, map_mul, map_inv, res_res_eq_res_trans', res_res_eq_res_trans', res_res_eq_res_trans', res_res_eq_res_trans',
    hb', ha']
  first
    | (simp only [mul_inv_rev]; ac_rfl)
    | (simp [mul_comm, mul_assoc, mul_left_comm]; done)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
