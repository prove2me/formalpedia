-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.vtUniq_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:19:39.412459+00:00
-- url     : https://prove2.me/submissions/1f88253f-c2ca-4752-90cd-f8467e0d3259

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Theorems.hex_79.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_vtOver_unique
import Theorems.hex_a2.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_SAB_rosatiAdj
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hG : GlobalFnsSt) {D : Datum H} {l : Level H} {B : Type} [CommRing B] {b : Base l B} {s₀ : S ⟶ Sp B}
    (o : Obj D l b s₀) {T : Over S} {s : LB.Sec (LPow o.t.G o.t.PP.L 1 T)} {t : T ⟶ o.t.G}
    {F F' : LB.Sec (LPow o.t.G o.t.PP.L ((l.M : ℤ) ^ 2) T)}
    (h : VtOver o.t.PP l.M (fun x => ∀ a ∈ l.Mb ^ 2, x ≫ o.t.act.act a = 1) s t F)
    (h' : VtOver o.t.PP l.M (fun x => ∀ a ∈ l.Mb ^ 2, x ≫ o.t.act.act a = 1) s t F') : F = F' := by
  have cop : l.Mb ^ 2 ⊔ (l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E)) ^ 2 = ⊤ := Ideal.sup_pow_eq_top' (Ideal.pow_sup_eq_top l.coprime)
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (cop.ge (Submodule.mem_top : (1 : 𝓞 E) ∈ ⊤))
  rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective (H.bar : 𝓞 E →+* 𝓞 E) H.bar.surjective] at hq
  obtain ⟨a, ha, rfl⟩ := hq
  have := o.t.act.hom a
  have := o.t.act.hom (H.bar a)
  have nat : ∀ n : ℕ, o.t.act.act n = 𝟙 o.t.G ^ n := fun n => by
    induction n with
    | zero =>
      have h := o.t.act.add 0 0
      rw [add_zero] at h
      rw [Nat.cast_zero, pow_zero]; exact mul_eq_left.1 h.symm
    | succ n ih => rw [Nat.cast_succ, o.t.act.add, ih, o.t.act.one, pow_succ]
  refine vtOver_unique o.t.cub hG ⟨inferInstance, o.t.semi.smooth, o.proper, o.t.semi.geomConnected⟩ o.t.sym l.odd _ _
    (o.t.rosatiAdj a) _ (fun x hx => hx a ha) (fun x hx => ?_) (fun x hx => ?_) h h'
  · have e : x ≫ o.t.act.act (p + H.bar a) = x := by rw [show p + H.bar a = 1 from hpq, o.t.act.one, Category.comp_id]
    rwa [o.t.act.add, MonObj.comp_mul, hx p hp, _root_.one_mul] at e
  · have m : ((l.M ^ 2 : ℕ) : 𝓞 E) ∈ l.Mb ^ 2 := by
      rw [Nat.cast_pow]
      exact Ideal.pow_mem_pow (Ideal.mul_le_left (l.prod.ge (Ideal.subset_span rfl))) 2
    have e := hx _ m
    rwa [nat, MonObj.comp_pow, Category.comp_id] at e
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
