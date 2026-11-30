-- Prove2me | solution 1 for GlobalTheory.TorsionSections.exists_section_secCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:00:06.020652+00:00
-- url     : https://prove2.me/submissions/7eefd62e-c317-4f8a-aec9-fdd8e447d69d

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_f4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelCoverField
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Theorems.hex_d0.hex_5a.Thm_GlobalTheory_TorsionSections_exists_ptCond
import Theorems.hex_f8.hex_a5.Thm_GlobalTheory_TorsionSections_ptCond_unique
import Theorems.hex_e6.hex_f5.Thm_GlobalTheory_TorsionSections_exists_section
import Theorems.hex_1b.hex_78.Thm_GlobalTheory_TorsionSections_torsion_ext
import Theorems.hex_55.hex_e3.Thm_GlobalTheory_TorsionSections_clopenCond_torsion_eq
import Theorems.hex_00.hex_c1.Thm_GlobalTheory_TorsionSections_map_fnOn_comp
import Theorems.hex_62.hex_59.Thm_GlobalTheory_TorsionSections_eta_pow
import Theorems.hex_42.hex_7e.Thm_GlobalTheory_TorsionSections_exists_secCond_iff
import Theorems.hex_24.hex_57.Thm_GlobalTheory_GrpTangent_finiteEtale_mulN_torsion
import Theorems.hex_49.hex_03.Thm_GlobalTheory_LatticeTorsion_existsUnique_torsion
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_c5.hex_8c.Thm_GlobalTheory_LevCover_ClopenCond_forall_finite
import Theorems.hex_a1.hex_bb.Thm_GlobalTheory_LevCover_M_pos
import Theorems.hex_f1.hex_dd.Thm_GlobalTheory_PairingLocus_exists_clopen_of_isLocallyNoetherian
import Theorems.hex_3c.hex_88.Thm_GlobalTheory_PairingLocus_pow_eq_one
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_da.hex_40.Thm_GlobalTheory_weilIs_unique_fieldPoint
import Theorems.hex_65.hex_26.Thm_P2M_GlobalTheory_LatticeTorsion_torsion__pow_eq_one_04fd1c95385b
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.TorsionSections
open GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {B F : Type} [CommRing B] [Field F] {b : Base l B} {S : Scheme.{0}} {s : S ⟶ Sp B}
namespace GlobalTheory.TorsionSections
theorem _root_.solution (hL : Out.Laws) [IsLocallyNoetherian S] (o : Obj D l b s) (sF : S ⟶ Sp F) {z : Fˣ}
    (hz : IsPrimitiveRoot z l.M) {e : 𝓞 E} (he : e ∈ Mc l) (he' : 1 - e ∈ l.Mb) {J : Type} [Finite J]
    {rep : J → D.La} (hrep : ∀ a, ∃ j d, a = rep j + l.M • d) (a a' : D.La) :
    ∃ σ : 𝟙_ (Over S) ⟶ o.t.G, ∀ (T : Over S) (y : T ⟶ o.t.G),
      SecCond o sF z e (H.bar (1 - e)) rep a a' T y ↔ y = toUnit T ≫ σ := by
  have hu : ∀ {T : Scheme.{0}} (g : T ⟶ S), IsUnit (l.M : Γ(T, ⊤)) := fun g => by
    have := (b.unit l.M (M_pos l)).map (fnOn (g ≫ s))
    rwa [map_natCast] at this
  have hab := ObjDim.isAbelianScheme o
  obtain ⟨-, hfin, het⟩ := GrpTangent.finiteEtale_mulN_torsion o.t.G (hu (𝟙 S))
  have hι := LatticeTorsion.torsionι_pow_eq_one o.t.G l.M
  have hη : ∀ (T : Over S) c, (toUnit T ≫ o.eta c) ^ l.M = 1 := fun T c => by
    rw [← MonObj.comp_pow, eta_pow, MonObj.comp_one]
  have hact := o.t.act.hom e
  have c1 := clopenCond_torsion_eq (n := l.M) (x := torsion.ι o.t.G l.M ≫ o.t.act.act e)
    (by rw [← MonObj.pow_comp, hι, MonObj.one_comp]) (hη _ (e • a))
  have c2 := ClopenCond.forall_finite (T := torsion o.t.G l.M) (J := J) fun j =>
    PairingLocus.exists_clopen_of_isLocallyNoetherian hL S (Obj.toPolAV o) l.M (torsion o.t.G l.M)
      (torsion.ι o.t.G l.M) (toUnit _ ≫ o.eta (H.bar (1 - e) • rep j))
      (Units.map (fnOn ((torsion o.t.G l.M).hom ≫ sF)).toMonoidHom (z ^ D.EF a' (H.bar (1 - e) • rep j)))
      (hu (torsion o.t.G l.M).hom) hι (hη _ _) (by
        rw [← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz.pow_eq_one, one_zpow, map_one])
  have c3 : ClopenCond (torsion o.t.G l.M) fun T h =>
      SecCond o sF z e (H.bar (1 - e)) rep a a' T (h ≫ torsion.ι o.t.G l.M) := by
    refine (c1.and c2).congr fun T h => ?_
    have h1 : ∀ c, h ≫ toUnit _ ≫ o.eta c = toUnit T ≫ o.eta c := fun c => by
      rw [← Category.assoc, toUnit_unique (h ≫ toUnit _) (toUnit T)]
    refine (and_iff_right (by rw [← MonObj.comp_pow, hι, MonObj.comp_one])).trans
      (and_congr (by rw [h1, Category.assoc]) (forall_congr' fun j => ?_))
    rw [map_fnOn_comp, ← Category.assoc h.left, Over.w h]
    exact iff_of_eq (congrArg (fun y => Out.WeilIs o.t.G o.t.PP.L l.M _ y _) (h1 _).symm)
  obtain ⟨t, ht⟩ : ∃ t, e * (1 - e) = l.M * t := by
    have : (1 - e) * e ∈ Ideal.span {(l.M : 𝓞 E)} := l.prod ▸ Ideal.mul_mem_mul he' he
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 this
    exact ⟨t, by rw [mul_comm e, ht]⟩
  have hf : ∀ x c, D.EF x (H.bar (1 - e) • c) = D.EF ((1 - e) • x) c := fun x c => (D.adj _ _ _).symm
  obtain ⟨σ, hσ⟩ := exists_section c3 fun k _ _ x => by
    obtain ⟨I, w, hw, HI⟩ := exists_secCond_iff o sF hz x
    replace HI := HI e he _ (Ideal.mem_map_of_mem _ he') J rep a a'
    obtain ⟨y, hy⟩ := exists_ptCond I (M_pos l) hw ht hf (rep := rep) a a'
    obtain ⟨u, rfl, -⟩ := LatticeTorsion.existsUnique_torsion o.t.G l.M y hy.1
    exact ⟨u, (HI _).2 hy, fun u' hu' => torsion_ext _ _ (ptCond_unique I (M_pos l) hw hf hrep
      (fun y y' c c' => weilIs_unique_fieldPoint S o.t.G o.t.PP.L o.t.PP.isLB k x l.M y y' c c') ((HI _).1 hu') hy)⟩
  refine ⟨σ ≫ torsion.ι o.t.G l.M, fun T y => ⟨fun hy => ?_, ?_⟩⟩
  · obtain ⟨u, rfl, -⟩ := LatticeTorsion.existsUnique_torsion o.t.G l.M y hy.1
    rw [(hσ T u).1 hy, Category.assoc]
  · rintro rfl
    rw [← Category.assoc]
    exact (hσ T _).2 rfl
end GlobalTheory.TorsionSections
