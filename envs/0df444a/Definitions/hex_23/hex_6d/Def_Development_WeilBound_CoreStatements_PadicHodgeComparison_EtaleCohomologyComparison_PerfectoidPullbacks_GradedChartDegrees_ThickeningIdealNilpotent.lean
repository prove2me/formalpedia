-- Prove2me | Definitions.hex_23.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_ThickeningIdealNilpotent
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_ThickeningIdealNilpotent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T21:35:32.632819+00:00
-- url     : https://prove2.me/theorems/236d3059-a3a5-5c54-a802-9829a51462e1
-- title:
--   Thickening Ideal Nilpotent
-- statement:
--   Definitions and structural lemmas for Thickening Ideal Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/GradedChartDegrees/ThickeningIdealNilpotent.lean

import Mathlib
import Definitions.hex_10.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_GDSpec
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Theorems.hex_17.hex_dd.Thm_CrystallineSemistableComparison_Pb_Diso_GD_spec
import Theorems.hex_51.hex_1c.Thm_CrystallineSemistableComparison_Pb_Diso_isPdm
import Theorems.hex_08.hex_83.Thm_CrystallineSemistableComparison_Pb_Site_pt_hom
import Theorems.hex_0e.hex_26.Thm_CrystallineSemistableComparison_RL_pd_mor
import Theorems.hex_db.hex_2e.Thm_CrystallineSemistableComparison_pdI_l
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb.Diso
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
theorem l_mem_GI (T : Thick (smFun X q)) : ∀ x ∈ Ideal.span {(l : O)}, T.i x ∈ GI (l := l) T := by
  intro x hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul, map_natCast]
  exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
theorem Iom_le (T : Thick (smFun X q)) (m : ℕ) : Iom l O m ≤ (GJ (l := l) T m).comap (iG T m) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  exact Ideal.mem_map_of_mem _ (l_mem_GI T x hx)
def psG (T : Thick (smFun X q)) (m : ℕ) : Om l O m ⧸ Iom l O m →+* GB (l := l) T m ⧸ GJ (l := l) T m :=
  Ideal.quotientMap _ (iG T m) (Iom_le T m)
theorem ptCond (T : Thick (smFun X q)) (m : ℕ) :
    (Spec.map (CommRingCat.ofHom (thG (l := l) T m)) ≫ pt T) ≫ q =
      Spec.map (CommRingCat.ofHom ((psG T m).comp (κm l O m))) := by
  rw [Category.assoc]
  have h2 : pt T ≫ q = Spec.map (CommRingCat.ofHom (T.y.1.1.comp (Ideal.Quotient.mk ⊥))) := T.y.2
  rw [h2, ← Spec.map_comp]
  congr 1
  ext a
  change thG (l := l) T m (T.y.1.1 (Ideal.Quotient.mk ⊥ a)) = psG T m (κm l O m a)
  rw [show T.y.1.1 (Ideal.Quotient.mk ⊥ a) = Ideal.Quotient.mk T.J (T.i a) from T.w a]
  rfl
def ptG (T : Thick (smFun X q)) (m : ℕ) (h : OL l O) :
    (Lm h q m).Pt.obj (CommRingCat.of (GB (l := l) T m ⧸ GJ (l := l) T m)) :=
  ⟨(psG T m, Spec.map (CommRingCat.ofHom (thG (l := l) T m)) ≫ pt T), ptCond T m⟩
theorem thickening_ideal_nilpotent (T : Thick (smFun X q)) (m : ℕ) :
    (l ≠ 0 → IsNilpotent ((l : ℕ) : GB (l := l) T m)) ∧ (l = 0 → IsNilpotent (GJ (l := l) T m)) := by
  refine ⟨fun _ => ⟨m, ?_⟩, fun h => absurd h (Fact.out : l.Prime).ne_zero⟩
  rw [← map_natCast (Ideal.Quotient.mk (lm (l := l) T m)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _
theorem dp_G (h : OL l O) (T : Thick (smFun X q)) (m : ℕ) (hT : Good (l := l) T m) :
    IsDPMorphism (pdm h m) (GD T m hT) (iG T m) :=
  RL.pd_mor (Ideal.Quotient.mk _) (Ideal.Quotient.mk _) (Ideal.span {(l : O)}) (GI (l := l) T) (pdm h m) (GD T m hT) T.i
    (iG T m) Ideal.Quotient.mk_surjective (pdI_l l h.unit) (isPdm h m) (GD_spec T m hT) (l_mem_GI T) (fun _ => rfl)
def GObj (h : OL l O) (T : Thick (smFun X q)) (m : ℕ) (hT : Good (l := l) T m) : Thick (Lm h q m) :=
  mkT (GB (l := l) T m) (iG T m) (GJ (l := l) T m) (GD T m hT) (thickening_ideal_nilpotent T m) (dp_G h T m hT) (ptG T m h) (fun _ => rfl)
theorem lm_map {T T' : Thick (smFun X q)} (φ : T ⟶ T') (m : ℕ) : lm (l := l) T m ≤ (lm (l := l) T' m).comap φ.φ := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change φ.φ ((l : T.B) ^ m) ∈ lm (l := l) T' m
  rw [map_pow, map_natCast]
  exact Ideal.mem_span_singleton_self _
def gφ {T T' : Thick (smFun X q)} (φ : T ⟶ T') (m : ℕ) : GB (l := l) T m →+* GB (l := l) T' m :=
  Ideal.quotientMap _ φ.φ (lm_map φ m)
theorem GI_map {T T' : Thick (smFun X q)} (φ : T ⟶ T') : ∀ x ∈ GI (l := l) T, φ.φ x ∈ GI (l := l) T' := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Ideal.mem_sup_left (φ.hle hy)) (Ideal.mem_sup_right ?_)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  rw [map_mul, map_natCast]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
theorem dp_gφ {T T' : Thick (smFun X q)} (φ : T ⟶ T') (m : ℕ) (hT : Good (l := l) T m) (hT' : Good (l := l) T' m) :
    IsDPMorphism (GD T m hT) (GD T' m hT') (gφ φ m) :=
  RL.pd_mor (Ideal.Quotient.mk _) (Ideal.Quotient.mk _) (GI (l := l) T) (GI (l := l) T') (GD T m hT) (GD T' m hT') φ.φ
    (gφ φ m) Ideal.Quotient.mk_surjective hT.2.1 (GD_spec T m hT) (GD_spec T' m hT') (GI_map φ) (fun _ => rfl)
theorem GJ_le {T T' : Thick (smFun X q)} (φ : T ⟶ T') (m : ℕ) : GJ (l := l) T m ≤ (GJ (l := l) T' m).comap (gφ φ m) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_le_iff_le_comap]
  intro x hx
  exact Ideal.mem_map_of_mem _ (GI_map φ x hx)
theorem ptG_map (h : OL l O) {T T' : Thick (smFun X q)} (φ : T ⟶ T') (m : ℕ) :
    (Lm h q m).Pt.map (CommRingCat.ofHom (Ideal.quotientMap (GJ (l := l) T' m) (gφ φ m) (GJ_le φ m))) (ptG T m h) =
      ptG T' m h := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change (Ideal.quotientMap (GJ (l := l) T' m) (gφ φ m) (GJ_le φ m)).comp (psG T m) = psG T' m
    refine Ideal.Quotient.ringHom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun a => ?_))
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (φ.φ (T.i a))) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (T'.i a))
    rw [φ.comm]
  · change Spec.map (CommRingCat.ofHom (Ideal.quotientMap (GJ (l := l) T' m) (gφ φ m) (GJ_le φ m))) ≫
        (Spec.map (CommRingCat.ofHom (thG (l := l) T m)) ≫ pt T) = Spec.map (CommRingCat.ofHom (thG (l := l) T' m)) ≫ pt T'
    rw [Site.pt_hom φ, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext x
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (φ.φ x)) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (φ.φ x))
    rfl
def GMap (h : OL l O) {T T' : Thick (smFun X q)} (φ : T ⟶ T') (m : ℕ) (hT : Good (l := l) T m) (hT' : Good (l := l) T' m) :
    GObj h T m hT ⟶ GObj h T' m hT' :=
  mkH (gφ φ m) (fun r => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      change Ideal.Quotient.mk _ (φ.φ (T.i a)) = Ideal.Quotient.mk _ (T'.i a)
      rw [φ.comm]) (dp_gφ φ m hT hT') (GJ_le φ m) (ptG_map h φ m)
def GF (h : OL l O) (Q : ObjectProperty (Thick (smFun X q))) (m : ℕ) (hQ : ∀ T, Q T → Good (l := l) T m) :
    Q.FullSubcategory ⥤ Thick (Lm h q m) where
  obj T := GObj h T.obj m (hQ _ T.property)
  map φ := GMap h φ.hom m _ _
  map_id T := by
    refine CrystallineSemistableComparison.Pb.hom_ext ?_
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_)
    rfl
  map_comp φ ψ := by
    refine CrystallineSemistableComparison.Pb.hom_ext ?_
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_)
    rfl
end CrystallineSemistableComparison.Pb.Diso


