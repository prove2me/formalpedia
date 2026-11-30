-- Prove2me | solution 1 for GlobalTheory.SectionBaseChange.generates_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:34:05.637332+00:00
-- url     : https://prove2.me/submissions/f4f08b87-0e26-4522-9212-f174acdcf6e4

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_59.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_AppCompatGeneric
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.SectionBaseChange
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1
namespace GlobalTheory.SectionBaseChange
theorem _root_.solution (hS : SecBaseChangeSt) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S) (p : S) :
    ∃ V : S.Opens, p ∈ V ∧ ∀ (C : Type) [CommRing C] (t : Sp C ⟶ S), (∀ z, t z ∈ V) →
      ∀ θ : (LPow P.A P.L (1 : ℕ) (Over.mk t)).Sec,
        (∀ z : Sp C, ∃ y, (fst (Over.mk t) P.A).left y = z ∧ y ∈ nonzeroLocus θ) →
        ∀ s : (LPow P.A P.L (1 : ℕ) (Over.mk t)).Sec, ∃! a : C, ∀ j, ∀ y ∈ (LPow P.A P.L (1 : ℕ) (Over.mk t)).U j,
          gs (𝟙 _) y _ (s.f j) = cst (fst (Over.mk t) P.A).left y a * gs (𝟙 _) y _ (θ.f j) := by
  obtain ⟨V, hV, b, hb⟩ := hS S P 1 le_rfl p
  refine ⟨V, hV, fun C _ t ht => ?_⟩
  obtain ⟨t₀, rfl⟩ : ∃ t₀ : Spec (CommRingCat.of C) ⟶ (overRes (T := baseOver S) V).left,
      t₀ ≫ (overRes (T := baseOver S) V).hom = t :=
    ⟨IsOpenImmersion.lift V.ι t (by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact ht z), by
      show _ ≫ (V.ι ≫ 𝟙 S) = t
      rw [Category.comp_id]; exact IsOpenImmersion.lift_fac _ _ _⟩
  intro θ hθ s
  have pull : ∀ i, ∃ b' : LB.Sec (LPow P.A P.L (1 : ℕ) (baseAt t₀)),
      IsPullSec P.A P.L (1 : ℕ) (homAt t₀ ▷ P.A) (whiskerRight_snd (homAt t₀) P.A) (b i) b' := fun i => by
    have gen : ∀ (φ' : Fin 1 → ((baseAt t₀ ⊗ P.A).left ⟶ P.A.left))
        (_ : (fun _ : Fin 1 => (homAt t₀ ▷ P.A).left ≫ (snd (overRes (T := baseOver S) V) P.A).left) = φ'),
        ∃ s' : LB.Sec (LB.LinComb P.L φ' (fun _ => ((1 : ℕ) : ℤ))), ∀ j (le : LB.wchart P.L φ' j ≤
          (homAt t₀ ▷ P.A).left ⁻¹ᵁ LB.wchart P.L (fun _ : Fin 1 => (snd (overRes (T := baseOver S) V) P.A).left) j),
          s'.f j = ((baseAt t₀ ⊗ P.A).left.presheaf.map (homOfLE le).op).hom
            (((homAt t₀ ▷ P.A).left.app _).hom ((b i).f j)) := by
      rintro _ rfl
      exact ⟨DVR.pullSec P.L _ _ (b i) _, fun _ _ => rfl⟩
    obtain ⟨s', hs'⟩ := gen (fun _ => (snd (baseAt t₀) P.A).left)
      (funext fun _ => congrArg CommaMorphism.left (whiskerRight_snd (homAt t₀) P.A))
    exact ⟨s', fun j => hs' j _⟩
  choose b' hb' using pull
  obtain ⟨hli, hsp⟩ := hb C t₀ b' hb'
  have hq : Unique (Fin (1 ^ P.g)) := by rw [one_pow]; infer_instance
  rw [Set.range_unique] at hsp
  have li : ∀ r : Γ((baseAt t₀).left, ⊤),
      r • (SecM.ofSec P.A (b' hq.default) : SecM P.A P.L (1 : ℕ) (baseAt t₀)) = 0 → r = 0 := fun r hr =>
    Fintype.linearIndependent_iff.1 hli (fun _ => r) (by rw [Fintype.sum_unique]; exact hr) hq.default
  have sp : ∀ σ : SecM P.A P.L (1 : ℕ) (baseAt t₀), ∃ r : Γ((baseAt t₀).left, ⊤), r • SecM.ofSec P.A (b' hq.default) = σ :=
    fun σ => Submodule.mem_span_singleton.1 (hsp.ge Submodule.mem_top)
  have key : ∀ (r : Γ((baseAt t₀).left, ⊤)) (σ τ : LB.Sec (LPow P.A P.L (1 : ℕ) (baseAt t₀))),
      r • (SecM.ofSec P.A τ : SecM P.A P.L (1 : ℕ) (baseAt t₀)) = SecM.ofSec P.A σ ↔
      ∀ j, ∀ y ∈ (LPow P.A P.L (1 : ℕ) (baseAt t₀)).U j,
        gs (𝟙 _) y _ (σ.f j) = gs (fst (baseAt t₀) P.A).left y ⊤ r * gs (𝟙 _) y _ (τ.f j) := fun r σ τ => by
    have e : ∀ j, ∀ y ∈ (LPow P.A P.L (1 : ℕ) (baseAt t₀)).U j, gs (𝟙 _) y _ (liftHom P.A _ r * τ.f j) =
        gs (fst (baseAt t₀) P.A).left y ⊤ r * gs (𝟙 _) y _ (τ.f j) := fun j y hy =>
      (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) ((gs_res _ y le_top hy _).trans
        ((gs_pull (𝟙 _) (fst (baseAt t₀) P.A).left y ⊤ trivial _).trans (by rw [Category.id_comp]))) rfl)
    exact ⟨fun h j y hy => (congrArg (gs (𝟙 _) y _) (congrFun (congrArg Subtype.val h) j)).symm.trans (e j y hy),
      fun h => Subtype.ext (funext fun j => fn_ext fun y hy => (e j y hy).trans (h j y hy).symm)⟩
  obtain ⟨u, hu⟩ := sp (SecM.ofSec P.A θ)
  have un : IsUnit u := (baseAt t₀).left.toRingedSpace.isUnit_of_isUnit_germ ⊤ u fun z _ => by
    obtain ⟨y, rfl, hy⟩ := hθ z
    obtain ⟨j, hj, h⟩ := (mem_nonzeroLocus θ y).1 hy
    have h' := isUnit_of_mul_isUnit_left (((key u θ _).1 hu j y hj) ▸ h)
    rw [gs_stalkMap _ y ⊤ trivial, isUnit_map_iff, gs_eq _ _ ⊤ trivial] at h'
    exact h'
  obtain ⟨u, rfl⟩ := un
  obtain ⟨r, hr⟩ := sp (SecM.ofSec P.A s)
  have bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of C)).inv
  obtain ⟨a, ha⟩ := bij.2 (r * (u⁻¹).val)
  refine ⟨a, (key _ s θ).1 ?_, fun a' ha' => bij.1 ?_⟩
  · refine (congrArg (fun c : Γ((baseAt t₀).left, ⊤) =>
      c • (SecM.ofSec P.A θ : SecM P.A P.L (1 : ℕ) (baseAt t₀))) ha).trans ?_
    rw [← hu, smul_smul, Units.inv_mul_cancel_right, hr]
  · have e := (key _ s θ).2 ha'
    rw [← hu, smul_smul, ← hr, ← sub_eq_zero, ← sub_smul] at e
    exact ((Units.eq_mul_inv_iff_mul_eq u).2 (sub_eq_zero.1 (li _ e))).trans ha.symm
end GlobalTheory.SectionBaseChange
