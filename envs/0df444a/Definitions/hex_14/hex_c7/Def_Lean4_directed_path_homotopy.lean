-- Prove2me | Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
-- name    : Lean4_directed_path_homotopy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:29:23.699438+00:00
-- url     : https://prove2.me/theorems/14c7673b-f38e-5551-a945-78ee79f5e44a
-- title:
--   directed path homotopy
-- statement:
--   Definitions and structural lemmas for directed path homotopy, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_path_homotopy.lean

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_cd.hex_0a.Def_Lean4_trans_refl
import Mathlib.Topology.Homotopy.Path
import Theorems.hex_21.hex_76.Thm_Dipath_Dihomotopy_refl_trans_reparam_dipath
import Theorems.hex_a5.hex_4a.Thm_Dipath_Dihomotopy_trans_refl_reparam_dipath
import Theorems.hex_87.hex_af.Thm_DirectedMap_DihomotopicRel_equivalence
import Theorems.hex_e3.hex_3c.Thm_DirectedMap_Dihomotopic_equivalence
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_61.hex_cb.Thm_DirectedUnitInterval_directed_path_bounded
import Theorems.hex_1c.hex_62.Thm_DirectedUnitInterval_directed_path_source_le_target
import Theorems.hex_fd.hex_93.Thm_DirectedUnitInterval_isDipath_identityPath
import Theorems.hex_5f.hex_fc.Thm_DirectedUnitInterval_isDipath_of_isDipath_comp_id
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_84.hex_69.Thm_SplitDipath_first_trans_second_reparam_eq_self
import Theorems.hex_5e.hex_15.Thm_SplitPath_first_trans_second_reparam_eq_self
import Theorems.hex_9f.hex_7c.Thm_directed_interpolate
import Theorems.hex_de.hex_2d.Thm_interpolate_constant_apply
import Theorems.hex_d5.hex_a1.Thm_unitIAux_double_mem_I
import Theorems.hex_1b.hex_36.Thm_unitIAux_double_sub_one_mem_I
import Theorems.hex_9f.hex_78.Thm_unitIAux_has_T_half
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe


set_option autoImplicit true
universe u v
open unitIAux
open DirectedUnitInterval
open scoped unitInterval
variable {X : Type u} {Y : Type v}
variable [DirectedSpace X] [DirectedSpace Y]
variable {x y z : X}
noncomputable section
namespace Dipath
abbrev Dihomotopy (p₀ p₁ : Dipath x y) :=
  DirectedMap.DihomotopyRel p₀.toDirectedMap p₁.toDirectedMap {0, 1}
namespace Dihomotopy
section
variable {p₀ p₁ : Dipath x y}
@[simp]
lemma source (F : Dihomotopy p₀ p₁) (t : I) : F (t, 0) = x := by
  calc F (t, 0)
    _ = p₀ 0 := DirectedMap.DihomotopyRel.eq_fst _ _ (.inl rfl)
    _ = x := p₀.source
@[simp]
lemma target (F : Dihomotopy p₀ p₁) (t : I) : F (t, 1) = y := by
  calc F (t, 1)
    _ = p₀ 1 := DirectedMap.DihomotopyRel.eq_fst _ _ (.inr rfl)
    _ = y := p₀.target
def hom_to_dihom (F : Path.Homotopy p₀.toPath p₁.toPath)
    (HF : DirectedMap.Directed F.toContinuousMap) : Dihomotopy p₀ p₁ where
  toFun := F.toFun
  continuous_toFun := F.continuous_toFun
  directed_toFun := HF
  map_zero_left := F.map_zero_left
  map_one_left := F.map_one_left
  prop' := F.prop'
def dihom_to_hom (F : Dihomotopy p₀ p₁) : Path.Homotopy p₀.toPath p₁.toPath where
  toFun := F.toFun
  continuous_toFun := F.continuous_toFun
  map_zero_left := F.map_zero_left
  map_one_left := F.map_one_left
  prop' := F.prop'
instance coe_dihom_to_hom : Coe (Dihomotopy p₀ p₁) (Path.Homotopy p₀.toPath p₁.toPath) :=
  ⟨fun F => F.dihom_to_hom⟩
def eval (F : Dihomotopy p₀ p₁) (t : I) : Dipath x y where
  toPath := {
    toContinuousMap := (F.toDihomotopy.curry t).toContinuousMap
    source' := F.source t
    target' := F.target t
  }
  dipath_toPath := DirectedUnitInterval.isDipath_of_isDipath_comp_id
    $ (F.toDihomotopy.curry t).directed_toFun DirectedUnitInterval.IdentityPath
      DirectedUnitInterval.isDipath_identityPath
@[simp]
lemma coe_eval (F : Dihomotopy p₀ p₁) (t : I) :
  (⇑(F.eval t) : I → X)  = ⇑(F.toDihomotopy.curry t) := rfl
@[simp]
lemma eval_zero (F : Dihomotopy p₀ p₁) : F.eval 0 = p₀ := by
  ext t
  change F.toDihomotopy (0, t) = p₀ t
  exact F.toDihomotopy.apply_zero t
@[simp]
lemma eval_one (F : Dihomotopy p₀ p₁) : F.eval 1 = p₁ := by
  ext t
  change F.toDihomotopy (1, t) = p₁ t
  exact F.toDihomotopy.apply_one t
end
section
variable {p₀ p₁ p₂ : Dipath x y}
@[simps!]
def refl (p : Dipath x y) : Dihomotopy p p :=
  DirectedMap.DihomotopyRel.refl p.toDirectedMap {0, 1}
def trans (F : Dihomotopy p₀ p₁) (G : Dihomotopy p₁ p₂) : Dihomotopy p₀ p₂ :=
  DirectedMap.DihomotopyRel.trans F G
def cast {p₀ p₁ q₀ q₁ : Dipath x y} (F : Dihomotopy p₀ p₁) (h₀ : p₀ = q₀) (h₁ : p₁ = q₁) :
    Dihomotopy q₀ q₁ :=
  DirectedMap.DihomotopyRel.cast F (congr_arg _ h₀) (congr_arg _ h₁)
end
section
variable {p₀ q₀ : Dipath x y} {p₁ q₁ : Dipath y z}
section hcomp_aux
variable (F : Dihomotopy p₀ q₀) (G: Dihomotopy p₁ q₁) (s t : I) (ht: t = half_I)
lemma hcomp_apply_half_left (ht: t = half_I) :
    (dihom_to_hom F).hcomp (dihom_to_hom G) (s, t) = F (s, 1) := by
  rw [Path.Homotopy.hcomp_apply]
  have ht_coe : (t : ℝ) = 2⁻¹ := Subtype.coe_inj.mpr ht
  have : (t : ℝ) ≤ 2⁻¹ := by linarith
  simp [this, ht_coe]
lemma hcomp_apply_half_right (ht: t = half_I) :
    (dihom_to_hom F).hcomp (dihom_to_hom G) (s, t) = G (s, 0) := by
  rw [Path.Homotopy.hcomp_apply]
  have ht_coe : (t : ℝ) = 2⁻¹ := Subtype.coe_inj.mpr ht
  split_ifs <;> simp [ht_coe]
lemma hcomp_apply_left (ht : (t : ℝ) ≤ 2⁻¹) :
    (dihom_to_hom F).hcomp (dihom_to_hom G) (s, t) = F (s, ⟨2 * t, double_mem_I ht⟩) := by
  rw [Path.Homotopy.hcomp_apply]
  simp [ht]
  rfl
lemma hcomp_apply_right (ht : 2⁻¹ ≤ (t : ℝ)) :
    (dihom_to_hom F).hcomp (dihom_to_hom G) (s, t) = G (s, ⟨2 * t - 1, double_sub_one_mem_I ht⟩) := by
  rw [Path.Homotopy.hcomp_apply]
  simp [ht]
  split_ifs
  · have : (t : ℝ) = 2⁻¹ := by linarith
    simp [this]
  · rfl
lemma hcomp_first_case (F : Dihomotopy p₀ q₀) (G : Dihomotopy p₁ q₁) {a₀ a₁ : I × I} {γ : Path a₀ a₁}
  (γ_dipath : IsDipath γ) (ht₁ : (a₁.2 : ℝ) ≤ 2⁻¹) :
    IsDipath (γ.map ((dihom_to_hom F).hcomp (dihom_to_hom G)).continuous_toFun) := by
  obtain ⟨s₀, t₀⟩ := a₀
  obtain ⟨s₁, t₁⟩ := a₁

  set Γ := (dihom_to_hom F).hcomp (dihom_to_hom G)
  set γ_as_dipath := Dipath.of_isDipath γ_dipath
  set γ₁ := γ_as_dipath.of_product_fst
  set γ₂ := γ_as_dipath.of_product_snd

  set p := Dipath.dipath_product γ₁ (Dipath.stretch_up γ₂ ht₁)
  set p' := p.map (F.toDirectedMap)

  have h : ∀ (s t : I), (h : (t : ℝ) ≤ 2⁻¹) → Γ (s, t) = F (s, ⟨2 * (t : ℝ), double_mem_I h⟩) := by
    intros s t ht
    rw [Path.Homotopy.hcomp_apply (dihom_to_hom F) (dihom_to_hom G) (s, t)]
    simp [ht]
    rfl

  have ht₀ : (t₀ : ℝ) ≤ 2⁻¹ :=
    le_trans (Subtype.coe_le_coe.mpr (directed_path_source_le_target γ_dipath.2)) ht₁

  have hpath : γ.map ((dihom_to_hom F).hcomp (dihom_to_hom G)).continuous_toFun = (p'.cast (h s₀ t₀ ht₀) (h s₁ t₁ ht₁)).toPath := by
    ext t
    exact h (γ t).1 (γ t).2 (le_trans (directed_path_bounded γ_dipath.2 t).2 ht₁)
  rw [hpath]
  exact (p'.cast (h s₀ t₀ ht₀) (h s₁ t₁ ht₁)).dipath_toPath
lemma hcomp_second_case (F : Dihomotopy p₀ q₀) (G : Dihomotopy p₁ q₁) {a₀ a₁ : I × I}
  {γ : Path a₀ a₁} (γ_dipath : IsDipath γ) (ht₀ : 2⁻¹ ≤ (a₀.2 : ℝ)) :
    IsDipath (γ.map ((dihom_to_hom F).hcomp (dihom_to_hom G)).continuous_toFun) := by
  obtain ⟨s₀, t₀⟩ := a₀
  obtain ⟨s₁, t₁⟩ := a₁

  set Γ := (dihom_to_hom F).hcomp (dihom_to_hom G)
  set γ_as_dipath := Dipath.of_isDipath γ_dipath
  set γ₁ := γ_as_dipath.of_product_fst
  set γ₂ := γ_as_dipath.of_product_snd

  set p := Dipath.dipath_product γ₁ (Dipath.stretch_down γ₂ ht₀)
  set p' := p.map G.toDirectedMap

  have h : ∀ (s t : I), (h : (2⁻¹ : ℝ) ≤ ↑t) →
    Γ (s, t) = G (s, ⟨2 * (t : ℝ) - 1, double_sub_one_mem_I h⟩) := by
    intros s t ht
    rw [Path.Homotopy.hcomp_apply (dihom_to_hom F) (dihom_to_hom G) (s, t)]
    split_ifs with ht'
    · simp at ht'
      have : ↑t = (2⁻¹ : ℝ) := by linarith
      simp [this]
    · rfl

  have ht₁ : 2⁻¹ ≤ (t₁ : ℝ) := le_trans ht₀ (Subtype.coe_le_coe.mpr (directed_path_source_le_target γ_dipath.2))
  have hpath : γ.map ((dihom_to_hom F).hcomp (dihom_to_hom G)).continuous_toFun = (p'.cast (h s₀ t₀ ht₀) (h s₁ t₁ ht₁)).toPath := by
    ext x
    exact h (γ x).1 (γ x).2 (le_trans ht₀ (directed_path_bounded γ_dipath.2 x).1)
  rw [hpath]
  exact (p'.cast (h s₀ t₀ ht₀) (h s₁ t₁ ht₁)).dipath_toPath
end hcomp_aux
def hcomp (F : Dihomotopy p₀ q₀) (G : Dihomotopy p₁ q₁) :
    Dihomotopy (p₀.trans p₁) (q₀.trans q₁) := by
  set Fₕ := dihom_to_hom F
  set Gₕ := dihom_to_hom G
  set Γ := Fₕ.hcomp Gₕ
  have : DirectedMap.Directed Γ.toContinuousMap := by
    rintro ⟨s₀, t₀⟩ ⟨s₁, t₁⟩ γ γ_dipath
    set γ_as_dipath := Dipath.of_isDipath γ_dipath
    set γ₁ := γ_as_dipath.of_product_fst
    set γ₂ := γ_as_dipath.of_product_snd

    by_cases ht₁ : (↑t₁ : ℝ) ≤ 2⁻¹
    case pos => exact hcomp_first_case F G γ_dipath ht₁

    by_cases ht₀ : (↑t₀ : ℝ) < 2⁻¹
    case neg => exact hcomp_second_case F G γ_dipath (by linarith)

    -- Complicated
    push_neg at ht₁
    cases' has_T_half (γ.map continuous_snd) ht₀ ht₁ with T hT
    obtain ⟨hT₀, ⟨hT₁, hT_half⟩⟩ := hT

    /- Split γ into two parts (one with image in I × [0, 2⁻¹], the other with image in I × [2⁻¹, 1])-/
    set a₁ := SplitDipath.FirstPart γ_as_dipath T
    set a₂ := SplitDipath.SecondPart γ_as_dipath T

    /- Create two new paths, where the first coordinate is stretched and the second coordinate remains the same -/
    set p₁ := SplitDipath.FirstPart γ₁ T
    set p₂ := SplitDipath.SecondPart γ₁ T

    set p₁' := DirectedMap.Dihomotopy.FirstPartStretch γ₂ hT_half (le_of_lt ht₀)
    set p₂' := DirectedMap.Dihomotopy.SecondPartStretch γ₂ hT_half (le_of_lt ht₁)

    set q₁ := (Dipath.dipath_product p₁ p₁').map F.toDirectedMap
    set q₂ := (Dipath.dipath_product p₂ p₂').map G.toDirectedMap

    set φ := SplitDipath.trans_reparam_map hT₀ hT₁
    have φ₀ : φ 0 = 0 := Subtype.ext $ SplitPath.trans_reparam_zero T
    have φ₁ : φ 1 = 1 := Subtype.ext $ SplitPath.trans_reparam_one hT₁

    have hγT_eq_half : ((γ T).2 : ℝ) = 2⁻¹ := Subtype.coe_inj.mpr hT_half
    have hγT_le_half : ((γ T).2 : ℝ) ≤ 2⁻¹ := le_of_eq hγT_eq_half

    set r₁ := q₁.cast (hcomp_apply_left F G s₀ t₀ (le_of_lt ht₀)) (hcomp_apply_half_left F G (γ T).1 (γ T).2 hT_half)
    set r₂ := q₂.cast (hcomp_apply_half_right F G (γ T).1 (γ T).2 hT_half) (hcomp_apply_right F G s₁ t₁ (le_of_lt ht₁))

    suffices hpath : γ.map Γ.continuous_toFun = ((r₁.trans r₂).reparam φ φ₀ φ₁).toPath by
      rw [hpath]
      exact ((r₁.trans r₂).reparam φ φ₀ φ₁).dipath_toPath
    ext t

    have hr₁a₁ : r₁.toPath = a₁.toPath.map Γ.continuous_toFun := by
      ext x
      have this : ((a₁ x).2 : ℝ) ≤ 2⁻¹ := le_trans (directed_path_bounded a₁.dipath_toPath.2 _).2 hγT_le_half
      calc r₁ x
        _ = F ((a₁ x).1, ⟨2 * ((a₁ x).2 : ℝ), double_mem_I this⟩)
              := rfl
        _ = if h : ((a₁ x).2 : ℝ) ≤ 1/2
                then F ((a₁ x).1, ⟨2 * ((a₁ x).2 : ℝ), double_mem_I this⟩)
                else G ((a₁ x).1, ⟨2 * ((a₁ x).2 : ℝ) - 1, by { apply double_sub_one_mem_I (le_of_lt _); convert h; norm_num }⟩)
              := by apply Eq.symm; apply dif_pos; convert this using 1; norm_num
        _ = if h : ((a₁ x).2 : ℝ) ≤ 1/2
                then Fₕ.eval (a₁ x).1 ⟨2 * ((a₁ x).2 : ℝ), double_mem_I this⟩
                else Gₕ.eval (a₁ x).1 ⟨2 * ((a₁ x).2 : ℝ) - 1, by { apply double_sub_one_mem_I (le_of_lt _); convert h; norm_num }⟩
              := rfl
        _ = (Fₕ.hcomp Gₕ) (a₁ x)
              := (Path.Homotopy.hcomp_apply Fₕ Gₕ (a₁ x)).symm
        _ = Γ (a₁ x)
              := rfl
        _ = (a₁.toPath.map Γ.continuous_toFun) x
              := rfl
    have hr₂a₂ : r₂.toPath = a₂.toPath.map Γ.continuous_toFun := by
      ext x
      have : 2⁻¹ ≤ ((a₂ x).2 : ℝ) := by
        calc (2⁻¹ : ℝ)
          _ = ↑(γ T).2   := Subtype.coe_inj.mpr hT_half.symm
          _ ≤  ↑(a₂ x).2 := (directed_path_bounded a₂.dipath_toPath.2 _).1

      calc r₂.toPath x
        _ = G ((a₂ x).1, ⟨2 * ((a₂ x).2 : ℝ) - 1, double_sub_one_mem_I this⟩)
              := rfl
        _ = if h : ((a₂ x).2 : ℝ) ≤ 1/2
                then F ((a₂ x).1, ⟨2 * ((a₂ x).2 : ℝ), by { apply double_mem_I; convert h using 1; norm_num }⟩)
                else G ((a₂ x).1, ⟨2 * ((a₂ x).2 : ℝ) - 1,  by { apply double_sub_one_mem_I (le_of_lt _); convert h using 1; norm_num }⟩)
              := by
                split_ifs with h
                · have : ((a₂ x).2 : ℝ) ≤ 2⁻¹ := by convert h using 1; norm_num
                  have ha₂x : ((a₂ x).2 : ℝ) = 2⁻¹ := by linarith
                  have : G (_, 0) = F (_, 1) := Eq.trans (G.source (a₂ x).1) (F.target (a₂ x).1).symm
                  convert this <;> rw [ha₂x] <;> norm_num
                · rfl
        _ = if h : ((a₂ x).2 : ℝ) ≤ 1/2
                then Fₕ.eval (a₂ x).1 ⟨2 * ((a₂ x).2 : ℝ), by { apply double_mem_I; convert h using 1; norm_num }⟩
                else Gₕ.eval (a₂ x).1 ⟨2 * ((a₂ x).2 : ℝ) - 1, by { apply double_sub_one_mem_I (le_of_lt _); convert h using 1; norm_num }⟩
              := rfl
        _ = (Fₕ.hcomp Gₕ) (a₂ x)
              := (Path.Homotopy.hcomp_apply Fₕ Gₕ (a₂ x)).symm
        _ = Γ (a₂ x)
              := rfl
        _ = (a₂.toPath.map Γ.continuous_toFun) x
              := rfl

    calc (Γ ∘ γ) t
      _ = Γ (γ t)
            := rfl
      _ = Γ (((a₁.trans a₂).reparam φ φ₀ φ₁) t)
            := by rw [←SplitDipath.first_trans_second_reparam_eq_self γ_as_dipath hT₀ hT₁]; rfl
      _ = ((a₁.trans a₂).toPath.map Γ.continuous_toFun).reparam φ φ.continuous_toFun φ₀ φ₁ t
            := rfl
      _ = ((a₁.toPath.trans a₂.toPath).map Γ.continuous_toFun).reparam φ φ.continuous_toFun φ₀ φ₁ t
            := rfl
      _ = ((a₁.toPath.map Γ.continuous_toFun).trans (a₂.toPath.map Γ.continuous_toFun)).reparam φ φ.continuous_toFun φ₀ φ₁ t
            := by rw [Path.map_trans a₁.toPath a₂.toPath (Γ.continuous_toFun)]
      _ = (r₁.toPath.trans r₂.toPath).reparam φ φ.continuous_toFun φ₀ φ₁ t
            := by rw [hr₁a₁, hr₂a₂]; rfl
      _ = (r₁.trans r₂).reparam φ φ₀ φ₁ t
            := rfl
  exact hom_to_dihom Γ this
end
def reparam (p : Dipath x y) (f : D(I, I)) (g : D(I, I)) (hf_le_g : ∀ (t : I), f t ≤ g t)
  (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) (hg₀ : g 0 = 0) (hg₁ : g 1 = 1) :
    Dihomotopy (p.reparam f hf₀ hf₁) (p.reparam g hg₀ hg₁) where
  toFun := p.comp (interpolate f.toContinuousMap g.toContinuousMap)
  map_zero_left := fun x => by { unfold interpolate; norm_num; rfl }
  map_one_left := fun x => by { unfold interpolate; norm_num; rfl }
  prop' := fun t x hx => by
    simp
    cases' hx with hx hx
    · have : g 0 = f 0 := hg₀.trans (hf₀.symm)
      rw [hx]
      calc (p ((interpolate f.toContinuousMap g.toContinuousMap) (t, 0)))
        _ = p (f 0) := by rw [interpolate_constant_apply f.toContinuousMap g.toContinuousMap 0 (f 0) rfl this t]
    · have : g 1 = f 1 := hg₁.trans (hf₁.symm)
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      calc (p ((interpolate f.toContinuousMap g.toContinuousMap) (t, 1)))
        _ = p (f 1) := by rw [interpolate_constant_apply f.toContinuousMap g.toContinuousMap 1 (f 1) rfl this t]
  directed_toFun := fun t₀ t₁ γ γ_dipath =>
    (p.toDirectedMap).directed_toFun (γ.map _) (directed_interpolate f g hf_le_g γ γ_dipath)
def trans_refl (p : Dipath x y) : Dihomotopy p (p.trans (Dipath.refl y)) := by
  set f : D(I, I) := DirectedMap.id I
  set g : D(I, I) := TransReflReparamAuxMap
  have hf_le_g : ∀ (t : I), f t ≤ g t := by
    intro t
    apply Subtype.coe_le_coe.mp
    dsimp [f, g, TransReflReparamAuxMap, Path.Homotopy.transReflReparamAux]
    show (t : ℝ) ≤ ite ((t : ℝ) ≤ 1 / 2) ((2 : ℝ) * (t : ℝ)) 1
    split_ifs
    · have : 0 ≤ (t : ℝ) := t.2.1
      linarith
    · exact t.2.2
  convert reparam p f g hf_le_g (rfl) (rfl)
    (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
    (Subtype.ext Path.Homotopy.transReflReparamAux_one)
  · ext t
    rfl
  · exact trans_refl_reparam_dipath p
def refl_trans (p : Dipath x y) : Dihomotopy ((Dipath.refl x).trans p) p := by
  set f : D(I, I) := ReflTransReparamAuxMap
  set g : D(I, I) := DirectedMap.id I
  have hf_le_g : ∀ (t : I), f t ≤ g t := fun t => by
    apply Subtype.coe_le_coe.mp
    dsimp [f, g, ReflTransReparamAuxMap, ReflTransReparamAux]
    show ite ((t : ℝ) ≤ 1 / 2) 0 ((2 : ℝ) * (t : ℝ) - 1) ≤ (t : ℝ)
    split_ifs
    · exact t.2.1
    · linarith [t.2.2]

  convert reparam p f g hf_le_g (Subtype.ext reflTransReparamAux_zero)
    (Subtype.ext reflTransReparamAux_one) (rfl) (rfl)
  · exact refl_trans_reparam_dipath p
  · ext t
    rfl
def refl_trans_to_reparam_trans_refl (p : Dipath x y) (f : D(I, I)) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    Dihomotopy ((Dipath.refl x).trans p) ((p.reparam f hf₀ hf₁).trans (Dipath.refl y)) := by
  set φ₁ : D(I, I) := ReflTransReparamAuxMap
  set φ₂ : D(I, I) := f.comp TransReflReparamAuxMap

  have hφ₁_le_φ₂ : ∀ (t : I), φ₁ t ≤ φ₂ t := by
    intro t
    apply Subtype.coe_le_coe.mp
    dsimp [φ₁, φ₂, ReflTransReparamAuxMap, ReflTransReparamAux, TransReflReparamAuxMap, Path.Homotopy.transReflReparamAux, DirectedMap.comp]
    show ite ((t : ℝ) ≤ 1 / 2) 0 ((2 : ℝ) * (t : ℝ) - 1) ≤ (f ⟨ite ((t : ℝ) ≤ 1 / 2) ((2 : ℝ) * (t : ℝ)) 1, _⟩ : ℝ)
    by_cases h : (t : ℝ) ≤ 2⁻¹ <;> simp [h]
    · exact (f _).2.1
    · have : (t : ℝ) ≤ 1 := t.2.2
      simp [hf₁]
      linarith

  have hφ₂₀ : φ₂ 0 = 0 := by
    show f ⟨Path.Homotopy.transReflReparamAux 0, _⟩ = 0
    nth_rewrite 3 [←hf₀]
    congr
    exact Path.Homotopy.transReflReparamAux_zero

  have hφ₂₁ : φ₂ 1 = 1 := by
    show f ⟨Path.Homotopy.transReflReparamAux 1, _⟩ = 1
    nth_rewrite 3 [←hf₁]
    congr
    exact Path.Homotopy.transReflReparamAux_one

  convert reparam p φ₁ φ₂ hφ₁_le_φ₂ (Subtype.ext reflTransReparamAux_zero)
    (Subtype.ext reflTransReparamAux_one) hφ₂₀ hφ₂₁
  · exact refl_trans_reparam_dipath p
  · rw [trans_refl_reparam_dipath (p.reparam f hf₀ hf₁)]
    ext
    rfl
@[simps!]
def map {p q : Dipath x y} (F : Dihomotopy p q) (f : D(X, Y)) :
    Dihomotopy (p.map f) (q.map f) where
  toFun := f ∘ F
  map_zero_left := fun _ => by simp
  map_one_left := fun _ => by simp
  prop' := fun t s hs => by
    unfold DirectedMap.prod_const_fst DirectedMap.prod_map_mk

    cases' hs with hs hs
    case inl =>
      simp [hs]
      calc (f (F (t ,0)))
        _ = (f x) := by simp

    case inr => -- s = 1
      have : s = 1 := Set.mem_singleton_iff.mp hs
      simp [this]
      calc (f (F (t ,1)))
        _ = (f y) := by simp
  directed_toFun := (f.comp F.toDirectedMap).directed_toFun
end Dihomotopy
section
variable (p₀ p₁ : Dipath x y)
def PreDihomotopic : Prop := Nonempty (Dihomotopy p₀ p₁)
def Dihomotopic : Prop := Relation.EqvGen PreDihomotopic p₀ p₁
end
namespace Dihomotopic
lemma equivalence : Equivalence (@Dihomotopic X _ x y) := by apply Relation.EqvGen.is_equivalence
lemma map {p q : Dipath x y} (h : p.Dihomotopic q) (f : D(X, Y)) :
    Dihomotopic (p.map f) (q.map f) :=
  Relation.EqvGen.rec
    (fun _ _ h => Relation.EqvGen.rel _ _ ⟨h.some.map f⟩)
    (fun x => Relation.EqvGen.refl (x.map f))
    (fun _ _ _ h => Relation.EqvGen.symm _ _ h)
    (fun _ _ _ _ _ h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂)
  h
lemma hcomp_aid_left {p₀ p₁ : Dipath x y} (q : Dipath y z) (hp : p₀.Dihomotopic p₁) :
    (p₀.trans q).Dihomotopic (p₁.trans q) :=
  Relation.EqvGen.rec
    (fun _ _ h => Relation.EqvGen.rel _ _ ⟨h.some.hcomp (Dihomotopy.refl q)⟩)
    (fun p => Relation.EqvGen.refl (p.trans q))
    (fun _ _ _ h => Relation.EqvGen.symm _ _ h)
    (fun _ _ _ _ _ h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂)
  hp
lemma hcomp_aid_right (p : Dipath x y) {q₀ q₁ : Dipath y z} (hq : q₀.Dihomotopic q₁) :
    (p.trans q₀).Dihomotopic (p.trans q₁) :=
  Relation.EqvGen.rec
    (fun _ _ h => Relation.EqvGen.rel _ _ ⟨(Dihomotopy.refl p).hcomp h.some⟩)
    (fun q => Relation.EqvGen.refl (p.trans q))
    (fun _ _ _ h => Relation.EqvGen.symm _ _ h)
    (fun _ _ _ _ _ h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂)
  hq
lemma hcomp {p₀ p₁ : Dipath x y} {q₀ q₁ : Dipath y z} (hp : p₀.Dihomotopic p₁)
    (hq : q₀.Dihomotopic q₁) : (p₀.trans q₀).Dihomotopic (p₁.trans q₁) :=
  Relation.EqvGen.rec
    (fun p₀ p₁ hp₀_p₁ => by
      exact Relation.EqvGen.rec
          (fun _ _ hq₀_q₁ => Relation.EqvGen.rel _ _ ⟨hp₀_p₁.some.hcomp hq₀_q₁.some⟩)
          (fun q => Relation.EqvGen.rel _ _ ⟨hp₀_p₁.some.hcomp (Dihomotopy.refl q)⟩)
          (fun q₀ q₁ _ hp₀q₀_p₁q₁ => by
              have hp₀q₁_p₁q₂ := hcomp_aid_left q₁ (Relation.EqvGen.rel _ _ hp₀_p₁)
              have hp₁q₁_p₀q₀ := Relation.EqvGen.symm _ _ hp₀q₀_p₁q₁
              have hp₀q₀_p₁q₀ := hcomp_aid_left q₀ (Relation.EqvGen.rel _ _ hp₀_p₁)
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hp₀q₁_p₁q₂ hp₁q₁_p₀q₀) hp₀q₀_p₁q₀
          )
          (fun q₀ q₁ q₂ hq₀_q₁ hq₁_q₂ _ _ => by
              have hp₀q₀_p₀q₁ := hcomp_aid_right p₀ hq₀_q₁
              have hp₀q₁_p₀q₂ := hcomp_aid_right p₀ hq₁_q₂
              have hp₀q₂_p₁q₂ := hcomp_aid_left q₂ (Relation.EqvGen.rel _ _ hp₀_p₁)
              exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hp₀q₀_p₀q₁ hp₀q₁_p₀q₂) hp₀q₂_p₁q₂
          )
        hq
    )
    (fun p => by
      exact Relation.EqvGen.rec
          (fun _ _ h => hcomp_aid_right p (Relation.EqvGen.rel _ _ h))
          (fun q => Relation.EqvGen.refl (p.trans q))
          (fun _ _ _ h => Relation.EqvGen.symm _ _ h)
          (fun _ _ _ _ _ h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂)
        hq
    )
    (fun p₀ p₁ hp₀_p₁ _ => by
      have hp₁_p₀ := Relation.EqvGen.symm _ _ hp₀_p₁
      exact Relation.EqvGen.rec
          (fun q₀ q₁ hq₀_q₁ => by
            have hp₁q₀_p₀q₀ := hcomp_aid_left q₀ hp₁_p₀
            have hp₀q₀_p₀q₁ := hcomp_aid_right p₀ (Relation.EqvGen.rel _ _ hq₀_q₁)
            exact Relation.EqvGen.trans _ _ _ hp₁q₀_p₀q₀ hp₀q₀_p₀q₁
          )
          (fun q => hcomp_aid_left q hp₁_p₀)
          (fun q₀ q₁ hq₀_q₁ _ => by
            have hp₁q₁_p₁q₀ := hcomp_aid_right p₁ (Relation.EqvGen.symm _ _ hq₀_q₁)
            have hp₁q₀_p₀q₀ := hcomp_aid_left q₀ (Relation.EqvGen.symm _ _ hp₀_p₁)
            exact Relation.EqvGen.trans _ _ _ hp₁q₁_p₁q₀ hp₁q₀_p₀q₀
          )
          (fun q₀ q₁ q₂ _ _ hp₁q₀_p₀q₁ hp₁q₁_p₀q₂ => by
            have hp₀q₁_p₁q₁ := hcomp_aid_left q₁ hp₀_p₁
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hp₁q₀_p₀q₁ hp₀q₁_p₁q₁) hp₁q₁_p₀q₂
          )
        hq
    )
    (fun p₀ p₁ p₂ hp₀_p₁ hp₁_p₂ _ _ => by
      exact Relation.EqvGen.rec
          (fun q₀ q₁ hq₀_q₁ => by
            have hp₀q₁_p₁q₀ := hcomp_aid_left q₀ hp₀_p₁
            have hp₁q₀_p₂q₀ := hcomp_aid_left q₀ hp₁_p₂
            have hp₂q₀_p₂q₁ := hcomp_aid_right p₂ (Relation.EqvGen.rel _ _ hq₀_q₁)
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hp₀q₁_p₁q₀ hp₁q₀_p₂q₀) hp₂q₀_p₂q₁
          )
          (fun q => by
            have hp₀q_p₁q := hcomp_aid_left q hp₀_p₁
            have hp₁q_p₂q := hcomp_aid_left q hp₁_p₂
            exact Relation.EqvGen.trans _ _ _ hp₀q_p₁q hp₁q_p₂q
          )
          (fun q₀ q₁ hq₀_q₁ hp₀q₀_p₂q₁ => by
            have hq₁_q₀ := Relation.EqvGen.symm _ _ hq₀_q₁
            have hp₀q₁_p₀q₀ := hcomp_aid_right p₀ hq₁_q₀
            have hp₂q₁_p₂q₀ := hcomp_aid_right p₂ hq₁_q₀
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hp₀q₁_p₀q₀ hp₀q₀_p₂q₁) hp₂q₁_p₂q₀
          )
          (fun q₀ q₁ q₂ _ _ hp₀q₀_p₂q₁ hp₀q₁_p₂q₂ => by
            have hp₂_p₀ := Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hp₀_p₁ hp₁_p₂)
            have hp₂q₂_p₀q₁ := hcomp_aid_left q₁ hp₂_p₀
            exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hp₀q₀_p₂q₁ hp₂q₂_p₀q₁) hp₀q₁_p₂q₂
          )
        hq
    )
  hp
lemma reparam (p : Dipath x y) (f : D(I, I)) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
  p.Dihomotopic (p.reparam f hf₀ hf₁) := by

  set p' := p.reparam f hf₀ hf₁
  set p₁ := ((refl x).trans p)
  set p₂ := (p'.trans (refl y))

  have h₁ : p₁.PreDihomotopic p := ⟨Dihomotopy.refl_trans p⟩
  have h₂ : p₁.PreDihomotopic p₂ := ⟨Dihomotopy.refl_trans_to_reparam_trans_refl p f hf₀ hf₁⟩
  have h₃ : p'.PreDihomotopic p₂ := ⟨Dihomotopy.trans_refl p'⟩

  have h₁ : p.Dihomotopic p₁ := Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h₁)
  have h₂ : p₁.Dihomotopic p₂ := Relation.EqvGen.rel _ _ h₂
  have h₃ : p₂.Dihomotopic p' := Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h₃)

  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h₁ h₂) h₃
protected def setoid (x y : X) : Setoid (Dipath x y) := ⟨Dihomotopic, equivalence⟩
protected def Quotient (x y : X) := Quotient (Dihomotopic.setoid x y)
attribute [local instance] Dihomotopic.setoid
instance : Inhabited (Dihomotopic.Quotient x x) :=
  ⟨Quotient.mk' <| Dipath.refl x⟩
def Quotient.comp (P₀ : Dipath.Dihomotopic.Quotient x y) (P₁ : Dipath.Dihomotopic.Quotient y z) :
  Dipath.Dihomotopic.Quotient x z :=
Quotient.map₂ Dipath.trans (fun (_ : Dipath x y) _ hp (_ : Dipath y z) _ hq => (hcomp hp hq)) P₀ P₁
def Quotient.mapFn (P₀ : Dipath.Dihomotopic.Quotient x y) (f : D(X, Y)) :
  Dipath.Dihomotopic.Quotient (f x) (f y) :=
Quotient.map (fun (q : Dipath x y) => q.map f) (fun _ _ h => Dipath.Dihomotopic.map h f) P₀
end Dihomotopic
end Dipath


