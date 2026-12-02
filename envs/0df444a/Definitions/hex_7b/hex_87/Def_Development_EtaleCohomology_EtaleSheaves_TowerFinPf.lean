-- Prove2me | Definitions.hex_7b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_TowerFinPf
-- name    : Development_EtaleCohomology_EtaleSheaves_TowerFinPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T15:55:04.57343+00:00
-- url     : https://prove2.me/theorems/7b87cd10-7a33-5529-908a-fa9e3faa2faa
-- title:
--   Tower Fin Pf
-- statement:
--   Definitions and structural lemmas for Tower Fin Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TowerFinPf.lean

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Category Pretriangulated GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
namespace LateralTheory.E.TowerFinPf
abbrev Q (R : Type) [CommRing R] := HomotopyCategory.quotient (Shv R) (ComplexShape.up ℤ)
section RelYLemmas
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)
end RelYLemmas
theorem inv_nat {C : Type*} [Category C] {X₁ X₂ Y₁ Y₂ : C} (g₁ : X₁ ⟶ Y₁) (g₂ : X₂ ⟶ Y₂) [IsIso g₁] [IsIso g₂]
    (t₂ : X₁ ⟶ X₂) (t₃ : Y₁ ⟶ Y₂) (h : g₁ ≫ t₃ = t₂ ≫ g₂) : t₃ ≫ inv g₂ = inv g₁ ≫ t₂ := by
  rw [IsIso.comp_inv_eq, assoc, IsIso.eq_inv_comp, h]
theorem aux {C : Type*} [Category C] {A₃ A₂ B₂ B₁ A₃' A₂' B₂' B₁' : C} (s₁ : A₃ ⟶ A₂) (d₁ : A₂ ⟶ B₂)
    (r₁ : B₂ ⟶ B₁) (t₁ : B₁ ⟶ B₁') (t₃ : A₃ ⟶ A₃') (s₂ : A₃' ⟶ A₂') (d₂ : A₂' ⟶ B₂') (r₂ : B₂' ⟶ B₁')
    (ta : A₂ ⟶ A₂') (tb : B₂ ⟶ B₂') (hs : t₃ ≫ s₂ = s₁ ≫ ta) (hc : ta ≫ d₂ = d₁ ≫ tb) (hr : tb ≫ r₂ = r₁ ≫ t₁) :
    (s₁ ≫ d₁ ≫ r₁) ≫ t₁ = t₃ ≫ s₂ ≫ d₂ ≫ r₂ := by
  rw [reassoc_of% hs, reassoc_of% hc, hr]; simp only [assoc]
theorem hom_nat {C : Type*} [Category C] [Preadditive C] {S₁ S₂ : ShortComplex (CochainComplex C ℤ)} (φ : S₁ ⟶ S₂)
    (σ₁ : ∀ n, (S₁.map (HomologicalComplex.eval C _ n)).Splitting)
    (σ₂ : ∀ n, (S₂.map (HomologicalComplex.eval C _ n)).Splitting)
    (hs : ∀ n, φ.τ₃.f n ≫ (σ₂ n).s = (σ₁ n).s ≫ φ.τ₂.f n)
    (hr : ∀ n, φ.τ₂.f n ≫ (σ₂ n).r = (σ₁ n).r ≫ φ.τ₁.f n) :
    CochainComplex.homOfDegreewiseSplit S₁ σ₁ ≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).map φ.τ₁ =
      φ.τ₃ ≫ CochainComplex.homOfDegreewiseSplit S₂ σ₂ := by
  ext n
  simp [CochainComplex.cocycleOfDegreewiseSplit, CochainComplex.shiftFunctor_map_f']
  exact aux _ _ _ _ _ _ _ _ _ _ (hs n) (φ.τ₂.comm n (n + 1)) (hr (n + 1))
section Step
variable {R : Type} [CommRing R]
def qK (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) :
    K ⟶ (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) a).obj (K.X a) :=
  HomologicalComplex.mkHomToSingle (𝟙 _) (fun j hj => (hK j (by simp at hj; omega)).eq_of_src _ _)
theorem qK_iso (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) : IsIso ((qK K a hK).f a) := by
  rw [qK, HomologicalComplex.mkHomToSingle_f]; infer_instance
theorem qK_zero (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) (m : ℤ) (hm : m ≠ a) : (qK K a hK).f m = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ hm).eq_of_tgt _ _
def lim (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) (m : ℤ) :=
  KernelFork.mapIsLimit _ (kernelIsKernel (qK K a hK)) (HomologicalComplex.eval (Shv R) (ComplexShape.up ℤ) m)
theorem ι_iso (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) (m : ℤ) (hm : m ≠ a) :
    IsIso ((kernel.ι (qK K a hK)).f m) :=
  isIso_limit_cone_parallelPair_of_eq (by exact qK_zero K a hK m hm) (lim K a hK m)
theorem ker_zero (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) :
    IsZero ((kernel (qK K a hK)).X a) := by
  have := qK_iso K a hK
  rw [IsZero.iff_id_eq_zero]
  refine Fork.IsLimit.hom_ext (lim K a hK a) ?_
  have h0 : (kernel.ι (qK K a hK)).f a = 0 := by
    rw [← cancel_mono ((qK K a hK).f a), ← HomologicalComplex.comp_f, kernel.condition]; simp
  change 𝟙 _ ≫ (kernel.ι (qK K a hK)).f a = 0 ≫ (kernel.ι (qK K a hK)).f a
  rw [h0, comp_zero, zero_comp]
theorem inv_nat' {C : Type*} [Category C] {X₁ X₂ Y₁ Y₂ : C} (g₁ : X₁ ⟶ Y₁) (g₂ : X₂ ⟶ Y₂) [IsIso g₁] [IsIso g₂]
    (t₂ : X₁ ⟶ X₂) (t₃ : Y₁ ⟶ Y₂) (h : g₁ ≫ t₃ = t₂ ≫ g₂) : t₃ ≫ inv g₂ = inv g₁ ≫ t₂ := inv_nat g₁ g₂ t₂ t₃ h
abbrev MainNotions (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) : ShortComplex (Cx R) :=
  ShortComplex.mk (kernel.ι (qK K a hK)) (qK K a hK) (kernel.condition _)
def spl (K : Cx R) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) (m : ℤ) :
    ((MainNotions K a hK).map (HomologicalComplex.eval (Shv R) (ComplexShape.up ℤ) m)).Splitting :=
  if h : m = a then
    ShortComplex.Splitting.ofIsZeroOfIsIso _ (by subst h; exact ker_zero K m hK) (by subst h; exact qK_iso K m hK)
  else ShortComplex.Splitting.ofIsIsoOfIsZero _ (ι_iso K a hK m h) (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (K.X a) m h)
variable {K L : Cx R} (f : K ⟶ L) (a : ℤ) (hK : ∀ i, i < a → IsZero (K.X i)) (hL : ∀ i, i < a → IsZero (L.X i))
abbrev pc : (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) a).obj (K.X a) ⟶
    (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) a).obj (L.X a) :=
  (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) a).map (f.f a)
theorem hqf : qK K a hK ≫ pc f a = f ≫ qK L a hL := by
  apply HomologicalComplex.to_single_hom_ext
  simp [qK, pc, HomologicalComplex.single_map_f_self]
def sf : kernel (qK K a hK) ⟶ kernel (qK L a hL) := kernel.map _ _ f (pc f a) (hqf f a hK hL)
theorem hι : sf f a hK hL ≫ kernel.ι (qK L a hL) = kernel.ι (qK K a hK) ≫ f := by
  simp [sf]
def phiS : MainNotions K a hK ⟶ MainNotions L a hL where
  τ₁ := sf f a hK hL
  τ₂ := f
  τ₃ := pc f a
  comm₁₂ := hι f a hK hL
  comm₂₃ := (hqf f a hK hL).symm
theorem hs (m : ℤ) : (phiS f a hK hL).τ₃.f m ≫ (spl L a hL m).s = (spl K a hK m).s ≫ (phiS f a hK hL).τ₂.f m := by
  unfold spl
  split_ifs with h
  · subst h
    exact @inv_nat' _ _ _ _ _ _ _ _ (qK_iso K m hK) (qK_iso L m hL) _ _ (HomologicalComplex.congr_hom (phiS f m hK hL).comm₂₃ m).symm
  · simp only [ShortComplex.Splitting.ofIsIsoOfIsZero]
    erw [comp_zero, zero_comp]
    rfl
theorem hr (m : ℤ) : (phiS f a hK hL).τ₂.f m ≫ (spl L a hL m).r = (spl K a hK m).r ≫ (phiS f a hK hL).τ₁.f m := by
  unfold spl
  split_ifs with h
  · simp only [ShortComplex.Splitting.ofIsZeroOfIsIso]
    erw [comp_zero, zero_comp]
    rfl
  · exact @inv_nat' _ _ _ _ _ _ _ _ (ι_iso K a hK m h) (ι_iso L a hL m h) _ _ (HomologicalComplex.congr_hom (phiS f a hK hL).comm₁₂ m).symm
def triMap : CochainComplex.triangleOfDegreewiseSplit (MainNotions K a hK) (spl K a hK) ⟶
    CochainComplex.triangleOfDegreewiseSplit (MainNotions L a hL) (spl L a hL) :=
  Triangle.homMk _ _ (sf f a hK hL) f (pc f a) (hι f a hK hL).symm (hqf f a hK hL)
    (hom_nat (phiS f a hK hL) _ _ (hs f a hK hL) (hr f a hK hL))
end Step
section Main
variable (R : Type) [CommRing R] (F : Shv R) (n : ℤ)
end Main
end LateralTheory.E.TowerFinPf


