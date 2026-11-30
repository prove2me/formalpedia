-- Prove2me | Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:51:14.700566+00:00
-- url     : https://prove2.me/theorems/d861617f-4c78-50b7-8984-5c685249d399
-- title:
--   Main Coind
-- statement:
--   Definitions and structural lemmas for Main Coind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
section Iso
variable [TopologicalSpace G] [IsTopologicalGroup G]
end Iso
section Coind
variable [TopologicalSpace G] (H : OpenSubgroup G) (M : Rep.{u} k G)
noncomputable def coindRes : Rep.{u} k G :=
  Rep.coind (H : Subgroup G).subtype (Rep.res (H : Subgroup G).subtype M)
variable {H M}
theorem coindRes_apply_mul (f : coindRes H M) {h : G} (hh : h ∈ (H : Subgroup G)) (x : G) :
    f.1 (h * x) = M.ρ h (f.1 x) :=
  f.2 ⟨h, hh⟩ x
noncomputable def coindShift (s : G) : coindRes H M →ₗ[k] coindRes H M where
  toFun f := ⟨fun x => M.ρ (x * s⁻¹ * x⁻¹) (f.1 (x * s)), by
    intro h x
    change M.ρ (h * x * s⁻¹ * (h * x)⁻¹) (f.1 (h * x * s)) =
      M.ρ (h : G) (M.ρ (x * s⁻¹ * x⁻¹) (f.1 (x * s)))
    rw [mul_assoc (h : G) x s, coindRes_apply_mul f h.2, ← Module.End.mul_apply, ← map_mul,
      ← Module.End.mul_apply, ← map_mul]
    congr 2
    group⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change M.ρ (x * s⁻¹ * x⁻¹) (f.1 (x * s) + g.1 (x * s)) =
      M.ρ (x * s⁻¹ * x⁻¹) (f.1 (x * s)) + M.ρ (x * s⁻¹ * x⁻¹) (g.1 (x * s))
    exact map_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change M.ρ (x * s⁻¹ * x⁻¹) (c • f.1 (x * s)) = c • M.ρ (x * s⁻¹ * x⁻¹) (f.1 (x * s))
    exact map_smul _ _ _
end Coind
section Step
variable {A : Rep.{u} k G} (T : Module.End k A) (hT : ∀ g : G, Commute T (A.ρ g))
  (D : Submodule k A) (hD : ∀ g : G, D ≤ D.comap (A.ρ g))
include hT hD in
theorem inf_ker_le_comap (g : G) :
    D ⊓ LinearMap.ker T ≤ (D ⊓ LinearMap.ker T).comap (A.ρ g) := by
  rintro x ⟨hx1, hx2⟩
  refine ⟨hD g hx1, ?_⟩
  change T (A.ρ g x) = 0
  rw [← Module.End.mul_apply, (hT g).eq, Module.End.mul_apply, LinearMap.mem_ker.1 hx2, map_zero]
include hT hD in
theorem map_le_comap (g : G) : D.map T ≤ (D.map T).comap (A.ρ g) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨A.ρ g x, hD g hx, ?_⟩
  change T (A.ρ g x) = A.ρ g (T x)
  rw [← Module.End.mul_apply, (hT g).eq, Module.End.mul_apply]
noncomputable abbrev rangeStepComplex : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk
    (Rep.ofHom ⟨Submodule.inclusion inf_le_left, fun _ => rfl⟩ :
      Rep.subrepresentation A _ (inf_ker_le_comap T hT D hD) ⟶ Rep.subrepresentation A D hD)
    (Rep.ofHom ⟨T.restrict (p := D) (q := D.map T) (fun x hx => ⟨x, hx, rfl⟩), fun g => by
      ext x
      exact LinearMap.congr_fun (hT g).eq x.1⟩ :
      Rep.subrepresentation A D hD ⟶ Rep.subrepresentation A (D.map T) (map_le_comap T hT D hD))
    (by
      ext x
      exact LinearMap.mem_ker.1 x.2.2)
end Step
section StepExact
variable {A : Rep.{u} k G} (T : Module.End k A) (hT : ∀ g : G, Commute T (A.ρ g))
  (D : Submodule k A) (hD : ∀ g : G, D ≤ D.comap (A.ρ g))
variable [TopologicalSpace G] [IsTopologicalGroup G]
end StepExact
section Shift
variable [TopologicalSpace G] {H : OpenSubgroup G} {M : Rep.{u} k G} [hN : (H : Subgroup G).Normal]
  {s : G}
include hN in

theorem commute_coindShift (hs : ∀ g : G, s * g * s⁻¹ * g⁻¹ ∈ (H : Subgroup G)) (g : G) :
    Commute (coindShift (H := H) (M := M) s) ((coindRes H M).ρ g) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  change M.ρ (x * s⁻¹ * x⁻¹) (f.1 (x * s * g)) =
    M.ρ (x * g * s⁻¹ * (x * g)⁻¹) (f.1 (x * g * s))
  have hc : x * (s * g * s⁻¹ * g⁻¹) * x⁻¹ ∈ (H : Subgroup G) := hN.conj_mem _ (hs g) x
  have he : x * s * g = x * (s * g * s⁻¹ * g⁻¹) * x⁻¹ * (x * g * s) := by group
  rw [he, coindRes_apply_mul f hc, ← Module.End.mul_apply, ← map_mul]
  congr 2
  group
end Shift
section CharP
variable {A : Type*} [AddCommGroup A] [Module k A]
end CharP
section Kernel
variable [TopologicalSpace G] {H : OpenSubgroup G} {M : Rep.{u} k G}
noncomputable def coindResConst (m : M) : coindRes H M :=
  ⟨fun x => M.ρ x m, fun h x => by
    change M.ρ ((h : G) * x) m = M.ρ (h : G) (M.ρ x m)
    rw [map_mul, Module.End.mul_apply]⟩
theorem coindShift_coindResConst (s : G) (m : M) :
    coindShift s (coindResConst (H := H) m) = coindResConst m := by
  refine Subtype.ext (funext fun x => ?_)
  change M.ρ (x * s⁻¹ * x⁻¹) (M.ρ (x * s) m) = M.ρ x m
  rw [← Module.End.mul_apply, ← map_mul]
  congr 2
  group
theorem eq_coindResConst_of_coindShift_eq {s : G}
    (hgen : ∀ x : G, ∃ i : ℕ, x * (s ^ i)⁻¹ ∈ (H : Subgroup G)) {f : coindRes H M}
    (hf : coindShift s f = f) : f = coindResConst (H := H) (f.1 1) := by
  have hstep : ∀ y : G, f.1 (y * s) = M.ρ (y * s * y⁻¹) (f.1 y) := fun y => by
    have h := congrArg (fun f : coindRes H M => f.1 y) hf
    change M.ρ (y * s⁻¹ * y⁻¹) (f.1 (y * s)) = f.1 y at h
    rw [← h, ← Module.End.mul_apply, ← map_mul,
      show y * s * y⁻¹ * (y * s⁻¹ * y⁻¹) = 1 by group, map_one, Module.End.one_apply]
  have hpow : ∀ i : ℕ, f.1 (s ^ i) = M.ρ (s ^ i) (f.1 1) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, hstep, ih, ← Module.End.mul_apply, ← map_mul]
      congr 2
      group
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨i, hi⟩ := hgen x
  change f.1 x = M.ρ x (f.1 1)
  have h := coindRes_apply_mul f hi (s ^ i)
  rw [show x * (s ^ i)⁻¹ * s ^ i = x by group, hpow, ← Module.End.mul_apply, ← map_mul,
    show x * (s ^ i)⁻¹ * s ^ i = x by group] at h
  exact h
variable {A : Rep.{u} k G} in
omit [TopologicalSpace G] in

theorem ker_le_comap (T : Module.End k A) (hT : ∀ g : G, Commute T (A.ρ g)) (g : G) :
    LinearMap.ker T ≤ (LinearMap.ker T).comap (A.ρ g) := by
  intro x hx
  change T (A.ρ g x) = 0
  rw [← Module.End.mul_apply, (hT g).eq, Module.End.mul_apply, LinearMap.mem_ker.1 hx, map_zero]
noncomputable abbrev coindT (s : G) : Module.End k (coindRes H M) :=
  coindShift s - 1
noncomputable def kerShiftEquiv {s : G} (hgen : ∀ x : G, ∃ i : ℕ, x * (s ^ i)⁻¹ ∈ (H : Subgroup G)) :
    M ≃ₗ[k] LinearMap.ker (coindT (H := H) (M := M) s) where
  toFun m := ⟨coindResConst m, by
    change coindShift s (coindResConst (H := H) m) - coindResConst m = 0
    rw [coindShift_coindResConst, sub_self]⟩
  invFun f := f.1.1 1
  left_inv m := by
    change M.ρ 1 m = m
    rw [map_one, Module.End.one_apply]
  right_inv f := by
    have hf : coindShift s f.1 = f.1 := by
      have h : coindShift s f.1 - f.1 = 0 := LinearMap.mem_ker.1 f.2
      rwa [sub_eq_zero] at h
    exact Subtype.ext (eq_coindResConst_of_coindShift_eq (H := H) hgen hf).symm
  map_add' m n := Subtype.ext (Subtype.ext (funext fun x => map_add (M.ρ x) m n))
  map_smul' c m := Subtype.ext (Subtype.ext (funext fun x => map_smul (M.ρ x) c m))
theorem commute_coindShift_sub_one [(H : Subgroup G).Normal] {s : G}
    (hs : ∀ g : G, s * g * s⁻¹ * g⁻¹ ∈ (H : Subgroup G)) (g : G) :
    Commute (coindT (H := H) (M := M) s) ((coindRes H M).ρ g) :=
  LinearMap.ext fun f => by
    have h : coindShift s ((coindRes H M).ρ g f) = (coindRes H M).ρ g (coindShift s f) :=
      LinearMap.congr_fun (commute_coindShift hs g).eq f
    change coindShift s ((coindRes H M).ρ g f) - (coindRes H M).ρ g f =
      (coindRes H M).ρ g (coindShift s f - f)
    rw [map_sub, h]
noncomputable def kerShiftIso [(H : Subgroup G).Normal] {s : G}
    (hs : ∀ g : G, s * g * s⁻¹ * g⁻¹ ∈ (H : Subgroup G))
    (hgen : ∀ x : G, ∃ i : ℕ, x * (s ^ i)⁻¹ ∈ (H : Subgroup G)) :
    M ≅ Rep.subrepresentation (coindRes H M) (LinearMap.ker (coindT (H := H) (M := M) s))
      (ker_le_comap _ (commute_coindShift_sub_one hs)) :=
  have hcomm : ∀ (g : G) (m : M), kerShiftEquiv hgen (M.ρ g m) =
      ((coindRes H M).ρ g).restrict
        (ker_le_comap _ (commute_coindShift_sub_one hs) g)
        (kerShiftEquiv hgen m) := fun g m =>
    Subtype.ext (Subtype.ext (funext fun x => by
      change M.ρ x (M.ρ g m) = M.ρ (x * g) m
      rw [map_mul, Module.End.mul_apply]))
  { hom := Rep.ofHom ⟨(kerShiftEquiv hgen).toLinearMap, fun g => LinearMap.ext fun m => hcomm g m⟩
    inv := Rep.ofHom ⟨(kerShiftEquiv hgen).symm.toLinearMap, fun g => LinearMap.ext fun f => by
      obtain ⟨m, rfl⟩ := (kerShiftEquiv hgen).surjective f
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      erw [← hcomm g m]
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]⟩
    hom_inv_id := by
      ext m
      exact (kerShiftEquiv hgen).symm_apply_apply m
    inv_hom_id := by
      ext f
      exact congrArg Subtype.val ((kerShiftEquiv hgen).apply_symm_apply f) }
variable [hN : (H : Subgroup G).Normal]
include hN in

noncomputable def coindOfFun (φ : G ⧸ (H : Subgroup G) → M) : coindRes H M :=
  ⟨fun x => M.ρ (x * (Quotient.out (QuotientGroup.mk x : G ⧸ (H : Subgroup G)))⁻¹)
    (φ (QuotientGroup.mk x)), fun h x => by
    have hq : (QuotientGroup.mk ((h : G) * x) : G ⧸ (H : Subgroup G)) = QuotientGroup.mk x := by
      rw [QuotientGroup.eq]
      have e : ((h : G) * x)⁻¹ * x = x⁻¹ * (h : G)⁻¹ * x⁻¹⁻¹ := by group
      rw [e]
      exact hN.conj_mem _ (inv_mem h.2) x⁻¹
    change M.ρ ((h : G) * x * (Quotient.out (QuotientGroup.mk ((h : G) * x) :
        G ⧸ (H : Subgroup G)))⁻¹) (φ (QuotientGroup.mk ((h : G) * x))) =
      M.ρ (h : G) (M.ρ (x * (Quotient.out (QuotientGroup.mk x : G ⧸ (H : Subgroup G)))⁻¹)
        (φ (QuotientGroup.mk x)))
    rw [hq, ← Module.End.mul_apply, ← map_mul, mul_assoc]⟩
end Kernel
section Main
variable [TopologicalSpace G] [IsTopologicalGroup G]
omit [TopologicalSpace G] [IsTopologicalGroup G] in

def subrepresentationTopIso (A : Rep.{u} k G)
    (h : ∀ g, (⊤ : Submodule k A) ≤ (⊤ : Submodule k A).comap (A.ρ g)) :
    Rep.subrepresentation A ⊤ h ≅ A where
  hom := Rep.subtype A ⊤ h
  inv := Rep.ofHom ⟨(Submodule.topEquiv : (⊤ : Submodule k A) ≃ₗ[k] A).symm.toLinearMap,
    fun _ => rfl⟩
  hom_inv_id := by
    ext x
    rfl
  inv_hom_id := by
    ext x
    rfl
variable [CompactSpace G]
end Main
end GroundTheory.ProfCoh


