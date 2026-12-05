-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSuccOneNbhd.exists_eq_zero_of_stalks
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:36.755152+00:00
-- url     : https://prove2.me/submissions/f44ac138-0273-4e63-8b9d-61f810c12815

import Mathlib
import Theorems.hex_da.hex_34.Thm_WeilConjectures_Etale_isConstructibleTorsion_image
import Theorems.hex_f6.hex_b5.Thm_WeilConjectures_CurveTrace_constructible_stalk_finite
import Theorems.hex_83.hex_b9.Thm_WeilConjectures_TraceFormula_Additivity_isZero_of_geomPt_fibers
import Theorems.hex_9a.hex_2c.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_isConstructible_support
import Theorems.hex_0b.hex_ed.Thm_WeilConjectures_PoincareDuality_FundSuccOneNbhd_sf_map_eq_zero_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSuccOneNbhd.exists_eq_zero_of_stalks`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale TopologicalSpace

namespace WeilConjectures.PoincareDuality.FundSuccOneNbhd

section Top

variable {X : Type*} [TopologicalSpace X]

theorem isClopen_constructibleTopology [CompactSpace X] [QuasiSeparatedSpace X] {s : Set X}
    (hs : IsConstructible s) :
    IsClosed[constructibleTopology X] s ∧ IsOpen[constructibleTopology X] s := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU hUc =>
    have hc : IsCompact U := hUc.isCompact
    refine ⟨?_, hc.isOpen_constructibleTopology_of_isOpen hU⟩
    refine (@isOpen_compl_iff X U (constructibleTopology X)).mp ?_
    exact IsCompact.isOpen_constructibleTopology_of_isClosed (by simpa using hc) hU.isClosed_compl
  | union s _ t _ hs ht =>
    exact ⟨@IsClosed.union X _ _ (constructibleTopology X) hs.1 ht.1,
      @IsOpen.union X _ _ (constructibleTopology X) hs.2 ht.2⟩
  | compl s _ hs =>
    exact ⟨(@isOpen_compl_iff X sᶜ (constructibleTopology X)).mp (by rw [compl_compl]; exact hs.2),
      (@isOpen_compl_iff X s (constructibleTopology X)).mpr hs.1⟩

theorem exists_eq_empty_of_directed [CompactSpace X] [QuasiSober X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] {ι : Type*} [Nonempty ι] (Z : ι → Set X)
    (hZ : ∀ i, IsConstructible (Z i)) (hdir : ∀ i j, ∃ k, Z k ⊆ Z i ∧ Z k ⊆ Z j)
    (hint : ∀ x, ∃ i, x ∉ Z i) : ∃ i, Z i = ∅ := by
  let T : ι → Set (WithConstructibleTopology X) := fun i ↦ WithTopology.ofTopology ⁻¹' Z i
  have hT : ∀ i, IsClosed (T i) := fun i ↦
    WithConstructibleTopology.isClosed_iff.mpr (isClopen_constructibleTopology (hZ i)).1
  obtain ⟨i, hi⟩ := (isCompact_univ (X := WithConstructibleTopology X)).elim_directed_family_closed
    T hT (by
      ext y
      simp only [Set.univ_inter, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨i, hi⟩ := hint y.ofTopology
      exact ⟨i, hi⟩)
    (fun i j ↦ by
      obtain ⟨k, hki, hkj⟩ := hdir i j
      exact ⟨k, fun y hy ↦ hki hy, fun y hy ↦ hkj hy⟩)
  refine ⟨i, Set.eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  have : WithTopology.toTopology (constructibleTopology X) x ∈ Set.univ ∩ T i := ⟨trivial, hx⟩
  rw [hi] at this
  exact this

end Top

theorem exists_subset_of_finite {A ι : Type*} [Finite A] [Nonempty ι] (R : ι → Set A)
    (hdir : ∀ i j, ∃ k, R k ⊆ R i ∧ R k ⊆ R j) (P : Set A) (h : ∀ x, (∀ i, x ∈ R i) → x ∈ P) :
    ∃ k, R k ⊆ P := by
  classical
  have : Fintype A := Fintype.ofFinite A
  suffices H : ∀ s : Finset A, ∃ k, ∀ x ∈ s, x ∈ R k → x ∈ P by
    obtain ⟨k, hk⟩ := H Finset.univ
    exact ⟨k, fun x hx ↦ hk x (Finset.mem_univ x) hx⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, by simp⟩
  | insert a s _ ih =>
    obtain ⟨k₀, hk₀⟩ := ih
    by_cases ha : ∀ i, a ∈ R i
    · refine ⟨k₀, fun x hx hxR ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h x ha
      · exact hk₀ x hx hxR
    · push Not at ha
      obtain ⟨i, hi⟩ := ha
      obtain ⟨k, hki, hkk₀⟩ := hdir i k₀
      refine ⟨k, fun x hx hxR ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact absurd (hki hxR) hi
      · exact hk₀ x hx (hkk₀ hxR)

variable {S : Scheme.{0}}

theorem quasiSeparatedSpace_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [NoetherianSpace X] : QuasiSeparatedSpace X :=
  ⟨fun _ _ _ _ _ _ ↦ NoetherianSpace.isCompact _⟩

theorem range_sf_map_subset {T : Scheme.{0}} (Φ : (smallEtaleSiteTopology T).Point.{0})
    {N N' M : SmallEtaleAbelianSheaf T} (u : N ⟶ M) (u' : N' ⟶ M) (v : N' ⟶ N) (h : v ≫ u = u') :
    Set.range ((sf Φ).map u').hom ⊆ Set.range ((sf Φ).map u).hom := by
  rintro _ ⟨y, rfl⟩
  exact ⟨(sf Φ).map v y, by rw [← h, Functor.map_comp]; rfl⟩

/-- Vanishing of maps from a constructible sheaf through stalks -/
theorem _root_.solution [NoetherianSpace S] {ι : Type*} [Nonempty ι]
    {M : SmallEtaleAbelianSheaf S} (hM : IsConstructibleTorsion M)
    (N : ι → SmallEtaleAbelianSheaf S) (hN : ∀ i, IsConstructibleTorsion (N i))
    (u : ∀ i, N i ⟶ M)
    (hdir : ∀ i j, ∃ k, (∃ v : N k ⟶ N i, v ≫ u i = u k) ∧ ∃ w : N k ⟶ N j, w ≫ u j = u k)
    (hst : ∀ (t : S) (x : (sf (Scheme.pointSmallEtale (geomPt S t))).obj M),
      (∀ i, x ∈ Set.range ((sf (Scheme.pointSmallEtale (geomPt S t))).map (u i)).hom) → x = 0) :
    ∃ i, u i = 0 := by
  haveI := quasiSeparatedSpace_of_noetherianSpace S

  have hpt : ∀ t : S, ∃ i, (sf (Scheme.pointSmallEtale (geomPt S t))).map (u i) = 0 := by
    intro t
    have := CurveTrace.constructible_stalk_finite M hM (geomPt S t)
    obtain ⟨k, hk⟩ := exists_subset_of_finite
      (fun i ↦ Set.range ((sf (Scheme.pointSmallEtale (geomPt S t))).map (u i)).hom)
      (fun i j ↦ by
        obtain ⟨k, ⟨v, hv⟩, ⟨w, hw⟩⟩ := hdir i j
        exact ⟨k, range_sf_map_subset _ _ _ v hv, range_sf_map_subset _ _ _ w hw⟩)
      {0} (hst t)
    refine ⟨k, ?_⟩
    ext y
    exact hk ⟨y, rfl⟩

  let Z : ι → Set S := fun i ↦ support (Limits.image (u i))
  have hZsub : ∀ i k (v : N k ⟶ N i), v ≫ u i = u k → Z k ⊆ Z i := by
    intro i k v hv t ht hti
    apply ht
    rw [← sf_map_eq_zero_iff] at hti ⊢
    rw [← hv, Functor.map_comp, hti, comp_zero]
  obtain ⟨i, hi⟩ := exists_eq_empty_of_directed Z
    (fun i ↦ isConstructible_support (isConstructibleTorsion_image (u i) (hN i) hM))
    (fun i j ↦ by
      obtain ⟨k, ⟨v, hv⟩, ⟨w, hw⟩⟩ := hdir i j
      exact ⟨k, hZsub i k v hv, hZsub j k w hw⟩)
    (fun t ↦ by
      obtain ⟨i, hi⟩ := hpt t
      exact ⟨i, fun h ↦ h ((sf_map_eq_zero_iff _ _).1 hi)⟩)

  have hI : IsZero (Limits.image (u i)) := by
    refine TraceFormula.Additivity.isZero_of_geomPt_fibers _ fun t ↦ ?_
    by_contra h
    have : t ∈ Z i := h
    rw [hi] at this
    exact this
  refine ⟨i, ?_⟩
  rw [← image.fac (u i), hI.eq_of_tgt (factorThruImage (u i)) 0, zero_comp]

end WeilConjectures.PoincareDuality.FundSuccOneNbhd
end

end
