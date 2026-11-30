-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:32:48.262388+00:00
-- url     : https://prove2.me/submissions/28b0d2c8-e612-4c76-b8ea-35e0b5f80a5c

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_60.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigProjMemOfFree
import Definitions.hex_5c.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeEigenDecompositionLocal
import Theorems.hex_52.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_Frames_free_of_isCompl
import Theorems.hex_05.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_unitAt_prod
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A : Subring K) [IsLocalRing A]
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
theorem _root_.solution {g p : ℕ} (ℓ : Fin g → V) (hℓ : LinearIndependent K ℓ)
    (hsp : Submodule.span K (Set.range ℓ) = ⊤) (e : Module.End K V) (W : Submodule K V) (he : ∀ x, e x ∈ W)
    (heW : ∀ x ∈ W, e x = x) (hL : ∀ x ∈ Submodule.span A (Set.range ℓ), e x ∈ Submodule.span A (Set.range ℓ))
    (hp : Module.finrank K W = p) :
    ∃ b : Fin p → V, LinearIndependent K b ∧
      Submodule.span A (Set.range b) = Submodule.span A (Set.range ℓ) ⊓ W.restrictScalars A := by
  classical
  set L := Submodule.span A (Set.range ℓ) with hLdef
  let f : L →ₗ[A] L := (e.restrictScalars A).restrict hL
  have hfv : ∀ x : L, ((f x : L) : V) = e x := fun x => rfl
  have hf : IsIdempotentElem f := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change e (e x) = e x
    exact heW _ (he _)
  have hc := LinearMap.IsIdempotentElem.isCompl hf
  have hli : LinearIndependent A ℓ := hℓ.restrict_scalars fun a b h =>
    Subtype.ext (by simpa [Subring.smul_def] using h)
  let bL : Module.Basis (Fin g) A L := Module.Basis.span hli
  have : Module.Free A L := Module.Free.of_basis bL
  have : Module.Finite A L := Module.Finite.of_basis bL
  obtain ⟨h1, h2⟩ := free_of_isCompl hc
  obtain ⟨h3, h4⟩ := free_of_isCompl hc.symm
  let c₁ := Module.Free.chooseBasis A (LinearMap.range f)
  let c₂ := Module.Free.chooseBasis A (LinearMap.ker f)
  let c : Module.Basis _ A L := (c₁.prod c₂).map (Submodule.prodEquivOfIsCompl _ _ hc)
  let v := fun x => ((c x : L) : V)
  have hmem : ∀ x : L, (x : V) ∈ Submodule.span K (Set.range v) := fun x => by
    rw [← c.sum_repr x, AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Submodule.coe_smul_of_tower]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem ⟨ℓ i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex A (LinearMap.range f) ⊕
      Module.Free.ChooseBasisIndex A (LinearMap.ker f)) = Module.finrank K V := by
    rw [← Module.finrank_eq_card_basis c, Module.finrank_eq_card_basis bL, ← finrank_top K V, ← hsp,
      finrank_span_eq_card hℓ]
  have hv : LinearIndependent K v := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
  let v₁ := fun i => (((c₁ i : LinearMap.range f) : L) : V)
  have hvv : ∀ i, v₁ i = v (Sum.inl i) := fun i => by simp [v, v₁, c]
  have hv₁ : LinearIndependent K v₁ := by
    have := hv.comp Sum.inl Sum.inl_injective
    convert this using 1
    exact funext hvv
  have hle : ∀ i, v₁ i ∈ L ⊓ W.restrictScalars A := fun i => by
    obtain ⟨y, hy⟩ := (c₁ i).2
    refine ⟨((c₁ i : LinearMap.range f) : L).2, ?_⟩
    change v₁ i ∈ W
    change (((c₁ i : LinearMap.range f) : L) : V) ∈ W
    rw [← hy]
    exact he _
  have hge : L ⊓ W.restrictScalars A ≤ Submodule.span A (Set.range v₁) := by
    rintro x ⟨hxL, hxW⟩
    have hx : (⟨x, hxL⟩ : L) ∈ LinearMap.range f := ⟨⟨x, hxL⟩, Subtype.ext (heW x hxW)⟩
    have e1 : x = (((⟨⟨x, hxL⟩, hx⟩ : LinearMap.range f) : L) : V) := rfl
    rw [e1, ← c₁.sum_repr ⟨⟨x, hxL⟩, hx⟩, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hA : Submodule.span A (Set.range v₁) = L ⊓ W.restrictScalars A :=
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hle i)) hge
  have hK : Submodule.span K (Set.range v₁) = W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hle i).2
    · intro x hx
      have h5 : ∀ y, e y ∈ Submodule.span K (Set.range v₁) := fun y => by
        have hy : y ∈ Submodule.span K (Set.range ℓ) := hsp ▸ Submodule.mem_top
        induction hy using Submodule.span_induction with
        | mem y h =>
          obtain ⟨i, rfl⟩ := h
          have h6 : e (ℓ i) ∈ L ⊓ W.restrictScalars A := ⟨hL _ (Submodule.subset_span ⟨i, rfl⟩), he _⟩
          have h7 := hge h6
          exact Submodule.span_subset_span A K _ h7
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
      rw [← heW x hx]
      exact h5 x
  have hcard₁ : Fintype.card (Module.Free.ChooseBasisIndex A (LinearMap.range f)) = p := by
    rw [← finrank_span_eq_card hv₁, hK, hp]
  let eq := Fintype.equivFinOfCardEq hcard₁
  refine ⟨v₁ ∘ eq.symm, hv₁.comp _ eq.symm.injective, ?_⟩
  rw [eq.symm.surjective.range_comp, hA]
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.Frames
