-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_indep_zero_field
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T07:26:11.570051+00:00
-- url     : https://prove2.me/submissions/9627abc3-db58-44fb-909e-45d2a7a1b1d2

import Mathlib
import Theorems.hex_08.hex_88.Thm_WeilConjectures_Etale_exists_finset_closedPoints_cover
import Theorems.hex_ab.hex_04.Thm_WeilConjectures_Etale_exists_openPoint_isIso_of_smoothOfRelativeDimension_zero
import Theorems.hex_a2.hex_f1.Thm_WeilConjectures_Etale_higher_openCounit_jointly_epi
import Theorems.hex_19.hex_ee.Thm_WeilConjectures_Etale_relativeChartAt_restrict_of_le

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_indep_zero_field`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Globalization of the independence of the chart trace in dimension zero over a field -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0)
    (hloc : ∀ {W : Scheme.{0}} [TopologicalSpace.NoetherianSpace W]
      (uW vW : W ⟶ Spec (.of (MvPolynomial (Fin 0) K)))
      [Flat uW] [LocallyOfFinitePresentation uW] [LocallyQuasiFinite uW]
      [Flat vW] [LocallyOfFinitePresentation vW] [LocallyQuasiFinite vW]
      {fW : W ⟶ Spec (.of K)} [IsIso fW]
      (huW : uW ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = fW) (hvW : vW ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = fW)
      (aW : Model uW) [IsFinite aW.p] (haW : LocallyProjective K aW.p)
      (avW : Model vW) [IsFinite avW.p] (havW : LocallyProjective K avW.p)
      (D D' : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))) (hD : LocallyProjective K D.p) (hD' : LocallyProjective K D'.p)
      (cW : Model fW) (hcW : LocallyProjective K cW.p),
      relativeChartAt ℓ hℓ K 0 uW aW haW D hD huW cW hcW = relativeChartAt ℓ hℓ K 0 vW avW havW D' hD' hvW cW hcW)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (MvPolynomial (Fin 0) K)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {f : X ⟶ Spec (.of K)} [SmoothOfRelativeDimension 0 f]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = f) (hv : v ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = f)
    (au : Model u) [IsFinite au.p] (hau : LocallyProjective K au.p)
    (av : Model v) [IsFinite av.p] (hav : LocallyProjective K av.p)
    (C C' : Model (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))))) (hC : LocallyProjective K C.p) (hC' : LocallyProjective K C'.p)
    (c : Model f) (hc : LocallyProjective K c.p) :
    relativeChartAt ℓ hℓ K 0 u au hau C hC hu c hc = relativeChartAt ℓ hℓ K 0 v av hav C' hC' hv c hc := by
  classical
  have : Smooth f := SmoothOfRelativeDimension.smooth (n := 0) (f := f)
  have hLFT : LocallyOfFiniteType f := inferInstance
  have hdf (s : Spec (.of K)) : topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ (0 : ℕ) :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le f 0 s
  have key : ∀ x : X, IsClosed ({x} : Set X) → ∃ (W : Scheme.{0}) (ιW : W ⟶ X) (_ : IsOpenImmersion ιW),
      x ∈ Set.range ιW ∧ ∀ ν : ℕ,
        (RfShriek.higher c.j c.p (2 * 0)).map ((openCounitLevels ℓ ιW).app ν) ≫
            (relativeChartAt ℓ hℓ K 0 u au hau C hC hu c hc).app ν =
          (RfShriek.higher c.j c.p (2 * 0)).map ((openCounitLevels ℓ ιW).app ν) ≫
            (relativeChartAt ℓ hℓ K 0 v av hav C' hC' hv c hc).app ν := by
    intro x _
    obtain ⟨W, ιW, hιW, hxW, hiso⟩ := exists_openPoint_isIso_of_smoothOfRelativeDimension_zero f x
    refine ⟨W, ιW, hιW, hxW, fun ν => ?_⟩
    haveI : TopologicalSpace.NoetherianSpace W := ιW.isOpenEmbedding.isInducing.noetherianSpace
    obtain ⟨cW, hcW⟩ : ∃ cW : Model (ιW ≫ f),
        cW = ({ P := c.P, j := ιW ≫ c.j, p := c.p, fac := by rw [Category.assoc, c.fac] } : Model _) := ⟨_, rfl⟩
    have hcW' : LocallyProjective K cW.p := by subst hcW; exact hc
    obtain ⟨e, he⟩ := relativeChartAt_restrict_of_le ℓ hℓ K 0 ιW c hc hdf rfl ν cW hcW hcW'
    have hufW : (ιW ≫ u) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = ιW ≫ f := by rw [Category.assoc, hu]
    have hvfW : (ιW ≫ v) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 0) K))) = ιW ≫ f := by rw [Category.assoc, hv]
    obtain ⟨aW, haW⟩ : ∃ aW : Model (ιW ≫ u),
        aW = ({ P := au.P, j := ιW ≫ au.j, p := au.p, fac := by rw [Category.assoc, au.fac] } : Model _) := ⟨_, rfl⟩
    obtain ⟨avW, havW⟩ : ∃ avW : Model (ιW ≫ v),
        avW = ({ P := av.P, j := ιW ≫ av.j, p := av.p, fac := by rw [Category.assoc, av.fac] } : Model _) := ⟨_, rfl⟩
    have iaW : IsFinite aW.p := by subst haW; exact inferInstanceAs (IsFinite au.p)
    have iavW : IsFinite avW.p := by subst havW; exact inferInstanceAs (IsFinite av.p)
    have haW' : LocallyProjective K aW.p := by subst haW; exact hau
    have havW' : LocallyProjective K avW.p := by subst havW; exact hav
    have h1 := he u hu au hau C hC (ιW ≫ u) rfl hufW aW haW haW'
    have h2 := he v hv av hav C' hC' (ιW ≫ v) rfl hvfW avW havW havW'
    have h3 := hloc (ιW ≫ u) (ιW ≫ v) hufW hvfW aW haW' avW havW' C C' hC hC' cW hcW'

    refine (cancel_epi e.hom).1 (h1.trans (Eq.trans ?_ h2.symm))
    refine NatTrans.congr_app ?_ ν
    exact h3
  choose W ιW hιW hxW hW using key
  let O : X → Set X := fun x => if hx : IsClosed ({x} : Set X) then Set.range (ιW x hx) else ∅
  have hO : ∀ x, IsClosed ({x} : Set X) → IsOpen (O x) ∧ x ∈ O x := by
    intro x hx
    have := hιW x hx
    simp only [O, dif_pos hx]
    exact ⟨(ιW x hx).isOpenEmbedding.isOpen_range, hxW x hx⟩
  obtain ⟨s, hsC, hscov⟩ := exists_finset_closedPoints_cover f O hO
  let pt : Fin s.card → X := fun i => (s.equivFin.symm i : X)
  have hpt : ∀ i, IsClosed ({pt i} : Set X) := fun i => hsC _ (s.equivFin.symm i).2
  have : ∀ i, IsOpenImmersion (ιW (pt i) (hpt i)) := fun i => hιW _ _
  have hcov : ∀ y : X, ∃ i, y ∈ Set.range (ιW (pt i) (hpt i)) := by
    intro y
    obtain ⟨x, hxs, hy⟩ := hscov y
    refine ⟨s.equivFin ⟨x, hxs⟩, ?_⟩
    have hpx : pt (s.equivFin ⟨x, hxs⟩) = x := by simp [pt]
    have hy' : y ∈ O x := hy
    simp only [O, dif_pos (hsC x hxs)] at hy'
    have hr : ∀ (x' : X) (hx' : IsClosed ({x'} : Set X)), x' = x →
        Set.range (ιW x' hx') = Set.range (ιW x (hsC x hxs)) := by
      rintro x' hx' rfl; rfl
    rw [hr _ _ hpx]
    exact hy'
  have hd : ∀ s : Spec (.of K), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (0 : ℕ) := by
    intro s
    rw [c.fac]
    exact hdf s
  have hℓS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)) := isUnit_natCast (𝟙 (Spec (.of K))) ℓ hℓ
  refine NatTrans.ext (funext fun ν => ?_)
  exact higher_openCounit_jointly_epi ℓ (fun i => W (pt i) (hpt i)) (fun i => ιW (pt i) (hpt i)) hcov c.j c.p K hc
    0 hd hℓS ν _ _ (fun i => hW (pt i) (hpt i) ν)

end WeilConjectures.Etale
end

end
