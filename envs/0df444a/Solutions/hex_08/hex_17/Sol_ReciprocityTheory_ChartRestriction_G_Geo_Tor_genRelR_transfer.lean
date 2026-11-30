-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.genRelR_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:36:37.055183+00:00
-- url     : https://prove2.me/submissions/3a2a9351-7aa3-494e-9d74-0f67fda32dbb

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Theorems.hex_3c.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRelR_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
variable {A : Type} [CommRing A] [IsLocalRing A]
variable {B B' B₀ : Scheme.{0}} {M : LB B} {M' : LB B'} {M₀ : LB B₀} {K : Type} [Fintype K] {ε : K → ℤ}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {φ : B ⟶ B₀} {Φ : B' ⟶ B} {w : LB.Iso M (M₀.pull φ)} {wD : LB.Iso M' (M.pull Φ)}
    {w' : LB.Iso M' (M₀.pull (Φ ≫ φ))} (T : Tri w wD w') (hM : M.IsLB) (hM' : M'.IsLB) {pt : K → (Sp A ⟶ B)}
    {pt' : K → (Sp A ⟶ B')} {pt₀ : K → (Sp A ⟶ B₀)} (hc : ∀ k, pt' k ≫ Φ = 𝟙 _ ≫ pt k)
    {t : LB.Gen (LB.LinComb M pt ε)} {t' : LB.Gen (LB.LinComb M' pt' ε)} (H : PMaps wD pt' pt ε t' t (𝟙 _))
    (t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)) : GenRelR w t t₀ ↔ GenRelR w' t' t₀ := by
  have hc' : ∀ k, pt' k ≫ Φ = pt k := fun k => (hc k).trans (Category.id_comp _)
  have hcp : ∀ k, Φ (pt' k (cpt A)) = pt k (cpt A) := fun k => by rw [← hc' k]; rfl
  have A' : ∀ (j : K → M.ι) (i : K → M'.ι) (j₀ : K → M₀.ι), (∀ k, φ (pt k (cpt A)) ∈ M₀.U (j₀ k)) →
      (∀ k, pt k (cpt A) ∈ M.U (j k)) → (∀ k, pt' k (cpt A) ∈ M'.U (i k)) →
      (∏ k, gw w' (pt' k) (cpt A) (j₀ k) (i k) ^ ε k) * gm (𝟙 _) (cpt A) (LB.wchart M' pt' i) (t'.s i) =
        (∏ k, gw w (pt k) (cpt A) (j₀ k) (j k) ^ ε k) * gm (𝟙 _) (cpt A) (LB.wchart M pt j) (t.s j) := by
    intro j i j₀ h1 h2 h3
    have eT : ∀ k, gw w' (pt' k) (cpt A) (j₀ k) (i k) =
        gw w (pt k) (cpt A) (j₀ k) (j k) * gw wD (pt' k) (cpt A) (j k) (i k) := by
      intro k
      have e := T (Sp A) (pt' k) (cpt A) (j₀ k) (j k) (i k) (by rw [hcp k]; exact h1 k)
        (by rw [hcp k]; exact h2 k) (h3 k)
      rw [e, hc' k]
    have eH := H (Sp A) (𝟙 _) (cpt A) j i
      (fun k => by show Φ (pt' k (cpt A)) ∈ M.U (j k); rw [hcp k]; exact h2 k) (fun k => h3 k)
    simp only [Category.id_comp] at eH
    simp only [eT, mul_zpow, Finset.prod_mul_distrib]
    rw [eH, _root_.mul_assoc]
  rw [genRelR_iff, genRelR_iff]
  refine and_congr (by simp only [← Category.assoc, hc']) ⟨fun hyp i j₀ h1' h2' => ?_, fun hyp j j₀ h1 h2 => ?_⟩
  · have hj : ∀ k, ∃ a, pt k (cpt A) ∈ M.U a := fun k => by
      have hx : pt k (cpt A) ∈ ⨆ a, M.U a := by rw [hM.cover]; trivial
      exact TopologicalSpace.Opens.mem_iSup.1 hx
    choose j hj using hj
    have h1 : ∀ k, φ (pt k (cpt A)) ∈ M₀.U (j₀ k) := fun k => by rw [← hcp k]; exact h1' k
    rw [A' j i j₀ h1 hj h2']
    exact hyp j j₀ h1 hj
  · have hi : ∀ k, ∃ a, pt' k (cpt A) ∈ M'.U a := fun k => by
      have hx : pt' k (cpt A) ∈ ⨆ a, M'.U a := by rw [hM'.cover]; trivial
      exact TopologicalSpace.Opens.mem_iSup.1 hx
    choose i hi using hi
    have h1' : ∀ k, (Φ ≫ φ) (pt' k (cpt A)) ∈ M₀.U (j₀ k) := fun k => by
      show φ (Φ (pt' k (cpt A))) ∈ M₀.U (j₀ k)
      rw [hcp k]
      exact h1 k
    rw [← A' j i j₀ h1 h2 hi]
    exact hyp i j₀ h1' hi
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
