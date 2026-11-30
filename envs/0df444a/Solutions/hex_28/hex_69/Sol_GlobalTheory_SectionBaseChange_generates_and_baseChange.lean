-- Prove2me | solution 1 for GlobalTheory.SectionBaseChange.generates_and_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:55:09.056087+00:00
-- url     : https://prove2.me/submissions/3daab879-1098-4724-86cc-4a10488824d6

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
import Theorems.hex_11.hex_35.Thm_GlobalTheory_SectionBaseChange_fibre_nonzero_of_pull
import Theorems.hex_35.hex_33.Thm_GlobalTheory_SectionBaseChange_generates
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_8a.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_iso_linComb
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down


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
theorem _root_.solution : Out.SecBaseChangeSt → ∀ (R R' : Type) [CommRing R] [IsNoetherianRing R] [CommRing R'] (f : R →+* R') (P : Out.PolAV (Sp R)) (A' : Over (Sp R')) (φ : A'.left ⟶ P.A.left) (L' : LB A'.left) (w : LB.Iso L' (P.L.pull φ)) (th : P.L.Sec), IsPullback φ A'.hom P.A.hom (spMap f) → L'.IsLB → w.IsGen → (∀ y : Sp R, ∃ x : P.A.left, P.A.hom x = y ∧ x ∈ Out.nonzeroLocus th) → (∀ s : P.L.Sec, ∃! a : R, ∀ i, s.f i = constFn P.A.hom _ a * th.f i) ∧ ∃ th' : L'.Sec, (∀ (j : (P.L.pull φ).ι) (i : L'.ι) (h : (P.L.pull φ).U j ⊓ L'.U i ≤ φ ⁻¹ᵁ P.L.U (j PUnit.unit)), (φ.appLE _ _ h).hom (th.f (j PUnit.unit)) = (show Γ(A'.left, (P.L.pull φ).U j ⊓ L'.U i) from (w.s (j, i)).val) * resG _ inf_le_right (th'.f i)) ∧ (∀ y : Sp R', ∃ x : A'.left, A'.hom x = y ∧ x ∈ Out.nonzeroLocus th') ∧ (∀ s : L'.Sec, ∃! a : R', ∀ i, s.f i = constFn A'.hom _ a * th'.f i) := by
  intro hS R R' _ _ _ f P A' φ L' w th hφ hL' hw hth
  have refl : LBIso P.L (P.L.pull (𝟙 _)) :=
    LBIso.chartPull (chartPullUnpull P.L _ rfl) (chartPullId _)
      (exists_iso_linComb (F := 𝟙 P.A.left) P.isLB (fun _ : PUnit => 𝟙 _) (fun _ => 1) fun _ _ _ => rfl)
  refine ⟨generates hS P (t := 𝟙 _) (φ := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩) P.isLB refl th hth, ?_⟩
  obtain ⟨th', h⟩ := sec_pull_down ((isGen_iff w).1 hw) P.isLB hL' th
  have nz := fibre_nonzero_of_pull hL' h hφ hth
  refine ⟨th', fun j i le => fn_ext fun y hy => ?_, nz, generates hS P hφ hL' ⟨w, hw⟩ th' nz⟩
  refine (gs_appLE φ _ _ le (𝟙 _) y hy _).trans ((h _ (𝟙 _) y _ i (le hy) hy.2).trans (Eq.symm ?_))
  exact (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) (gs_unit (𝟙 _) y _ hy _) (gs_res _ y _ hy _))
end GlobalTheory.SectionBaseChange
