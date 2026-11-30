-- Prove2me | solution 1 for GlobalTheory.RepUniq.NoZero.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:34:04.748456+00:00
-- url     : https://prove2.me/submissions/eabc24c9-89b7-4cb2-bdab-979f01f8dea1

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_RepUniq_NoZero_cancel
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.RepUniq
open TopologicalSpace GlobalTheory.Cartier GlobalTheory.ProjSpace
variable {σ : Type} {T T' X X' X'' : Scheme.{0}}
namespace GlobalTheory.RepUniq
namespace NoZero
theorem _root_.solution {W : T.Opens} {f f' : σ → Γ(T, W)} (hf : NoZero f)
    (H : ∀ t ∈ W, ∃ (V : T.Opens) (h : V ≤ W), t ∈ V ∧ ∃ u : Γ(T, V), IsUnit u ∧
      ∀ i, resG T h (f' i) = u * resG T h (f i)) :
    ∃ u : Γ(T, W), IsUnit u ∧ ∀ i, f' i = u * f i := by
  choose V hV ht u hu e using fun t : W => H t.1 t.2
  obtain ⟨r, hr'⟩ : ∃ r : Γ(T, W), ∀ t, resG T (hV t) r = u t :=
    (T.sheaf.existsUnique_gluing' V W (fun t => homOfLE (hV t))
    (fun t h => Opens.mem_iSup.2 ⟨⟨t, h⟩, ht _⟩) u (fun a b => by
      refine (hf.res (inf_le_left.trans (hV a) : V a ⊓ V b ≤ W)).cancel fun i => ?_
      have e₁ := congrArg (resG T (inf_le_left : V a ⊓ V b ≤ _)) (e a i)
      have e₂ := congrArg (resG T (inf_le_right : V a ⊓ V b ≤ _)) (e b i)
      rw [map_mul, resG_resG, resG_resG] at e₁ e₂
      exact e₁.symm.trans e₂)).exists
  refine ⟨r, T.toRingedSpace.isUnit_of_isUnit_germ _ _ fun t h => ?_, fun i => ext_germ fun t h => ?_⟩
  · have := (hu ⟨t, h⟩).map (T.presheaf.germ _ t (ht ⟨t, h⟩)).hom
    rwa [← hr', germ_resG] at this
  · have := congrArg (T.presheaf.germ _ t (ht ⟨t, h⟩)).hom (e ⟨t, h⟩ i)
    rwa [← hr', ← map_mul, germ_resG, germ_resG] at this
end NoZero
end GlobalTheory.RepUniq
