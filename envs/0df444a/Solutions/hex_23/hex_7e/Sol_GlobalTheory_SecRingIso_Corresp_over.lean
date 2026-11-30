-- Prove2me | solution 1 for GlobalTheory.SecRingIso.Corresp.over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:00:11.656008+00:00
-- url     : https://prove2.me/submissions/2f6ac7da-0036-40a9-b6a4-cd87b7608949

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_0b.hex_0b.Thm_GlobalTheory_SecRingIso_hom_ext_spec
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_SecRingIso_exists_ch
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_SecRingIso_exists_lin
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
namespace GlobalTheory.SecRingIso
namespace Corresp
theorem _root_.solution {R : Type} [CommRing R] {X X' Z : Scheme.{0}} {L : LB X} {L' : LB X'}
    {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ : Z ⟶ X} {ψ : Z ⟶ X'} (h : Corresp θ φ ψ)
    (p : X ⟶ Spec (CommRingCat.of R)) (p' : X' ⟶ Spec (CommRingCat.of R)) {n : ℕ} (hn : 1 ≤ n)
    (hθ : ∀ (c : R) (a b d : H0 L' n), (∀ j, fn d j = fn a j + resG X' (le_top : ch L' j ≤ ⊤) (scal p' c) * fn b j) →
      ∀ j, fn (θ n hn d) j = fn (θ n hn a) j + resG X (le_top : ch L j ≤ ⊤) (scal p c) * fn (θ n hn b) j)
    {κ : Type} (s : κ → H0 L' n) (hc : ⨆ i, nonzeroLocus (s i) = ⊤) : φ ≫ p = ψ ≫ p' := by
  refine hom_ext_spec fun c z => ?_
  have v : ∀ {Y : Scheme.{0}} (χ : Z ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R)),
      gs (𝟙 Z) z ⊤ ((χ ≫ q).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)) = gs χ z ⊤ (scal q c) :=
    fun χ q => by
      have e := gs_pull (𝟙 Z) χ z ⊤ trivial (scal q c)
      rw [Category.id_comp] at e
      exact e
  rw [v, v]
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc.ge (Set.mem_univ (ψ z)))
  have hi' := (h n hn (s i) (s i) z).1.2 hi
  obtain ⟨j, hj⟩ := exists_ch hi'
  obtain ⟨j', hj'⟩ := exists_ch hi
  obtain ⟨d, hd⟩ := exists_lin (scal p' c) (s i) (s i)
  have e := (h n hn d (s i) z).2 j j' hi hj hj'
  rw [sv, sv, sv, sv, hθ c _ _ d hd, hd, gs_add φ z _ hj, gs_add ψ z _ hj', gs_mul φ z _ hj, gs_mul ψ z _ hj',
    gs_res φ z _ hj, gs_res ψ z _ hj'] at e
  refine (((mem_iff _ φ z hj).1 hi').mul ((mem_iff _ ψ z hj').1 hi)).mul_left_cancel ?_
  linear_combination e
end Corresp
end GlobalTheory.SecRingIso
