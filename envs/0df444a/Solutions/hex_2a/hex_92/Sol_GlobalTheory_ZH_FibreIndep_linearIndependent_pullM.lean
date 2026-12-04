-- Prove2me | solution 1 for GlobalTheory.ZH.FibreIndep.linearIndependent_pullM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:30:43.216617+00:00
-- url     : https://prove2.me/submissions/4ad7b7fd-9ffe-4520-bda7-feb712c9b1c4

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_d8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInvertibleAdaptedBasisLinkMatrix
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniversalBasisMoveBaseChange
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearIndependentThetaBasisGeometricFibre
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis
import Theorems.hex_05.hex_a1.Thm_GlobalTheory_ZH_LinkMatrix_mem_span_pullM
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibreIndep
open GlobalTheory.VVRank GlobalTheory.UnivBasisMove
namespace GlobalTheory.ZH.FibreIndep
theorem _root_.solution (hS : SecBaseChangeAnySt) {S : Scheme.{0}} (P : PolAV S) (n : ℕ) (hn : 1 ≤ n)
    {T T' : Over S} [IsAffine T.left] [IsAffine T'.left] (p : T'.left) (hp : ∀ q, q = p) (h : T' ⟶ T)
    {J : Type} [Fintype J] (hJ : Fintype.card J = n ^ P.g) (s : J → SecM P.A P.L n T)
    (hs : ∀ x, ∃ c : J → Γ(T.left, ⊤), x = ∑ i, c i • s i) :
    LinearIndependent Γ(T'.left, ⊤) (fun i => pullM P.A P.L n h (s i)) := by
  have hne : Nonempty (⊤ : T'.left.Opens) := ⟨⟨p, trivial⟩⟩
  have hnt : Nontrivial Γ(T'.left, ⊤) := Scheme.component_nontrivial T'.left ⊤
  obtain ⟨V, hV, b, hb⟩ := hS S P n hn (T'.hom p)
  let l : T' ⟶ overRes (T := baseOver S) V := Over.homMk
    (IsOpenImmersion.lift V.ι T'.hom (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      rw [hp y]
      exact hV)) ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (IsOpenImmersion.lift_fac _ _ _))
  obtain ⟨c, -⟩ := exists_basis P n b hb T' l
  have := Module.Free.of_basis c
  have := Module.Finite.of_basis c
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_)
    (by rw [Module.finrank_eq_card_basis c, Fintype.card_fin, hJ])
  refine Submodule.span_le.2 ?_ (LinkMatrix.mem_span_pullM hS P n hn p hp h x)
  rintro _ ⟨u, rfl⟩
  obtain ⟨a, rfl⟩ := hs u
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [LinearMap.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.ZH.FibreIndep
