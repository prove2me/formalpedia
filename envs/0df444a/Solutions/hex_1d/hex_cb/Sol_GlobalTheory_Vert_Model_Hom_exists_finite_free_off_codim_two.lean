-- Prove2me | solution 1 for GlobalTheory.Vert.Model.Hom.exists_finite_free_off_codim_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:41:50.204672+00:00
-- url     : https://prove2.me/submissions/3c0e0f38-61ca-497f-b181-df2e34168ba7

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_73.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeDimZeroFibreDegreeStatement
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRelDimZeroStatement
import Definitions.hex_a1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteCoverRefineStatement
import Definitions.hex_f2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeRankGenericFibreStatement
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedComplementDimBoundStatement
import Definitions.hex_a9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatLocusCodimBound
import Theorems.hex_14.hex_28.Thm_Formalism_L2_Col_GSD_Iso_dim_eq
import Theorems.hex_79.hex_1f.Thm_Formalism_L2_Pj_genFibre
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PosBaseChange_dim_eq
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_a4.hex_bf.Thm_GlobalTheory_T_affine_finite_cover_refine
import Theorems.hex_9e.hex_37.Thm_GlobalTheory_T_affine_finite_cover_rel_dim_zero
import Theorems.hex_0c.hex_1d.Thm_GlobalTheory_T_closed_complement_dim_bound
import Theorems.hex_4c.hex_6b.Thm_GlobalTheory_T_finite_free_rank_generic_fibre
import Theorems.hex_09.hex_8a.Thm_GlobalTheory_T_relative_dim_zero_fibre_degree
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.Twist
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.Hom
namespace GlobalTheory.Vert.Model.Hom
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B B' : GlobalTheory.Vert.Model O) (f : GlobalTheory.Vert.Model.Hom B' B), GlobalTheory.IsNormalScheme B.X → f.relDim = 0 → ∃ (U : B.X.Opens) (n : ℕ), 0 < n ∧ f.fibreDeg 1 = n ∧ topologicalKrullDim ((U : Set B.X)ᶜ : Set B.X) + 1 ≤ (B.relDim : WithBot ℕ∞) ∧ ∀ x ∈ U, ∃ V : B.X.Opens, x ∈ V ∧ V ≤ U ∧ IsAffineOpen V ∧ IsAffineOpen (f.f ⁻¹ᵁ V) ∧ (letI := (f.f.app V).hom.toAlgebra; Module.Free Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧ Module.Finite Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧ Module.finrank Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) = n) := by
  intro O _ _ _ B B' f hN h0
  obtain ⟨hpos, hdeg⟩ := GlobalTheory.T.relative_dim_zero_fibre_degree O B B' f h0
  let n := Module.finrank f.fnField Γ(f.genFibre, ⊤)
  let P : B.X.Opens → Prop := fun V => IsAffineOpen V ∧ IsAffineOpen (f.f ⁻¹ᵁ V) ∧
    (letI := (f.f.app V).hom.toAlgebra; Module.Free Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧
      Module.Finite Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) ∧ Module.finrank Γ(B.X, V) Γ(B'.X, f.f ⁻¹ᵁ V) = n)
  let U : B.X.Opens := ⨆ V : {V : B.X.Opens // P V}, V.1
  refine ⟨U, n, hpos, hdeg, ?_, fun x hx => ?_⟩
  · refine GlobalTheory.T.closed_complement_dim_bound B.X U B.relDim B.dim_eq fun y hy => ?_
    obtain ⟨V, hyV, hV, hV', hfin⟩ := GlobalTheory.T.affine_finite_cover_rel_dim_zero O B B' f h0 y hy
    obtain ⟨W, hyW, hW, hW', hfree, hfin'⟩ := GlobalTheory.T.affine_finite_cover_refine O B B' f hN y hy V hyV hV hV' hfin
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hW, hW', hfree, hfin',
      GlobalTheory.T.finite_free_rank_generic_fibre O B B' f W ⟨y, hyW⟩ hW hW' hfree hfin'⟩, hyW⟩
  · obtain ⟨⟨V, hP⟩, hxV⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact ⟨V, hxV, le_iSup (fun V : {V : B.X.Opens // P V} => V.1) ⟨V, hP⟩, hP⟩
end GlobalTheory.Vert.Model.Hom
