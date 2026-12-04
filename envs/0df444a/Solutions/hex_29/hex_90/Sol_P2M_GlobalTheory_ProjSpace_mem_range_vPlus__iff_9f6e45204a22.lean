-- Prove2me | solution 1 for P2M_GlobalTheory_ProjSpace_mem_range_vPlus__iff_9f6e45204a22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:17:01.478485+00:00
-- url     : https://prove2.me/submissions/c1d82e38-39fb-4bd1-b1e4-ba08c03aebfa

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_1b.hex_58.Thm_GlobalTheory_ProjSpace_quotHom_eq_zero_iff
import Theorems.hex_01.hex_00.Thm_P2M_GlobalTheory_ProjSpace_exists_comp_vPlus__iff_b777c0dc951b
import Theorems.hex_d1.hex_19.Thm_GlobalTheory_ProjSpace_basicOpen_formOn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))
namespace GlobalTheory.ProjSpace
theorem _root_.solution (x : PSpace R N) : x ∈ Set.range (vPlusι I) ↔ I ≤ x.asHomogeneousIdeal := by
  constructor
  · rintro ⟨y, rfl⟩ f hf
    change quotHom I f ∈ y.asHomogeneousIdeal
    rw [(quotHom_eq_zero_iff I).2 hf]
    exact zero_mem _
  · intro hx
    obtain ⟨ψ, hψ⟩ := (exists_comp_vPlusι_iff I ((PSpace R N).fromSpecResidueField x)).2 fun i n f hf hI => by
      refine (basicOpen_eq_bot_iff _).1 ?_
      rw [← Scheme.preimage_basicOpen, basicOpen_formOn, eq_bot_iff]
      intro z hz
      refine (hz.2 ?_).elim
      rw [show ((PSpace R N).fromSpecResidueField x) z = x from Scheme.fromSpecResidueField_apply x z]
      exact hx hI
    exact ⟨ψ (IsLocalRing.closedPoint _), (Scheme.Hom.comp_apply ψ _ _).symm.trans
      (hψ ▸ Scheme.fromSpecResidueField_apply x _)⟩
end GlobalTheory.ProjSpace
