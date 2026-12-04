-- Prove2me | solution 1 for GlobalTheory.length_coh_zero_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:58:30.860807+00:00
-- url     : https://prove2.me/submissions/3db4bb58-9a68-40f5-958f-6e7edd76e688

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_c1.hex_56.Thm_GlobalTheory_length_eq_mul_length_residueField
import Theorems.hex_68.hex_30.Thm_GlobalTheory_QCoh_germ_support_bijective
import Theorems.hex_36.hex_e3.Thm_GlobalTheory_QCoh_isClosed_singleton_of_suppDim_le_zero
import Theorems.hex_53.hex_0e.Thm_GlobalTheory_QCoh_isFiniteLength_stalk
import Theorems.hex_2a.hex_18.Thm_GlobalTheory_restrictGlobal_top
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{u}} {F : X.Modules}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
variable [IsLocallyNoetherian X] [IsFiniteQC F]
namespace GlobalTheory
theorem _root_.solution [CompactSpace X] (h : suppDim F ≤ 0) :
    Module.length R (coh F 0) = ∑ x ∈ (finite_support_of_suppDim_le_zero h).toFinset,
      Module.length (X.presheaf.stalk x) (F.presheaf.stalk x :) *
        (letI := residueFieldAlgebraOver R x; Module.length R (X.residueField x)) := by
  have hf := finite_support_of_suppDim_le_zero h
  letI := hf.fintype
  letI (x : X) := baseModuleStalk F (algebraMap R Γ(X, ⊤)) x
  let l : sectionsOn F ⊤ →ₗ[R] ∀ x : support F, (F.presheaf.stalk x.1 :) :=
    { toFun := fun s x => F.presheaf.germ ⊤ x.1 (Opens.mem_top _) (sectionsOn.toΓ F ⊤ s)
      map_add' := fun s t => funext fun x => by rw [map_add, map_add]; rfl
      map_smul' := fun r s => funext fun x => by
        rw [sectionsOn.toΓ_smul, restrictGlobal_top, germ_smul]; rfl }
  have hl : Function.Bijective l := (germ_support_bijective hf fun x hx =>
    isClosed_singleton_of_suppDim_le_zero h hx).comp (sectionsOn.toΓ F ⊤).bijective
  rw [((cohOn.zeroEquiv R F ⊤).trans (LinearEquiv.ofBijective l hl)).length_eq,
    Module.length_pi_of_fintype, Finset.sum_subtype (p := (· ∈ support F)) _ fun _ => hf.mem_toFinset]
  refine Finset.sum_congr rfl fun x _ => ?_
  letI : Algebra R (X.presheaf.stalk x.1) :=
    ((X.presheaf.germ ⊤ x.1 trivial).hom.comp (algebraMap R Γ(X, ⊤))).toAlgebra
  haveI : IsScalarTower R (X.presheaf.stalk x.1) (F.presheaf.stalk x.1 :) :=
    .of_algebraMap_smul fun _ _ => rfl
  exact length_eq_mul_length_residueField R (isFiniteLength_stalk h x.1)
end GlobalTheory
