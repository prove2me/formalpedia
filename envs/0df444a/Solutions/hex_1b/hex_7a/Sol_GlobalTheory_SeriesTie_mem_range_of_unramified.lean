-- Prove2me | solution 1 for GlobalTheory.SeriesTie.mem_range_of_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:25:00.251727+00:00
-- url     : https://prove2.me/submissions/336fad10-ac87-46e4-b0a4-2d6f29e8fc97

import Mathlib
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeRealRdIff
import Definitions.hex_b2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyAlgHomOfIsIntegral
import Theorems.hex_b6.hex_95.Thm_GlobalTheory_SeriesTie_nonempty_algHom_of_unramified
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeriesTie
theorem _root_.solution (l : ℕ) (O K k L : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [IsAlgClosed (IsLocalRing.ResidueField O)] [Field K] [Algebra O K]
    [IsFractionRing O K] [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [Normal k L] (ι : k →+* K)
    (hl : (l : O) ∈ IsLocalRing.maximalIdeal O)
    (hu : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], (l : 𝓞 L) ∈ P → Algebra.IsUnramifiedAt (𝓞 k) P) (e : K →+* ℂ) (σ : L →+* ℂ)
    (h : ∀ a, σ (algebraMap k L a) = e (ι a)) (x : L) : ∃ y, e y = σ x := by
  letI : Algebra k K := ι.toAlgebra
  obtain ⟨φ⟩ := nonempty_algHom_of_unramified l O K k L hl hu
  letI : Algebra k ℂ := (e.comp ι).toAlgebra
  letI : Algebra L ℂ := σ.toAlgebra
  haveI : IsScalarTower k L ℂ := IsScalarTower.of_algebraMap_eq fun a => (h a).symm
  let ψ : L →ₐ[k] ℂ := { e.comp φ.toRingHom with commutes' := fun a => congrArg e (φ.commutes a) }
  let τ : L ≃ₐ[k] L := ψ.restrictNormal' L
  refine ⟨φ (τ.symm x), ?_⟩
  have := ψ.restrictNormal_commutes L (τ.symm x)
  have h2 : ψ.restrictNormal L (τ.symm x) = x := τ.apply_symm_apply x
  rw [h2] at this
  exact this.symm
end GlobalTheory.SeriesTie
