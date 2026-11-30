-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.Av.afp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:05:04.196848+00:00
-- url     : https://prove2.me/submissions/fba83b5b-1f77-4a4e-bc96-75fcf622c779

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_01.hex_98.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheoremStatement
import Definitions.hex_59.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAddEquiv
import Theorems.hex_ef.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_iff_of_map
import Theorems.hex_70.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_pFun_iff
import Theorems.hex_b8.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_GR_Av_afFun_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.Av
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {X N : Type} [AddCommGroup X] [AddCommGroup N] (e : N ≃+ X)
variable {M : Submodule R (X → C)} {M' : Submodule R (N → C)}
namespace GlobalTheory.CompanionTheory.Ar.GR.Av
theorem _root_.solution (h : ∀ f, f ∈ M ↔ f ∘ e ∈ M') (p : ℕ) (f : X → C) :
    f ∈ afFun p M ⊔ pFun (C := C) R p X ↔ f ∘ e ∈ afFun p M' ⊔ pFun (C := C) R p N := by
  refine iff_of_map e ?_ f
  rw [Submodule.map_sup, map_trL e (afFun_iff e h p), map_trL e (pFun_iff e p)]
end GlobalTheory.CompanionTheory.Ar.GR.Av
