-- Prove2me | solution 1 for UpperTheory.Lit.Rallis.FockDensCart.fockDense_cart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:48:27.40988+00:00
-- url     : https://prove2.me/submissions/c8acccef-39ef-4c23-b9d2-c64aad91820c

import Mathlib
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_87.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOfVac
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsONBasis
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_46.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ThetaFunApproxByFockVectorsOfCartanInvolutions
import Theorems.hex_b1.hex_d4.Thm_UpperTheory_Lit_Rallis_FockDensCart_exists_fr_of_cartanInv
import Theorems.hex_32.hex_a0.Thm_UpperTheory_Lit_Rallis_FockDensCart_isFockVec_of_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_54.hex_45.Thm_GlobalTheory_FockDensity_fockDense
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Rallis UpperTheory.Lit.Rallis.FockDensCart
open GlobalTheory
namespace UpperTheory.Lit.Rallis.FockDensCart
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ θ : InfFam D, IsInfFam θ → ∀ S T : HSp D, ∀ (μ : Measure (WO S T)) (𝓕 : Set (WO S T)), IsCovolOne (ratL T S) μ 𝓕 → ∀ (sS : RealMat S) (sT : RealMat T), (∀ τ, IsCartanInv (gramAt D S τ) (sS τ)) → (∀ τ, IsCartanInv (gramAt D T τ) (sT τ)) → ∀ f, IsThetaFunO ψ S T f → ∃ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) ∧ f ∈ GlobalTheory.Size.thetaLevel ψ S T U ∧ ∀ (d : ℕ) (δ : ℝ≥0∞), 0 < δ → ∃ g, IsFockVec ψ θ S T sS sT g ∧ g ∈ GlobalTheory.Size.thetaLevel ψ S T U ∧ sobO ψ θ μ 𝓕 d (f - g) < δ := by
  intro D ψ hψ θ hθ S T μ 𝓕 hm sS sT hsS hsT f hf
  obtain ⟨A, rfl⟩ := exists_fr_of_cartanInv S sS hsS
  obtain ⟨B, rfl⟩ := exists_fr_of_cartanInv T sT hsT
  obtain ⟨U, hU, hfU, hd⟩ := GlobalTheory.FockDensity.fockDense D S T A B θ ψ hψ hθ μ 𝓕 hm f hf
  refine ⟨U, hU, hfU, fun d δ hδ => ?_⟩
  obtain ⟨g, hg, hgU, hlt⟩ := hd d δ hδ
  exact ⟨g, isFockVec_of_mem hψ hθ A B U hg, hgU, hlt⟩
end UpperTheory.Lit.Rallis.FockDensCart
