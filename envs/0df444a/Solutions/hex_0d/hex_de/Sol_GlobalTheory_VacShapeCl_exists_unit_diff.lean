-- Prove2me | solution 1 for GlobalTheory.VacShapeCl.exists_unit_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:27:04.814486+00:00
-- url     : https://prove2.me/submissions/1f5c9d02-a28b-4a78-916f-2c2606f99114

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_3f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoBarZero
import Definitions.hex_f5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqActStdLat
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticSelfZeroSplitSupported
import Definitions.hex_24.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureVanishingLatticeEqRowLatticeMatrices
import Theorems.hex_73.hex_d4.Thm_GlobalTheory_VacShapeCl_isConjOf_sig
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_ef.hex_7f.Thm_GlobalTheory_AdelicU_mem_splitPrime
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ef.hex_bb.Thm_GlobalTheory_TwU_IntegralHilbert90Unramified_exists_sub_sig_notMem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open ValuativeRel
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.VacShapeCl
open Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (piW incM AE latAtV At)
namespace GlobalTheory.VacShapeCl
theorem _root_.solution {D : D7} {v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl D.host.F} (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
    (hU : Algebra.Unramified (𝓞 D.host.F) (𝓞 D.host.E)) :
    ∃ (b : 𝓞 D.host.E) (α : Fv D.host.F v), α ∈ v.adicCompletionIntegers D.host.F ∧
      α * (τ (D.sp.cm.sig (b : D.host.E)) - τ (b : D.host.E)) = 1 := by
  haveI := hU
  obtain ⟨b, hb⟩ := GlobalTheory.TwU.IntegralHilbert90Unramified.exists_sub_sig_notMem D.sp.cm.sig (isConjOf_sig D) (splitPrime τ)
  rw [mem_splitPrime] at hb
  have hle := apply_coe_mem τ (b - RingOfIntegers.mapAlgHom D.sp.cm.sig b)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hle
  have h1 := le_antisymm hle (not_lt.1 hb)
  have e : ((b - RingOfIntegers.mapAlgHom D.sp.cm.sig b : 𝓞 D.host.E) : D.host.E) =
      (b : D.host.E) - D.sp.cm.sig (b : D.host.E) := by
    rfl
  have hδ : Valued.v (τ (D.sp.cm.sig (b : D.host.E)) - τ (b : D.host.E)) = 1 := by
    have : τ (D.sp.cm.sig (b : D.host.E)) - τ (b : D.host.E) =
        -τ ((b - RingOfIntegers.mapAlgHom D.sp.cm.sig b : 𝓞 D.host.E) : D.host.E) := by
      rw [e, map_sub]; ring
    rw [this, Valuation.map_neg, h1]
  have hδ0 : τ (D.sp.cm.sig (b : D.host.E)) - τ (b : D.host.E) ≠ 0 := fun h => by
    rw [h, map_zero] at hδ; exact zero_ne_one hδ
  refine ⟨b, (τ (D.sp.cm.sig (b : D.host.E)) - τ (b : D.host.E))⁻¹, ?_, inv_mul_cancel₀ hδ0⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hδ, inv_one]
end GlobalTheory.VacShapeCl
