-- Prove2me | solution 1 for GlobalTheory.ArchLim.PotMeas.isOpen_compl_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:50:16.369362+00:00
-- url     : https://prove2.me/submissions/e66a94e9-ae2a-4910-ae94-8bd23674f48a

import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
import Definitions.hex_0b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingHeightComparison
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_17.hex_f7.Thm_GlobalTheory_PoincSmooth_continuousOn_of_holoOn
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.PotMeas
namespace GlobalTheory.ArchLim.PotMeas
theorem _root_.solution {d : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas d X) {m : ℕ}
    (Λ : Fin m → LocPot X) (sg : Fin m → X → X → ℂ) (h : ∀ i, IsSection A (Λ i) (sg i)) :
    IsOpen (boundary sg)ᶜ := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : ∀ i, sg i x x ≠ 0 := fun i h => hx ⟨i, h⟩
  refine ⟨⋂ i, ((Λ i).U x ∩ sg i x ⁻¹' {0}ᶜ), ?_, isOpen_iInter_of_finite fun i => ?_,
    Set.mem_iInter.2 fun i => ⟨(Λ i).mem_U x, hx' i⟩⟩
  · rintro z hz ⟨i, hi⟩
    have hz' := Set.mem_iInter.1 hz i
    have e := (h i).2 z x z ⟨(Λ i).mem_U _, hz'.1⟩
    have hi' : sg i z z = 0 := hi
    have hne : sg i x z ≠ 0 := hz'.2
    rw [hi', norm_zero, zero_mul] at e
    exact (mul_pos (norm_pos_iff.2 hne) (Real.exp_pos _)).ne e
  · exact (PoincSmooth.continuousOn_of_holoOn A ((h i).1 x)).isOpen_inter_preimage ((Λ i).isOpen_U x)
      isOpen_compl_singleton
end GlobalTheory.ArchLim.PotMeas
