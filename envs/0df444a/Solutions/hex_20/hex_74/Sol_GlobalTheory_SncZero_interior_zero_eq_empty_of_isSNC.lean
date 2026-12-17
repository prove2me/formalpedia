-- Prove2me | solution 1 for GlobalTheory.SncZero.interior_zero_eq_empty_of_isSNC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:48:15.271317+00:00
-- url     : https://prove2.me/submissions/5a23c597-9389-4427-a2b2-ed6ebdde34b1

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_c6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionDiagonalInteriorEmpty
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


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
open GlobalTheory GlobalTheory.SncZero
namespace GlobalTheory.SncZero
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X]
    (At : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) {r : ℕ} (mu : Fin r → ℕ)
    (D : Fin r → Set X) (hs : IsSection At L s)
    (hn : ReciprocityTheory.AnForm.M.IsSNC At L s mu D) : interior {y | s y y = 0} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ψ, -, hxs, hsub, σ, -, -, u, -, hu, hform⟩ := hn x
  have hopen : IsOpen (ψ '' (interior {y | s y y = 0} ∩ ψ.source)) :=
    ψ.isOpen_image_of_subset_source (isOpen_interior.inter ψ.open_source) Set.inter_subset_right
  have hdense : Dense (Set.pi Set.univ (fun _ : Fin e => ({0}ᶜ : Set ℂ))) :=
    dense_pi Set.univ (fun _ _ => dense_compl_singleton (0 : ℂ))
  obtain ⟨z, ⟨y, ⟨hyi, hys⟩, rfl⟩, hz⟩ :=
    hdense.inter_open_nonempty _ hopen ⟨ψ x, x, ⟨hx, hxs⟩, rfl⟩
  have hy0 : s y y = 0 := interior_subset (s := {y | s y y = 0}) hyi
  have hnorm := hs.2 x y y ⟨hsub hys, L.mem_U y⟩
  rw [hy0, norm_zero, zero_mul] at hnorm
  have hxy : s x y = 0 := by
    rcases mul_eq_zero.1 hnorm with h | h
    · exact norm_eq_zero.1 h
    · exact absurd h (Real.exp_pos _).ne'
  rw [hform y hys] at hxy
  rcases mul_eq_zero.1 hxy with h | h
  · exact hu y hys h
  · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h
    rcases hσ : σ k with _ | j
    · rw [hσ] at hk
      exact one_ne_zero hk
    · rw [hσ] at hk
      exact hz j (Set.mem_univ j) (eq_zero_of_pow_eq_zero (n := mu k) hk)
end GlobalTheory.SncZero
