-- Prove2me | solution 1 for GlobalTheory.InterpChgCover.down_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:25:39.195071+00:00
-- url     : https://prove2.me/submissions/aa35c255-9d98-4995-9525-026ddf3496ab

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_b4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOffBoundary
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmooth
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_3c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenPotentialSmoothPullback
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InterpChgCover
namespace GlobalTheory.InterpChgCover
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : GlobalTheory.ProjVar.Var F} {V : Cover Y} {e : ℕ} {M : Man e}
    {I : ManIs M Y} {ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)} {π : ∀ σ, GlobalTheory.CxPts V.p σ → M.X (ε σ)} (hd : V.IsDown I ε π)
    {σ σ' : 𝓞 F →+* ℂ} {z : GlobalTheory.CxPts V.p σ} {z' : GlobalTheory.CxPts V.p σ'} (h : z'.1 = spMap (starRingEnd ℂ) ≫ z.1) :
    (I.pt _ (π σ' z')).1 = spMap (starRingEnd ℂ) ≫ (I.pt _ (π σ z)).1 := by
  have : Mono (spMap (algebraMap (𝓞 F) F)) := by
    have : IsPreimmersion (spMap (algebraMap (𝓞 F) F)) :=
      IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 F))
    infer_instance
  have : Mono V.j := (MorphismProperty.monomorphisms _).of_isPullback V.pb.flip this
  obtain ⟨w, h₁, h₂⟩ := (hd σ).2 z
  obtain ⟨w', h₁', h₂'⟩ := (hd σ').2 z'
  have h₃ : w' = spMap (starRingEnd ℂ) ≫ w := by rw [← cancel_mono V.j, h₁', Category.assoc, h₁, h]
  rw [← h₂, ← h₂', h₃, Category.assoc]
end GlobalTheory.InterpChgCover
