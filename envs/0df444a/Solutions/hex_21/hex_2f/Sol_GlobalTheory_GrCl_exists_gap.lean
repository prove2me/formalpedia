-- Prove2me | solution 1 for GlobalTheory.GrCl.exists_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:15:50.514123+00:00
-- url     : https://prove2.me/submissions/e151dc4e-f7c7-401a-badf-5f2b7207839d

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Definitions.hex_f9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAtlasRefiningCocycle
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasModelComparisonStatement
import Definitions.hex_5a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsOfMapStatement
import Definitions.hex_4c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelOfAtlasStatement
import Definitions.hex_12.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatePolynomialsSurjectiveStatement
import Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinateLinearRelationStatement
import Definitions.hex_d0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatesBaseChangeStatement
import Definitions.hex_a3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellsOfChartsPolynomialStatement
import Definitions.hex_c6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlanarOfDenseCarriersStatement
import Definitions.hex_4f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasLatticeCoordinatesStatement
import Definitions.hex_26.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellAtlasFromLatticeStatement
import Definitions.hex_54.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCoordinatesStepStatement
import Definitions.hex_5b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepAtlasPullbackStatement
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepAtlasRefinementStatement
import Definitions.hex_33.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagClosure
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.GrCl
theorem _root_.solution (s : Finset ℕ) {k m : ℕ} (hk : k ≤ m) : ∃ a b, a ≤ k ∧ k ≤ b ∧ (a ∈ s ∨ a = 0) ∧ (b ∈ s ∨ b = m) ∧
    ∀ e ∈ s, e ≤ a ∨ b ≤ e := by
  classical
  have ex : ∃ b, k ≤ b ∧ (b ∈ s ∨ b = m) := ⟨m, hk, .inr rfl⟩
  refine ⟨Nat.findGreatest (· ∈ s) k, Nat.find ex, Nat.findGreatest_le k, (Nat.find_spec ex).1, ?_, (Nat.find_spec ex).2,
    fun e he => ?_⟩
  · by_cases h : Nat.findGreatest (· ∈ s) k = 0
    · exact .inr h
    · exact .inl (Nat.findGreatest_of_ne_zero rfl h)
  · rcases le_total e k with h | h
    · exact .inl (Nat.le_findGreatest h he)
    · exact .inr (Nat.find_min' ex ⟨h, .inl he⟩)
end GlobalTheory.GrCl
