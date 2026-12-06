-- Prove2me | solution 2 for P2M_ChowFormHeightComparison__CF_V_le_ker_constantCoeff_a51601bb10d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:33.564141+00:00
-- url     : https://prove2.me/submissions/0f4723e7-3ff3-4acb-a305-1a2297edc8ea

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {m : ℕ}
namespace ChowFormHeightComparison₂.CF.V
theorem _root_.solution {P : Ideal (MvPolynomial (Fin m) κ)} (h : IsProjPrime P) :
    P ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin m) κ →+* κ) := by
  intro f hf
  rw [RingHom.mem_ker]
  by_contra hne
  have h0 := h.isHomog f hf 0
  rw [homogeneousComponent_zero, ← constantCoeff_eq] at h0
  exact h.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h0 ((Ne.isUnit hne).map C))
end ChowFormHeightComparison₂.CF.V
