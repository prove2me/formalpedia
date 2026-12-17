-- Prove2me | solution 1 for GlobalTheory.FlatLine.Model.flatExistsAt_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:14.641062+00:00
-- url     : https://prove2.me/submissions/22b81d44-43b6-4e70-98c1-8c070d09322c

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotFlatExistsOfIsEmpty
import Theorems.hex_92.hex_23.Thm_GlobalTheory_FlatLine_Model_deg_rescale
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine GlobalTheory.FlatLine.Model
open NumberField IsDedekindDomain Module AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
namespace GlobalTheory.FlatLine.Model
theorem _root_.solution {a : ℝ} (h : FlatExistsAt U x a) (x' : ℝ) : FlatExistsAt U x'
    (a + ((Dw.p : ℝ) - Dw.q) / 2 * (Real.log (2 * Real.pi * x') - Real.log (2 * Real.pi * x))) := fun Z τ =>
  ⟨(h Z τ).1.map fun s => rescale s x', fun s => by
    have h1 := deg_rescale s x
    rw [(h Z τ).2] at h1
    linarith⟩
end GlobalTheory.FlatLine.Model
