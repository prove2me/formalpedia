-- Prove2me | solution 1 for GlobalTheory.CoefChangeCompare.evR_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:13.76093+00:00
-- url     : https://prove2.me/submissions/023666c1-3a87-438a-845f-7de0888f0095

import Mathlib
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_13.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ComplexResidueRing
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_0d.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_FrameRingGlRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.CoefChangeCompare
open Formalism.L2.Pj Formalism.L2.PjFree NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.ComplexResidueRing TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l}
namespace GlobalTheory.CoefChangeCompare
theorem _root_.solution (hWD : ValueWD Xo c) {f : Rul Xo c} (hf : Natural c f) {S : Type} [CommRing S] [Algebra c.F S]
    {p : TRing c.F} {φ : p.R →ₐ[c.F] S} {y₀ : FrPt Xo c p.R} {y : FrPt Xo c S} (h : FrMap φ y₀ y) :
    evR Xo c f y = φ (f p y₀) := by
  obtain ⟨q, ψ, y₁, h₁, e⟩ := evR_spec (y := y) ⟨p, φ, y₀, h⟩
  rw [e]
  exact hWD f hf S q p ψ φ y₁ y₀ y h₁ h
end GlobalTheory.CoefChangeCompare
