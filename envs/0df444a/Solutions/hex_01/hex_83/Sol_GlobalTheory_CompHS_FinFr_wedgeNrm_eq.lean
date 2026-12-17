-- Prove2me | solution 1 for GlobalTheory.CompHS.FinFr.wedgeNrm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:04.360658+00:00
-- url     : https://prove2.me/submissions/bea49cb1-f7e3-4e40-9268-c1cd739e5a77

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameAfterExtIffAnd
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignature
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Theorems.hex_ba.hex_93.Thm_GlobalTheory_FlagTan_KSIso_wedgeOrd_eq
import Theorems.hex_4d.hex_de.Thm_GlobalTheory_FlagTan_wedgeOrd_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open NumberField IsDedekindDomain TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.FlagTan
open scoped ENNReal Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {K : Type} [Field K] [NumberField K] [Algebra c.F K]
open GlobalTheory.CompHS.FinFr
variable {y : FrPt Xo c K} {v : FinitePlace K} (F : FinFr y v)
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.CompHS.FinFr
theorem _root_.solution (h : KSIso (psiSet H) F.pt.1) {e : Ix Dw → ℤ} {s : ι → RulK Xo c K}
    (hs : ∀ i, s i ∈ secK Xo c K e) {o : ι ≃ TIx Dw (psiSet H)} {d : F.T.Fr}
    (hd : IsWedgeVal (psiSet H) o F.φ F.pt.1 s d) : F.wedgeNrm s = ENNReal.ofReal (F.abs d) := by
  rw [wedgeNrm, h.wedgeOrd_eq F.e hs hd, ofReal_abs]
end GlobalTheory.CompHS.FinFr
