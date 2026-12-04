-- Prove2me | solution 1 for GlobalTheory.LeviSign.cf_Eop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:23:17.771279+00:00
-- url     : https://prove2.me/submissions/eff50dc5-30fa-4a9f-82eb-ee9534426ae6

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_f5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolic
import Theorems.hex_31.hex_f2.Thm_GlobalTheory_LeviSign_cf_coordR
import Theorems.hex_40.hex_8f.Thm_GlobalTheory_LeviSign_hD_vecOf_dualOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LeviSign
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) {V : HSpace E} (Φ : WittFrame V) (R : Type) [CommRing R] [Algebra F R]
variable {hc Φ R}
namespace GlobalTheory.LeviSign
theorem _root_.solution {x z : SignType × Fin (wittIndex V)} (hx : x.1 ≠ 0) (y : Fin V.rank → R ⊗[F] E) :
    cf hc R (dualOf Φ x.1 x.2) (Eop hc Φ R z y) = if z = x then cf hc R (dualOf Φ x.1 x.2) y else 0 := by
  unfold Eop
  by_cases hz : z.1 = 0
  · rw [if_pos hz, LinearMap.zero_apply, map_zero, if_neg]
    rintro rfl; exact hx hz
  · rw [if_neg hz, LinearMap.smulRight_apply, map_smul, cf_coordR, hD_vecOf_dualOf Φ hz hx, Prod.mk.eta, Prod.mk.eta,
      smul_eq_mul]
    split_ifs with h
    · subst h; rw [map_one, mul_one]
    · rw [map_zero, mul_zero]
end GlobalTheory.LeviSign
