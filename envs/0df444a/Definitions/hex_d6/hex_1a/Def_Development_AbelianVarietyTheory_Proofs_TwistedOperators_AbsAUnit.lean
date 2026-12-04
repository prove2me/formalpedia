-- Prove2me | Definitions.hex_d6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsAUnit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:01:27.458568+00:00
-- url     : https://prove2.me/theorems/d61a61ca-2dfc-53f2-bec4-1e57e090cdeb
-- title:
--   Abs AUnit
-- statement:
--   Definitions and structural lemmas for Abs AUnit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsAUnit.lean

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
open scoped TensorProduct NNReal
namespace GlobalTheory.LeviShift
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : HSpace E} (Φ : WittFrame V)
def bas (u : SV (wittIndex V)) (i : Fin (wittIndex V)) : V.V := if u i = -1 then Φ.f i else Φ.e i
def dbas (u : SV (wittIndex V)) (i : Fin (wittIndex V)) : V.V := if u i = -1 then Φ.e i else Φ.f i
abbrev Supp {k : ℕ} (u : SV k) : Type := {i : Fin k // u i ≠ 0}
variable (hc : CMData F E) (R : Type) [CommRing R] [Algebra F R]
def detMat (u : SV (wittIndex V)) (g : HA R hc.sig V.gram) : Matrix (Supp u) (Supp u) (R ⊗[F] E) :=
  Matrix.of fun i j => hLin hc.sig V.gram R (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.act hc V g (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.coordR V R (bas Φ u j)))
    (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.coordR V R (dbas Φ u i))
def detU (u : SV (wittIndex V)) (g : HA R hc.sig V.gram) : R ⊗[F] E := (detMat Φ hc R u g).det
end General
def absA (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (z : AF F ⊗[F] E) : ℝ≥0 :=
  open Classical in if h : IsUnit z then Doubling.absE F E h.unit else 0
variable {D : D7} {V : HSp D} (Φ : WittFrame V)
def logDelta (u : SV (wittIndex V)) (g : GA D V) : ℝ :=
  Real.log (absA D.host.F D.host.E (detU Φ D.sp.cm (AF D.host.F) u g))
end GlobalTheory.LeviShift
end


