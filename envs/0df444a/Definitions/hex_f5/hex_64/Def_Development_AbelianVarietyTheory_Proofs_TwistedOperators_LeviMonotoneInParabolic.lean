-- Prove2me | Definitions.hex_f5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolic
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:01:10.515318+00:00
-- url     : https://prove2.me/theorems/f564094b-c8d7-5c7d-a962-b5d84fea4cb6
-- title:
--   Levi Monotone In Parabolic
-- statement:
--   Definitions and structural lemmas for Levi Monotone In Parabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LeviMonotoneInParabolic.lean

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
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
namespace GlobalTheory.LeviSign
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act parab)
section Comb
def Aset {k : ℕ} (u : SV k) : Finset (SignType × Fin k) := Finset.univ.filter fun x => x.1 * u x.2 = 1
end Comb
section Ops
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) {V : HSpace E} (Φ : WittFrame V) (R : Type) [CommRing R] [Algebra F R]
def cf (v : V.V) : (Fin V.rank → R ⊗[F] E) →ₗ[R ⊗[F] E] R ⊗[F] E where
  toFun y := hLin hc.sig V.gram R y (coordR V R v)
  map_add' y y' := hLin_add_left _ _ _ y y' _
  map_smul' c y := hLin_smul_left _ _ _ c y _
def vecOf (s : SignType) (i : Fin (wittIndex V)) : V.V := if s = 1 then Φ.e i else Φ.f i
def dualOf (s : SignType) (i : Fin (wittIndex V)) : V.V := if s = 1 then Φ.f i else Φ.e i
def Eop (x : SignType × Fin (wittIndex V)) : Module.End (R ⊗[F] E) (Fin V.rank → R ⊗[F] E) :=
  if x.1 = 0 then 0 else (cf hc R (dualOf Φ x.1 x.2)).smulRight (coordR V R (vecOf Φ x.1 x.2))
variable {hc Φ R}
variable (hc Φ R) in

def EA (A : Finset (SignType × Fin (wittIndex V))) : Module.End (R ⊗[F] E) (Fin V.rank → R ⊗[F] E) :=
  ∑ x ∈ A, Eop hc Φ R x
end Ops
section Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {hc : CMData F E} {V : HSpace E} {Φ : WittFrame V} {R : Type} [CommRing R] [Algebra F R]
variable (hc R) in

def Ag (g : HA R hc.sig V.gram) : Module.End (R ⊗[F] E) (Fin V.rank → R ⊗[F] E) :=
  (HA.mat R hc.sig V.gram g).1.mulVecLin
end Levi
end GlobalTheory.LeviSign


