-- Prove2me | Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefOfNode
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefOfNode
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:29:19.347499+00:00
-- url     : https://prove2.me/theorems/4f41653a-048b-5c5c-a8ce-bca768f7b6e5
-- title:
--   Pos Def Of Node
-- statement:
--   Definitions and structural lemmas for Pos Def Of Node, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PosDefOfNode.lean

import Mathlib
import Definitions.hex_35.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ToPairMul
import Definitions.hex_ba.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteThetaIntegralIntegrableContinuous
import Definitions.hex_08.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnFundamentalDomain
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteUnitaryCocompact
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKOContinuousAndRatInvariant
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_48.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridFiniteDatumVectorThetaFockVacuum
import Definitions.hex_6c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsOfSmoothThetaStable
import Definitions.hex_d8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariantStatement
import Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRationalStatement
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvarianStatement
import Definitions.hex_60.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridTopVertexFormFunctionContinuousLeftInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.DefConv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : Vol G)
def IsInvCont (X : Node) (F : Fn G X) : Prop := Continuous F ∧ ∀ γ ∈ GQ (G.V X), ∀ g, F (γ * g) = F g
def Good (a : Arrow T) (f : Sch G a) : Prop :=
  (Continuous fun p : GA D (G.V a.src) × GA D (G.V a.tgt) => W.kerA a f p.1 p.2) ∧
  (∀ γ ∈ GQ (G.V a.src), ∀ γ' ∈ GQ (G.V a.tgt), ∀ g h, W.kerA a f (γ * g) (γ' * h) = W.kerA a f g h) ∧
  (∀ τ, (gramAt D (G.V a.src) τ).PosDef) ∧ (M.ν a.src).IsHaarMeasure ∧
  IsFundamentalDomain (GQ (G.V a.src)) (M.fd a.src) (M.ν a.src)
end GlobalTheory.DefConv
namespace GlobalTheory.DefConv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) {U : Set T} (S : GridChoice W U)
end GlobalTheory.DefConv
namespace GlobalTheory.DefConv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : Vol G)
end GlobalTheory.DefConv
namespace GlobalTheory.DefConv
end GlobalTheory.DefConv


