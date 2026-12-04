-- Prove2me | Definitions.hex_b0.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialOperatorHeisenbergDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialOperatorHeisenbergDerivative
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:18:24.357898+00:00
-- url     : https://prove2.me/theorems/b014bf02-3746-52d1-917d-fc8bced6ff74
-- title:
--   Exists Fock Polynomial Operator Heisenberg Derivative
-- statement:
--   Definitions and structural lemmas for Exists Fock Polynomial Operator Heisenberg Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFockPolynomialOperatorHeisenbergDerivative.lean

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
namespace GlobalTheory.ArchRec.DerFock
open Complex GlobalTheory.FockIndep GlobalTheory.OrientedHeis
open scoped Real
section Mat
variable {m n : ℕ}
end Mat
section Generic
variable {ι X : Type} [Fintype ι] {A : ι → (X → ℂ) → (X → ℂ)} {P : (X → ℂ) → Prop}
end Generic
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {τ : D.what₂.Tau} {sS : Mn S.rank} {sT : Mn T.rank}
  (hS : IsCartanInv (gramAt D S τ) sS) (hT : IsCartanInv (gramAt D T τ) sT) (z z' : Matrix (Fin T.rank) (Fin S.rank) ℂ)
include hS hT
variable (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
include hψ hθ
omit hS hT hψ hθ
end GlobalTheory.ArchRec.DerFock


