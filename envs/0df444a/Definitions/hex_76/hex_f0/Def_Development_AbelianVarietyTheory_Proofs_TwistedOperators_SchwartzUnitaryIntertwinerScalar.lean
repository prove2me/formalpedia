-- Prove2me | Definitions.hex_76.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalar
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:12:16.00868+00:00
-- url     : https://prove2.me/theorems/76f09698-b074-5e0e-b06d-621e7981ddb7
-- title:
--   Schwartz Unitary Intertwiner Scalar
-- statement:
--   Definitions and structural lemmas for Schwartz Unitary Intertwiner Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzUnitaryIntertwinerScalar.lean

import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open MeasureTheory Complex
open scoped Real RealInnerProductSpace ComplexConjugate FourierTransform SchwartzMap
namespace GlobalTheory.RealWeil.SchurSchwartz
variable {l : Type} [Fintype l]
def modPt (q : EuclideanSpace ℝ l) : l ⊕ l → ℝ := Sum.elim 0 fun i => q i
def trPt (p : EuclideanSpace ℝ l) : l ⊕ l → ℝ := Sum.elim (fun i => p i) 0
def modS (q : EuclideanSpace ℝ l) (g : Sch l) : Sch l :=
  SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ l => GlobalTheory.Published.Metaplectic.eChar ⟪q, x⟫) g
def trS (p : EuclideanSpace ℝ l) (g : Sch l) : Sch l := SchwartzMap.compSubConstCLM ℂ (-p) g
end GlobalTheory.RealWeil.SchurSchwartz
namespace GlobalTheory.RealWeil.SchurSchwartz
variable {l : Type} [Fintype l]
end GlobalTheory.RealWeil.SchurSchwartz
end


