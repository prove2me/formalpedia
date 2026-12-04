-- Prove2me | Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:08:42.606355+00:00
-- url     : https://prove2.me/theorems/91769ca1-ef2d-50ea-b94f-5de690dff3f6
-- title:
--   Unipotent Levi Matrix Action Identity
-- statement:
--   Definitions and structural lemmas for Unipotent Levi Matrix Action Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
def adjG (s : R →+* R) {n : ℕ} (G Gi W : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Gi * cT s W * G
section Adj
variable (s : R →+* R) {n : ℕ} (G Gi : Matrix (Fin n) (Fin n) R)
end Adj
section Assembly
end Assembly
end GlobalTheory.UnipLevi


