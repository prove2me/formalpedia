-- Prove2me | Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FujisakiDivisionQuaternionAlgebraModCentre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FujisakiDivisionQuaternionAlgebraModCentre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:58:56.20123+00:00
-- url     : https://prove2.me/theorems/9167ad90-72fb-5492-9152-51a656adf020
-- title:
--   Fujisaki Division Quaternion Algebra Mod Centre
-- statement:
--   Definitions and structural lemmas for Fujisaki Division Quaternion Algebra Mod Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_d3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
namespace GlobalTheory.QSA.FujisakiQ
variable {R : Type*} [CommRing R] {a b : R}
def ofCoords (v : Fin 4 → R) : ℍ[R, a, b] := ⟨v 0, v 1, v 2, v 3⟩
def lmat (w : ℍ[R, a, b]) : Matrix (Fin 4) (Fin 4) R :=
  !![w.re, a * w.imI, b * w.imJ, -(a * b) * w.imK;
     w.imI, w.re, b * w.imK, -(b * w.imJ);
     w.imJ, -(a * w.imK), w.re, a * w.imI;
     w.imK, -w.imJ, w.imI, w.re]
variable [TopologicalSpace R] [IsTopologicalRing R]
end GlobalTheory.QSA.FujisakiQ
namespace GlobalTheory.QSA.FujisakiQ
variable {F : Type} [Field F] [NumberField F] {a b : F}
end GlobalTheory.QSA.FujisakiQ
namespace GlobalTheory.QSA.FujisakiQ
end GlobalTheory.QSA.FujisakiQ


