-- Prove2me | Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:40:44.14049+00:00
-- url     : https://prove2.me/theorems/cae79f75-0205-548f-ae43-6515259662ec
-- title:
--   Valuation Det Eq One
-- statement:
--   Definitions and structural lemmas for Valuation Det Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationDetEqOne.lean

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_02.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCosetsDetFiniteSum
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial MeasureTheory GroundTheory.Automorphic UpperTheory.V.Af GlobalTheory.HenQ
open scoped ValuativeRel Pointwise
namespace GlobalTheory.HenQ.ShellOp
section General
open GroundTheory.Automorphic.Spherical GLnLocal Iwasawa HeckeAlgebra
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
variable (F n) in

def intShell (k : ℕ) : Set (GL (Fin n) F) :=
  {g | (∀ i j, g.val i j ∈ (ValuativeRel.valuation F).integer) ∧
    ValuativeRel.valuation F g.val.det = ValuativeRel.valuation F (GLnLocal.uniformizer F : F) ^ k}
end General
end GlobalTheory.HenQ.ShellOp
namespace GlobalTheory.HenQ.ShellOp
section Series
end Series
end GlobalTheory.HenQ.ShellOp
namespace GlobalTheory.HenQ.ShellOp
section Hecke
open GroundTheory.Automorphic.Spherical GLnLocal Iwasawa HeckeAlgebra
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
end Hecke
end GlobalTheory.HenQ.ShellOp
namespace GlobalTheory.HenQ.ShellOp
section Global
open GroundTheory.Automorphic.Spherical GLnLocal Iwasawa HeckeAlgebra
variable {K : Type} [Field K] [NumberField K]
end Global
end GlobalTheory.HenQ.ShellOp
namespace GlobalTheory.HenQ
open GroundTheory.Automorphic.Spherical GLnLocal Iwasawa HeckeAlgebra
end GlobalTheory.HenQ


