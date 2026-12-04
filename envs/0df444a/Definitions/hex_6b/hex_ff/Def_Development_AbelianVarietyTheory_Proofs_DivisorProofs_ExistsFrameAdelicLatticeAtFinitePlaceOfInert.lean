-- Prove2me | Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameAdelicLatticeAtFinitePlaceOfInert
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameAdelicLatticeAtFinitePlaceOfInert
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:17:44.385356+00:00
-- url     : https://prove2.me/theorems/6bff287e-0187-5dfe-a7a7-c167d13c3496
-- title:
--   Exists Frame Adelic Lattice At Finite Place Of Inert
-- statement:
--   Definitions and structural lemmas for Exists Frame Adelic Lattice At Finite Place Of Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrameAdelicLatticeAtFinitePlaceOfInert.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertLocBasis
open GlobalTheory.InertSph
section Alg
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
local instance valRing : ValuationRing (Formalism.UG.intL L) :=
  ValuationRing.of_integers (Valued.v : Valuation L (WithZero (Multiplicative ℤ))) (Valuation.integer.integers _)
local instance fracRing : IsFractionRing (Formalism.UG.intL L) L :=
  inferInstanceAs (IsFractionRing (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).valuationSubring L)
end Alg
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E) in

def genAt (v : Pl F) : Set (AE F E) := {z : AE F E | ∃ a : AF F, At (evFin F v) a ∧
  evFin F v a ∈ v.adicCompletionIntegers F ∧ ∃ o : 𝓞 E, z = a • inclR (F := F) (AF F) (o : E)}
end Adelic
end GlobalTheory.InertLocBasis


