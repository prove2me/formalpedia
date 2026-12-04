-- Prove2me | Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIntegralIffLatticeUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIntegralIffLatticeUnimodular
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:21:18.242201+00:00
-- url     : https://prove2.me/theorems/25515fee-d6b1-549e-9563-6dda654870ce
-- title:
--   Twisted Conj Integral Iff Lattice Unimodular
-- statement:
--   Definitions and structural lemmas for Twisted Conj Integral Iff Lattice Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.TwOrbUnimod
open GlobalTheory.TwOrbLat
section Mat
variable {L : Type} [Field L] {a : ℕ}
end Mat
end GlobalTheory.TwOrbUnimod
noncomputable section
namespace GlobalTheory.TwOrbUnimod
open GlobalTheory.TwOrbLat
section Herm
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K) (β : B.A) {a : ℕ}
end Herm
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {K : GlobalTheory.UnitLemma.UQ}
  (e : K.E ≃+* w.adicCompletion E) {a : ℕ} {B : GlobalTheory.UnitLemma.InvAlg K} (b : Module.Basis (Fin a) K.E B.A)
end GlobalTheory.TwOrbUnimod
namespace GlobalTheory.TwOrbUnimod
open GlobalTheory.TwOrbLat
end GlobalTheory.TwOrbUnimod


