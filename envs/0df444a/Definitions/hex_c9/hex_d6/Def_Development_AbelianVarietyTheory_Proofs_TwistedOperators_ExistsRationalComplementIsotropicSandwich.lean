-- Prove2me | Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:21.154086+00:00
-- url     : https://prove2.me/theorems/c9d6d88d-e846-564b-9ed1-0cf28e2c6489
-- title:
--   Exists Rational Complement Isotropic Sandwich
-- statement:
--   Definitions and structural lemmas for Exists Rational Complement Isotropic Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IsoCompl
section Core
variable {E : Type} [Field E]
end Core
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
section Core2
variable {E R : Type} [Field E] [CommRing R] {k w v a b : ℕ}
def smat (B : Fin k → Matrix (Fin w) (Fin v) E) (P : Matrix (Fin w) (Fin a) E) (Q : Matrix (Fin b) (Fin v) E) :
    Matrix (Fin w × Fin v) (Fin k ⊕ Fin a × Fin b) E :=
  Matrix.of fun pq j => Sum.elim (fun i => B i pq.1 pq.2) (fun rs => P pq.1 rs.1 * Q rs.2 pq.2) j
end Core2
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
section Core3
variable {E R : Type} [Field E] [CommRing R] {w v a b : ℕ}
end Core3
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
open GlobalTheory.MixModel
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
open GlobalTheory.MixModel
section Forms
variable {D : D7} (V W : HSp D)
end Forms
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
open GlobalTheory.MixModel
section Forms2
variable {D : D7} (V W : HSp D) {a b : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
  (Q : Matrix (Fin b) (Fin V.rank) D.host.E)
end Forms2
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
open GlobalTheory.MixModel
section Forms3
variable {D : D7} (V W : HSp D) {a b : ℕ} (P : Matrix (Fin W.rank) (Fin a) D.host.E)
  (Q : Matrix (Fin b) (Fin V.rank) D.host.E) (P' : Matrix (Fin a) (Fin W.rank) D.host.E)
  (Q' : Matrix (Fin V.rank) (Fin b) D.host.E)
end Forms3
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
open GlobalTheory.MixModel
end GlobalTheory.IsoCompl
namespace GlobalTheory.IsoCompl
open GlobalTheory.MixModel
end GlobalTheory.IsoCompl


