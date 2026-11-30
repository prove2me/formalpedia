-- Prove2me | Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotExistsExponentConditionCard
-- name    : Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotExistsExponentConditionCard
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T20:16:13.554946+00:00
-- url     : https://prove2.me/theorems/db052b92-cf7b-412e-99df-ebe749939048
-- title:
--   Not Exists Exponent Condition Card
-- statement:
--   Definitions and structural lemmas for Not Exists Exponent Condition Card, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/NotExistsExponentConditionCard.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AgreementAtAlmostAllSplitPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
namespace GlobalTheory.ToricDenomCheck
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
abbrev scaleTh (c : ∀ i, X.abelian₂ i → FractionRing (X.O i)) : NTw D.R D.host D.what₂ D.LL0 N :=
  { X with th := fun i Q lam δ => c i lam * X.th i Q lam δ }
abbrev constTh (c : ∀ i, Finset (HeightOneSpectrum (𝓞 D.host.E)) → FractionRing (X.O i)) : NTw D.R D.host D.what₂ D.LL0 N :=
  { X with th := fun i Q _ _ => c i Q }
end GlobalTheory.ToricDenomCheck


