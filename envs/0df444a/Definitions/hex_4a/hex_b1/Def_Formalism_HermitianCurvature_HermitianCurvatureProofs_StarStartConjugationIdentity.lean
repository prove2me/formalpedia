-- Prove2me | Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:51:48.090967+00:00
-- url     : https://prove2.me/theorems/4ab10db9-a961-5440-a63b-91cfacfaadef
-- title:
--   Star Start Conjugation Identity
-- statement:
--   Definitions and structural lemmas for Star Start Conjugation Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StarStartConjugationIdentity.lean

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
def Cz (st : Start A) (a : A) : Prop := ∀ b ∈ kAlg st, Commute b a
variable {S : Type} [Fintype S] [DecidableEq S]
end
end
section Fn
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
def FC (L : LevelData A r) (a : A) : Prop := ∀ g ∈ L.fns, Commute a g
def FP (L : LevelData A r) (a : A) : Prop := ∀ b, FC L b → Commute b a
end Fn
section Span
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
end Span
section Main
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
end Main
end Formalism.FourierDecayAlt.P.TLA.M2


