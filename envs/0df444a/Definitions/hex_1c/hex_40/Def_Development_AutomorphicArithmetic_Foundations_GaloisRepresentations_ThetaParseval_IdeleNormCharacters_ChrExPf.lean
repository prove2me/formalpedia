-- Prove2me | Definitions.hex_1c.hex_40.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_ChrExPf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_ChrExPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:07:07.302488+00:00
-- url     : https://prove2.me/theorems/1c40f05c-3926-5822-9893-c4a4ce5ecbca
-- title:
--   Chr Ex Pf
-- statement:
--   Definitions and structural lemmas for Chr Ex Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/IdeleNormCharacters/ChrExPf.lean

import Mathlib
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_IdeleNormCharacters_AbsFactsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Host Formalism.ConjugateSelfDual Neutral.B1 ReciprocityTheory.Gal
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.Gal.TP.Chr
noncomputable section
namespace UpperTheory.Gal.TP.Chr
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def psi (μ : HChar E) (k : ℕ) (s : ℤ) : HChar E := μ ^ k * Model.absC E ((s : ℂ) / 2)
end UpperTheory.Gal.TP.Chr
end


