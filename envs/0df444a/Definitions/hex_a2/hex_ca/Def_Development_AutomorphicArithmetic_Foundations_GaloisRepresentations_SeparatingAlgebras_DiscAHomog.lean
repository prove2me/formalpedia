-- Prove2me | Definitions.hex_a2.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_DiscAHomog
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_DiscAHomog
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:49:35.344148+00:00
-- url     : https://prove2.me/theorems/a2caaf6b-2da5-553d-94bf-9d163dd9ff58
-- title:
--   Disc AHomog
-- statement:
--   Definitions and structural lemmas for Disc AHomog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/DiscAHomog.lean

import Definitions.hex_d6.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open UpperTheory.Gal.Gen
noncomputable def discA (a n : ℕ) : MvPolynomial (Fin a) ℤ :=
  ∏ p ∈ (Finset.univ : Finset (Fin a)).offDiag, ∏ c ∈ Finset.Icc 1 n,
    (MvPolynomial.X p.1 ^ c - MvPolynomial.X p.2 ^ c)
noncomputable def discB (a : ℕ) : MvPolynomial (Fin a) ℤ :=
  ∏ q ∈ (Finset.univ : Finset (Fin a × Fin a × Fin a)).filter
      (fun q => ¬ (q.1 = q.2.1 ∧ q.2.2 = q.2.1)),
    (MvPolynomial.X q.1 * MvPolynomial.X q.2.2 - MvPolynomial.X q.2.1 ^ 2)


