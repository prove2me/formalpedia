-- Prove2me | Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
-- name    : Formalism_LocalToGlobal_Columns_AnisotropicOfPositiveDefinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:03:17.241183+00:00
-- url     : https://prove2.me/theorems/d45d44fb-91ff-5ad1-9b5b-e90a20e342d5
-- title:
--   Anisotropic Of Positive Definite
-- statement:
--   Definitions and structural lemmas for Anisotropic Of Positive Definite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AnisotropicOfPositiveDefinite.lean

import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_7d.hex_d3.Thm_Formalism_L2_Col_conjugatePrime_conjugatePrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section Adj
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def conjugateSplitOff {S0 : Set (HeightOneSpectrum (𝓞 E))} (P : SplitOff S0) : SplitOff S0 :=
  ⟨conjPrime₂ P.1, by
    obtain ⟨h1, h2, h3⟩ := P.2
    refine ⟨?_, ?_, ?_⟩
    · rw [conjIdeal_asIdeal, conjugatePrime_conjugatePrime]
      intro e
      exact h1 (by rw [conjIdeal_asIdeal, e])
    · intro hm
      exact h3 _ hm (conjIdeal_asIdeal P.1).symm
    · intro Q hQ e
      rw [conjIdeal_asIdeal, conjugatePrime_conjugatePrime] at e
      have hQP : Q = P.1 := HeightOneSpectrum.ext e
      exact h2 (hQP ▸ hQ)⟩
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
end Adj
section Aniso
open ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Aniso
section ThZero
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {a b : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
end ThZero
section Final2
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Formalism.BasicNotions.Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Final2
end Formalism.L2.Col


