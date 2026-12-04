-- Prove2me | Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
-- name    : Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:18:59.912011+00:00
-- url     : https://prove2.me/theorems/24d01755-7baa-5a58-8847-a96727279e53
-- title:
--   Adjoint Frobenius Preserves Ramified
-- statement:
--   Definitions and structural lemmas for Adjoint Frobenius Preserves Ramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AdjointFrobeniusPreservesRamified.lean

import Mathlib
import Definitions.hex_a8.hex_e5.Def_Formalism_LocalToGlobal_Columns_SmulMemTrpSet
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_81.hex_72.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_RamifiedLatticeOperatorIdentity
import Definitions.hex_a7.hex_c7.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_FourierIsometryOnNormKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
section CoordLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
  {N : Submodule (𝓞 E) (Sp E n)}
variable {co : Sp E n → (Fin n → 𝓞 E ⧸ P.asIdeal)}
end CoordLemmas
section FibLemmas
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {d : DecoSet E n ST SG} {P : ST} {q : 𝓞 E} {co : Sp E n → (Fin n → 𝓞 E ⧸ P.1.asIdeal)}
end FibLemmas
section FibModel
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
  {d : DecoSet E n ST SG} {P : ST} {q : 𝓞 E} {co : Sp E n → (Fin n → 𝓞 E ⧸ P.1.asIdeal)}
end FibModel
section Exists
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Exists
section Apply
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
end Apply
section Dict
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  {C : CoefPk X n (DecoSet X.E n ST SG)} {Λ : LevFam X.E X.K n SG}
attribute [local instance] resField resFintype
open Classical
variable {P : ST} {q : 𝓞 X.E} {d : DecoSet X.E n ST SG} {co : Sp X.E n → (Fin n → 𝓞 X.E ⧸ P.1.asIdeal)}
  {R : Type} [CommRing R] {σ : X.K →+* R}
end Dict
section T1
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
attribute [local instance] resField resFintype
open Classical
variable {P : ST} {q : 𝓞 X.E}
section Lin
variable {C Λ} {d : DecoSet X.E n ST SG} {co : Sp X.E n → (Fin n → 𝓞 X.E ⧸ P.1.asIdeal)}
  {R : Type} [CommRing R] {σ : X.K →+* R}
end Lin
end T1
section T7
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : LevFam X.E X.K n SG)
attribute [local instance] resField resFintype
open Classical
variable {P : ST} {q : 𝓞 X.E}
section DictC
variable {C Λ} {d : DecoSet X.E n ST SG} {co : Sp X.E n → (Fin n → 𝓞 X.E ⧸ P.1.asIdeal)} {σ : X.K →+* ℂ}
end DictC
end T7
section ColsT1
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
variable (Ps : CharT X Pr)
end ColsT1
section AdjA
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end AdjA
section AdjB
variable {X : Fields}
end AdjB
section AdjC
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (Ps : CharT X Pr)
end AdjC
section AdjD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
end AdjD
section AdjF
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (Ps : CharT X Pr)
end AdjF
section RamStable
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (Ps : CharT X Pr)
end RamStable
end Formalism.L2.Col


