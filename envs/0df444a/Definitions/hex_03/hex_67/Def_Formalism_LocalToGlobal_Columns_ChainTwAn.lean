-- Prove2me | Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- name    : Formalism_LocalToGlobal_Columns_ChainTwAn
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T06:54:04.71508+00:00
-- url     : https://prove2.me/theorems/03675033-73ff-5e76-96f2-d0152056afe7
-- title:
--   Chain Tw An
-- statement:
--   Definitions and structural lemmas for Chain Tw An, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section TwAnGen
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
def TwAnIntMap {N M : ℕ} (P : HeightOneSpectrum (𝓞 E)) (f : Sp E N →ₗ[E] Sp E M) : Prop :=
  ∀ v : Sp E N, (∀ l, IntAt P (v l)) → ∀ l, IntAt P (f v l)
end TwAnGen
section TwAnSum
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
def twAnPhi (q A i : ℕ) : E := (i : E) / (q : E) ^ A
end TwAnSum
section TwAnX
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
end TwAnX
end Formalism.L2.Col


