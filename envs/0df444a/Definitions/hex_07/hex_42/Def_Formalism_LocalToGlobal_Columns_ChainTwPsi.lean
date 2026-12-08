-- Prove2me | Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
-- name    : Formalism_LocalToGlobal_Columns_ChainTwPsi
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T05:44:40.508761+00:00
-- url     : https://prove2.me/theorems/07422fa1-a842-5088-8830-5630424af027
-- title:
--   Chain Tw Psi
-- statement:
--   Definitions and structural lemmas for Chain Tw Psi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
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
section TwPsi
variable {X : Fields} {P : HeightOneSpectrum (𝓞 X.E)}
variable {σ₀ : X.K →+* ℂ} {xi0 : X.E} {D : ℕ}
end TwPsi
section TwCstQOf
variable {X : Fields} {Pr : Primes X} {R : Ranks} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {G : ChGlob X R.m}
end TwCstQOf
section TwFin
variable {X : Fields} {Pr : Primes X} {R : Ranks}
def twE {E : Type} [Field E] {N : ℕ} (s : Fin N) : Sp E N := fun l => if s = l then 1 else 0
open Classical in

def twDig (P : HeightOneSpectrum (𝓞 X.E)) (N : ℕ) (y : X.E) : ℤ :=
  if h : ∃ b : ℤ, IntAt P ((y - b) / (qOf P : X.E) ^ N) then h.choose else 0
end TwFin
section TwFin2
variable {X : Fields} {Pr : Primes X} {R : Ranks}
end TwFin2
end Formalism.L2.Col


