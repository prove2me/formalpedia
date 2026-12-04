-- Prove2me | Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:42.998982+00:00
-- url     : https://prove2.me/theorems/b8cb9ac6-2008-5732-8a1e-db6d9acf19e3
-- title:
--   Level Group Ne Top Ne Bot
-- statement:
--   Definitions and structural lemmas for Level Group Ne Top Ne Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelGroupNeTopNeBot.lean

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
namespace GlobalTheory.TopStep.Model
section Q
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}
def SuppQ (P : HeightOneSpectrum (𝓞 X.E)) (M : ℕ) (y : HomE X.E (R.N (m2 + 1)) (R.N R.m)) : Prop :=
  ∀ s, (∀ i, IntAt P (y (Pi.single s 1) (Br.iC (N_m_succ R) i))) ∧
    IntAt P ((qOf P : X.E) ^ M * y (Pi.single s 1) (Br.iL (N_m_succ R)))
end Q
section Depth
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)
end Depth
section Kernel
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ} {u : Pr.Word}
end Kernel
end GlobalTheory.TopStep.Model


