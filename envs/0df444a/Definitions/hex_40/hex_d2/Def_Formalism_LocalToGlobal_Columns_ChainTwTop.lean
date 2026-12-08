-- Prove2me | Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
-- name    : Formalism_LocalToGlobal_Columns_ChainTwTop
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T17:11:27.907434+00:00
-- url     : https://prove2.me/theorems/40d2157e-618a-5bff-911c-a3a3414a207f
-- title:
--   Chain Tw Top
-- statement:
--   Definitions and structural lemmas for Chain Tw Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwTop.lean

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_47.hex_5f.Def_Formalism_LocalToGlobal_Columns_WithTopLevGTop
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
section TwTop
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (m2 : ℕ)
open Classical
def twIdxTop (Λt : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Θt : ∀ j, LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K))) :
    ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)) :=
  (twIdx Ch sel mu cst m2).withTop m2 Λt Θt
variable {Ch sel mu cst m2}
variable (Ch sel mu cst) in

def TwChrRoot : Prop :=
  ∀ (j : ℕ) (P : rowSG Pr sel mu) (h r : AutY X R j), r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp j P.1) h →
    ∃ n : ℕ, 0 < n ∧ chiInv Ch sel mu cst j P h r ^ n = 1
end TwTop
end Formalism.L2.Col


