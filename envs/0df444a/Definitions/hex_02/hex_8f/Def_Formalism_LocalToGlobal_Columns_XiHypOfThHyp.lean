-- Prove2me | Definitions.hex_02.hex_8f.Def_Formalism_LocalToGlobal_Columns_XiHypOfThHyp
-- name    : Formalism_LocalToGlobal_Columns_XiHypOfThHyp
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T02:37:48.993867+00:00
-- url     : https://prove2.me/theorems/028f314c-4ce8-5ad4-b858-8526165cef54
-- title:
--   Xi Hyp Of Th Hyp
-- statement:
--   Definitions and structural lemmas for Xi Hyp Of Th Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/XiHypOfThHyp.lean

import Definitions.hex_0a.hex_a6.Def_Formalism_LocalToGlobal_Columns_KernelEquivTrivialTuple
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section Hyp
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {hQ : QE sel (mu : Chr X.F X.E X.K) = ∅} {m2 : ℕ} {al : ∀ j, j ≤ m2 + 1 → L.β j} {Am : Amb X} {u : Pr.Word}
end Hyp
end Formalism.L2.Col


