-- Prove2me | solution 1 for Formalism.L2.Col.Primes.Ok.piT_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:31:37.277644+00:00
-- url     : https://prove2.me/submissions/3265dc39-650b-4700-8123-5f808ba78af0

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Primes
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col.Primes
namespace Ok
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) : Pr.piT u ≠ 0 := by
  intro h0
  have h := hPr.piT_norm u
  rw [h0, zero_mul] at h
  have hT := (hPr.T_prime u).pos
  have hne : ((Pr.T u : ℕ) : 𝓞 X.E) ≠ 0 := by exact_mod_cast hT.ne'
  exact hne h.symm
end Ok
end Formalism.L2.Col.Primes
