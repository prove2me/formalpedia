-- Prove2me | solution 1 for Formalism.L2.Col.eq_of_pullW_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:39:39.561169+00:00
-- url     : https://prove2.me/submissions/35870a58-5b64-4aa7-b2eb-de6a52702992

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_b9.hex_d5.Thm_Formalism_L2_Col_owedS_exists_int
import Theorems.hex_d2.hex_a4.Thm_Formalism_L2_Col_owedS_ringHom_eq
import Theorems.hex_fd.hex_d6.Thm_Formalism_L2_Col_owedS_emb_of_embO
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif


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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) {τ τ' : X.Tau}
    (h : pullW τ w = pullW τ' w) (hP : pullW τ w ∈ Pr.vT u) : τ = τ' := by
  apply owedS_emb_of_embO hX
  obtain ⟨h1, h2⟩ := T_unif hX hPr u ⟨pullW τ w, hP⟩
  have hc : Nat.card (𝓞 X.E ⧸ (pullW τ w).asIdeal) = Pr.T u := by
    rw [← hPr.vT_norm u _ hP, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have := (pullW τ w).isPrime
  exact owedS_ringHom_eq (X.embO τ) (X.embO τ') w.asIdeal w.isPrime.ne_top (pullW τ w).asIdeal (pullW τ w).ne_bot
    (fun x hx => hx) (fun x hx => by rw [h] at hx; exact hx) (Pr.T u) h1 h2
    (owedS_exists_int _ (hPr.T_prime u) hc)
end Formalism.L2.Col
