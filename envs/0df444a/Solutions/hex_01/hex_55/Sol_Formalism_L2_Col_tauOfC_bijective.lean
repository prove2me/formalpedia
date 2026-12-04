-- Prove2me | solution 1 for Formalism.L2.Col.tauOfC_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:33:31.974154+00:00
-- url     : https://prove2.me/submissions/0bbf92e3-24b0-4982-844c-4dcd89c0ac0d

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_71.hex_16.Thm_P2M_Formalism_L2_Col_conjP_conjP___e05468ada6ac
import Theorems.hex_08.hex_05.Thm_Formalism_L2_Col_seenC_not_bar
import Theorems.hex_a9.hex_c8.Thm_Formalism_L2_Col_seenBarC_not_P
import Theorems.hex_98.hex_3b.Thm_Formalism_L2_Col_tauOfC_spec
import Theorems.hex_af.hex_31.Thm_Formalism_L2_Col_seenC_or_seenBarC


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
variable [Nonempty X.Tau]
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K))
    (hw : (Pr.T u : 𝓞 X.K) ∈ w.asIdeal) : Function.Bijective fun P : {P // P ∈ Pr.vT u} => tauOfC w P.1 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun P P' e => ?_, ?_⟩
  · have e' : tauOfC w P.1 = tauOfC w P'.1 := e
    have h1 := tauOfC_spec hX hPr u w hw P
    have h2 := tauOfC_spec hX hPr u w hw P'
    rw [← e'] at h2
    apply Subtype.ext
    rcases seenC_or_seenBarC hX hPr u w hw with hs | hs
    · exact (h1.resolve_right (hs.not_bar hPr _ P)).symm.trans (h2.resolve_right (hs.not_bar hPr _ P'))
    · have a1 : pullW (tauOfC w P.1) w = conjPrime₂ P.1 := h1.resolve_left (hs.not_P hPr _ P)
      have a2 : pullW (tauOfC w P.1) w = conjPrime₂ P'.1 := h2.resolve_left (hs.not_P hPr _ P')
      rw [← conjP_conjP'₂ P.1, ← a1, a2, conjP_conjP'₂]
  · rw [Fintype.card_coe, hPr.vT_card u]
    rfl
end Formalism.L2.Col
