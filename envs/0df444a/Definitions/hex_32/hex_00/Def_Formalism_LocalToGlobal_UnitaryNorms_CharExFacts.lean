-- Prove2me | Definitions.hex_32.hex_00.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExFacts
-- name    : Formalism_LocalToGlobal_UnitaryNorms_CharExFacts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:41:24.317163+00:00
-- url     : https://prove2.me/theorems/32001559-c0db-53d7-89ba-af275abb90ee
-- title:
--   Char Ex Facts
-- statement:
--   Definitions and structural lemmas for Char Ex Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharExFacts.lean

import Definitions.hex_25.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExEta
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
namespace Formalism.L2.Host
namespace CharEx
open Classical in

structure EtaHostFacts {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) : Prop where

  unram : ∀ P : HeightOneSpectrum (𝓞 H.E), (aboveF (L := H.E) H.F (P.under (𝓞 H.F))).card = 1 →
    P.asIdeal.ramificationIdx (𝓞 H.F) = 1

  totReal : ∀ w : InfinitePlace H.F, w.IsReal

  onePsi : ∀ w : InfinitePlace H.F,
    (Finset.univ.filter (fun i => InfinitePlace.mk (embPsi H i) ∈ aboveInf (L := H.E) H.F w)).card = 1

  conj : ∃ c : H.E →ₐ[H.F] H.E, (∀ x, c (c x) = x) ∧ (∀ x, c x = x → ∃ a : H.F, algebraMap H.F H.E a = x) ∧
    (∀ (φ : H.E →+* ℂ) (x : H.E), φ (c x) = starRingEnd ℂ (φ x)) ∧ c H.sqrtMinusD = -H.sqrtMinusD

  roots : ∀ z : H.E, (∃ n : ℕ, 0 < n ∧ z ^ n = 1) → z = 1 ∨ z = -1
  sqrt_ne : H.sqrtMinusD ≠ 0

  sqrt_pos : ∀ s : H.Eˣ, (s : H.E) = H.sqrtMinusD → ∀ i, ∃ r : ℝ, 0 < r ∧ embPsi H i (s : H.E) = Complex.I * r

  card4 : 4 ∣ Fintype.card (R.Psi)

  dsplit : ∀ s : H.Eˣ, (s : H.E) = H.sqrtMinusD →
    ∀ P : HeightOneSpectrum (𝓞 H.E), ordF P s ≠ 0 → (aboveF (L := H.E) H.F (P.under (𝓞 H.F))).card ≠ 1
end CharEx
end Formalism.L2.Host


