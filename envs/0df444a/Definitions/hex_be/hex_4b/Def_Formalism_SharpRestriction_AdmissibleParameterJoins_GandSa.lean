-- Prove2me | Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:47:20.162151+00:00
-- url     : https://prove2.me/theorems/be4b5842-e116-5f8e-bd7b-206fc434c84b
-- title:
--   Gand Sa
-- statement:
--   Definitions and structural lemmas for Gand Sa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSa.lean

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} {L : SizeData₂ D}
def posOn (D : D7) (h t0 : HH D) (T : Finset (HH D)) : Finset (Fin (addOrderOf h)) :=
  Finset.univ.filter (fun i => t0 + (i : ℕ) • h ∈ T)
def BadOrb (X : Inst D L) (h t : HH D) (T : Finset (HH D)) : Prop :=
  ¬ IsGoodOrbit (addOrderOf h) (posOn D h (X.bs h t) T) (L2 D L.sc) (KG L.sc) (rG L.sc) L.sc.delta1
    (hG L.sc) L.sc.x
open Classical in

def BadProb (X : Inst D L) (Cb : ℝ) : Prop :=
  ∀ h : HH D, L.sc.x ^ (L.sc.eps / 4) ≤ (addOrderOf h : ℝ) → ∀ t : HH D,
    (∑ T : Finset (HH D), if t ∈ T ∧ BadOrb X h t T then UnusedSlot33.bern L.sc.delta1 T else 0) ≤
      (Cb * L.sc.x ^ (-2 : ℝ)) * L.sc.delta1
open Classical in

def TopsOK (X : Inst D L) (Cb : ℝ) (T : Finset (HH D)) : Prop :=
  L.sc.delta1 * D.R.n / 2 ≤ (T.card : ℝ) ∧ (T.card : ℝ) ≤ 2 * L.sc.delta1 * D.R.n ∧
  ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p * ((T.filter (fun t => BadOrb X (hP D p) t T)).card : ℝ) ≤
    4 * (Cb * L.sc.x ^ (-2 : ℝ)) * L.sc.delta1 * D.R.n * ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p
end Formalism.MainNotions.J
end


