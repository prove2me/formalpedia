-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:36:23.736886+00:00
-- url     : https://prove2.me/submissions/e44c089f-79b9-4f23-aa6c-6a0fda2399ea

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Theorems.hex_00.hex_71.Thm_GroundTheory_Arith_Abelian_card_quotient_le_of_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
variable (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {T : Type*} (s : Finset T) (R : (curveK K W).Point → T → Prop)
    (hex : ∀ P, P ∉ E0Set K W → ∃ t ∈ s, R P t)
    (hinj : ∀ P Q t, P ∉ E0Set K W → Q ∉ E0Set K W → R P t → R Q t → P - Q ∈ E0Set K W) :
    KNBound K W (s.card + 1) :=
  card_quotient_le_of_rel (E0 K W) s R hex hinj
end GroundTheory.Arith.Abelian
