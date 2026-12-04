-- Prove2me | solution 1 for GlobalTheory.LargeCover.exists_pow_root_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:18.851549+00:00
-- url     : https://prove2.me/submissions/3f9de47b-d02e-4d48-b8d3-81abde831842

import Mathlib
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsVanishingOffFramesLeSpanShortTheta
import Definitions.hex_9f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsStabiliserInvariantPullBoundedSection
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanShortGenUpto
import Theorems.hex_2b.hex_20.Thm_GlobalTheory_FiniteFlatKilled_pow_card_eq_one
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory.Dict.Extend GlobalTheory.Dict.Pull
open GlobalTheory GlobalTheory.LargeCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LargeCover
theorem _root_.solution (K : Type) [Field K] [NumberField K] :
    ∃ w : ℕ, 0 < w ∧ ∀ (u : K) (n : ℕ), 0 < n → u ^ n = 1 → u ^ w = 1 := by
  refine ⟨NumberField.Units.torsionOrder K, NumberField.Units.torsionOrder_pos K, fun u n hn hu => ?_⟩
  have hi : IsIntegral ℤ u := IsIntegral.of_pow hn (hu ▸ isIntegral_one)
  have h1 : (⟨u, hi⟩ : 𝓞 K) ^ n = 1 := Subtype.ext hu
  let v : (𝓞 K)ˣ := Units.ofPowEqOne _ n h1 hn.ne'
  have hv : v ∈ NumberField.Units.torsion K :=
    (CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Units.pow_ofPowEqOne h1 hn.ne'⟩)
  have h2 : (⟨v, hv⟩ : NumberField.Units.torsion K) ^ NumberField.Units.torsionOrder K = 1 := by
    unfold NumberField.Units.torsionOrder
    first | exact pow_card_eq_one | exact pow_card_eq_one'
  have h3 : v ^ NumberField.Units.torsionOrder K = 1 := congrArg Subtype.val h2
  exact congrArg (fun x : (𝓞 K)ˣ => ((x : 𝓞 K) : K)) h3
end GlobalTheory.LargeCover
