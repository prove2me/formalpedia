-- Prove2me | solution 1 for GlobalTheory.TorsionCover.pow_eq_one_iff_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:50:16.693046+00:00
-- url     : https://prove2.me/submissions/28d807eb-6737-454d-8b20-e2ead172efa2

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_bb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteEtaleCoverConstantTorsion
import Theorems.hex_90.hex_2e.Thm_GlobalTheory_TorsionCover_hom_pow_eq_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.TorsionCover
namespace GlobalTheory.TorsionCover
theorem _root_.solution {G : Type} [Group G] {n r : ℕ} [NeZero n]
    (hc : Nat.card {x : G // x ^ n = 1} = n ^ r) (j : Multiplicative (Fin r → ZMod n) →* G)
    (hj : ∀ c, j c = 1 → c = 1) (x : G) : x ^ n = 1 ↔ ∃ c, x = j c := by
  refine ⟨fun hx => ?_, fun ⟨c, e⟩ => e ▸ hom_pow_eq_one j c⟩
  have : Finite {x : G // x ^ n = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ (NeZero.ne n))
  let F : Multiplicative (Fin r → ZMod n) → {x : G // x ^ n = 1} := fun c => ⟨j c, hom_pow_eq_one j c⟩
  have hF : Function.Injective F := fun a b e =>
    (injective_iff_map_eq_one j).2 hj (congrArg Subtype.val e)
  have hb := (Nat.bijective_iff_injective_and_card F).2 ⟨hF, by
    rw [hc, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]⟩
  obtain ⟨c, e⟩ := hb.2 ⟨x, hx⟩
  exact ⟨c, (congrArg Subtype.val e).symm⟩
end GlobalTheory.TorsionCover
