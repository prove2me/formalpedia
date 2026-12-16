-- Prove2me | solution 1 for GlobalTheory.RealMult.LevFlat.surj_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:29:00.284857+00:00
-- url     : https://prove2.me/submissions/0916acb7-a686-4421-9b93-f179c3eb597b

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFlatUniversalTorsionTuple
import Definitions.hex_87.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsIdempotentElemRangeSpMapSubset
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FaithfullyFlatPointsBaseChangeDescent
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_79.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatLevelOf
import Theorems.hex_b1.hex_a6.Thm_GlobalTheory_RealMult_LevFlat_combQ_injective
import Theorems.hex_fe.hex_ad.Thm_GlobalTheory_RealMult_LevFlat_combQ_surjective
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.LevFlat
variable {M O : Type} [CommGroup M] [CommRing O] (ρ : O → M →* M)
variable {ρ}
namespace GlobalTheory.RealMult.LevFlat
theorem _root_.solution (h : IsAct ρ) {N : ℕ} [Finite (O ⧸ Ideal.span {(N : O)})] {u p : Fin 2 → M}
    (hu : ∀ i, u i ^ N = 1) (hp : ∀ i, p i ^ N = 1)
    (huinj : ∀ a b, comb ρ u a b = 1 → (N : O) ∣ a ∧ (N : O) ∣ b)
    (hpinj : ∀ a b, comb ρ p a b = 1 → (N : O) ∣ a ∧ (N : O) ∣ b)
    (hpsurj : ∀ y, y ^ N = 1 → ∃ a b, y = comb ρ p a b) :
    ∀ y, y ^ N = 1 → ∃ a b, y = comb ρ u a b := by
  have hg : Function.Bijective (combQ h hp) := ⟨combQ_injective h hp hpinj, combQ_surjective h hp hpsurj⟩
  let e := Equiv.ofBijective _ hg
  haveI : Finite {y : M // y ^ N = 1} := Finite.of_equiv _ e
  have hf : Function.Bijective (combQ h hu) :=
    (combQ_injective h hu huinj).bijective_of_nat_card_le (Nat.card_congr e).ge
  intro y hy
  obtain ⟨q, hq⟩ := hf.2 ⟨y, hy⟩
  exact ⟨_, _, (congrArg Subtype.val hq).symm⟩
end GlobalTheory.RealMult.LevFlat
