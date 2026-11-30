-- Prove2me | solution 1 for GlobalTheory.CMVal.LatEnt.exists_hchar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:59:23.501726+00:00
-- url     : https://prove2.me/submissions/352dbe76-978b-4383-957f-bbf23c7e8e47

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdealsStatement
import Definitions.hex_aa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesModStatement
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrderStatement
import Definitions.hex_86.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmRingClassOrderUnitsEqMaxRealSubfieldUnitsStatement
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_bf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEntireLatticeSumOfHeckeLContinuation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5c.hex_34.Thm_GlobalTheory_CMVal_LatEnt_congr_le_hatOUnits
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_CMVal_infDiag_eq
import Theorems.hex_83.hex_83.Thm_GlobalTheory_Mem_TupHecke_continuous_finP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
variable {E : Type} [Field E] [NumberField E] {r : HeightOneSpectrum (𝓞 E) → WithZero (Multiplicative ℤ)} {χ : HChar E}
namespace GlobalTheory.CMVal.LatEnt
theorem _root_.solution {c : Ideal (OF E)} (hc : c ≠ ⊥) [Finite (PicO c)] (θ : PicO c →* ℂˣ) :
    ∃ η : HChar E, IsUnitary η ∧ (∀ k, η.inf k = 1) ∧ ∀ z, finPart η z = θ (QuotientGroup.mk z) := by
  have hn : 0 < Ideal.absNorm c := Nat.pos_of_ne_zero fun h => hc (Ideal.absNorm_eq_zero_iff.1 h)
  have hk : ∀ u, GlobalTheory.Mem.TupHecke.Cong (Ideal.absNorm c) u → θ.comp (QuotientGroup.mk' _) u = 1 := fun u hu => by
    show θ (QuotientGroup.mk u) = 1
    rw [(QuotientGroup.eq_one_iff u).2 (Subgroup.mem_sup_right (congr_le_hatOUnits hn (Ideal.absNorm_mem c) hu)), map_one]
  refine ⟨⟨(θ.comp (QuotientGroup.mk' _)).comp (GlobalTheory.Mem.TupHecke.finP E), GlobalTheory.Mem.TupHecke.continuous_finP hn _ hk,
    fun k => ?_⟩, fun x => ?_, fun k => ?_, fun z => rfl⟩
  · show θ (QuotientGroup.mk (Units.map (algebraMap E (Af E)).toMonoidHom k)) = 1
    rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left (show _ ∈ princ from ⟨k, rfl⟩)), map_one]
  · refine Complex.norm_eq_one_of_pow_eq_one (n := Nat.card (PicO c)) ?_ Nat.card_pos.ne'
    show ((θ _ : ℂˣ) : ℂ) ^ _ = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  · show θ (QuotientGroup.mk' _ (GlobalTheory.Mem.TupHecke.finP E (infDiag k))) = 1
    rw [infDiag_eq]
    show θ (QuotientGroup.mk' _ 1) = 1
    rw [map_one, map_one]
end GlobalTheory.CMVal.LatEnt
