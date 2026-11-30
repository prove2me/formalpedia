-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ValuationFitting.CH_of_HTD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:30:00.586107+00:00
-- url     : https://prove2.me/submissions/efaf4f26-67c7-4617-9f98-855fcdfe5ea7

import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_CharacteristicFromRanks
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_46.hex_1f.Def_ReciprocityTheory_DualLattices_U10
import Definitions.hex_9e.hex_96.Def_ReciprocityTheory_DualLattices_KilledGen
import Definitions.hex_0c.hex_62.Def_ReciprocityTheory_DualLattices_IdemGen
import Definitions.hex_45.hex_14.Def_ReciprocityTheory_DualLattices_LenEx
import Definitions.hex_5b.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_FittingIdeal_DetMulMemFitt0
import Definitions.hex_c3.hex_57.Def_Formalism_LocalToGlobal_CharacterGerms_PlugUP
import Theorems.hex_54.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_ValuationFitting_lenCoker_le
import Theorems.hex_45.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_CharacteristicFromRanks_CH_of_UP
import Theorems.hex_de.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_CharacteristicFromRanks_alt_step
import Theorems.hex_d1.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_S4_frobSum_alt
import Theorems.hex_da.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_S4_frobSum_const
import Theorems.hex_2e.hex_84.Thm_Formalism_L2_FormalSeriesBounds_S4_one_div_eq_gam_add_rho
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.ValuationFitting
open ReciprocityTheory.PGsh.Up CharacteristicFromRanks
variable {C : Type} [Field C]
namespace Formalism.L2.FormalSeriesBounds.ValuationFitting
theorem _root_.solution (hF : FittGe) [IsAlgClosed C] [CharZero C] {V : VF C} {d : ℕ} [NeZero d]
    {I J : Fin 2 → Type} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
    (G : ∀ g, Cart V d (I g) (J g)) (n j j' rh r : ℕ) (r_eq : r = n + j + j')
    (big : Fin 2 → ZMod d → Prop) (big_compl : ∀ g a, big (1 - g) a ↔ ¬ big g a)
    (rk_big : ∀ g a, big g a → pT G g a = n + j)
    (rk_small : ∀ g a, ¬ big g a → pT G g a = j')
    (l_odd : V.l ≠ 2) (h : Fin 2 → ℕ)
    (ht : ∀ g, Fin (h g) → I g → C) (ht_int : ∀ g i x, V.Ge 0 (ht g i x))
    (vm : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] [Algebra ℤ_[V.l] R]
    (O : Type) [CommRing O] [Algebra ℤ_[V.l] O] (σ : O ≃ₐ[ℤ_[V.l]] O) (cp : R) (gB : ℕ)
    (hS : HodgeTateSetting V.l vm R O σ cp)
    (H : HodgeTateDatum V.l gB vm R O σ cp) (U : UnramData V.l gB vm R O σ cp H)
    (T : Comparison₂ G big rh h ht vm R O σ cp gB H U)
    (hGerm : ∀ g (i : Fin (h g)) (S : ∀ g, Sys (G g)) (t : ∀ g, I g → MvPowerSeries (I g) C),
      (∀ g, (S g).IsT (t g)) →
      upG g (mvExp (∑ x : I g, ht g i x • (MvPowerSeries.X x : MvPowerSeries (I g) C))) ∈
        IntGerm V t) :
    CHProp G n j j' big := by
  have hl1 : 1 < V.l := V.l_prime.one_lt
  have hL : (1 : ℝ) < V.l := by exact_mod_cast hl1
  have hL1 : (0 : ℝ) < (V.l : ℝ) - 1 := by linarith
  have h1 := S4.one_div_eq_gam_add_rho hl1
  have hdiv : ∀ x : ℝ, x / ((V.l : ℝ) - 1) = x * (S4.gam V.l + S4.rho V.l) := fun x => by
    rw [← h1]; ring
  have hgr : 0 ≤ S4.gam V.l + S4.rho V.l := by rw [← h1]; positivity
  have hrh : 0 ≤ (rh : ℝ) * (S4.gam V.l + S4.rho V.l) := mul_nonneg (Nat.cast_nonneg _) hgr
  refine CH_of_UP G n j j' big big_compl h ht ht_int (fun g a ha => ⟨T.e g a, fun hA => ?_,
    fun hB => ?_⟩) hGerm
  · have hr : pT G (1 - g) a + pT G g a = r := by
      rw [rk_big g a ha, rk_small (1 - g) a (fun hh => (big_compl g a).mp hh ha), r_eq]; ring
    refine le_trans (lenCoker_le hF G big rh r h ht l_odd vm R O σ cp gB hS H U T g a ha hr)
      (WithTop.coe_le_coe.mpr ?_)
    rw [S4.frobSum_alt hl1 n j j' (big g) (alt_step big big_compl hA g) (pT G g) (rk_big g)
      (rk_small g) a ha, rk_big g a ha, r_eq]
    have hg : gam V.l = S4.gam V.l := rfl
    unfold upB
    rw [hg]
    simp only [hdiv]
    push_cast
    linarith
  · have hr : pT G (1 - g) a + pT G g a = r := by
      rw [rk_big g a ha, rk_small (1 - g) a (fun hh => (big_compl g a).mp hh ha), r_eq]; ring
    refine le_trans (lenCoker_le hF G big rh r h ht l_odd vm R O σ cp gB hS H U T g a ha hr)
      (WithTop.coe_le_coe.mpr ?_)
    rw [S4.frobSum_const hl1 (n + j) (pT G g) (fun τ => rk_big g τ (hB τ)) a, rk_big g a ha, r_eq]
    unfold upB
    simp only [hdiv]
    push_cast
    linarith
end Formalism.L2.FormalSeriesBounds.ValuationFitting
