-- Prove2me | solution 1 for Formalism.L2.Col.kOneCharacter_trivial_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:48:38.15091+00:00
-- url     : https://prove2.me/submissions/b7cb1d30-a641-4766-99a3-82083924b9d6

import Definitions.hex_01.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TwChrOne
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
import Definitions.hex_7a.hex_06.Def_Formalism_LocalToGlobal_Columns_UnfoldingNonvanishingDoubleCosetHolds
import Definitions.hex_7c.hex_3a.Def_Formalism_LocalToGlobal_Columns_RecLevelSymExt
import Definitions.hex_ec.hex_f9.Def_Formalism_LocalToGlobal_Columns_StabMapRLInjective
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Theorems.hex_6b.hex_44.Thm_Formalism_L2_Col_twClose_c
import Theorems.hex_d1.hex_21.Thm_Formalism_L2_Col_twLamQB_one
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_e7.hex_f3.Thm_Formalism_L2_Col_qth_intAt_iff
import Theorems.hex_a7.hex_a2.Thm_Formalism_L2_Col_qth_mem_JQ
import Theorems.hex_0f.hex_27.Thm_Formalism_L2_Col_qth_mulVec
import Theorems.hex_b5.hex_20.Thm_Formalism_L2_Col_qth_princ_inv
import Theorems.hex_35.hex_18.Thm_Formalism_L2_Col_qth_vq_le
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_18.hex_b8.Thm_TwChrOne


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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution (n r c : ℕ) (hc : 0 < c) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) :
    ∃ N : ℕ, 0 < N ∧ ∀ g : ↥(GLint E n P), lqPrinc P N (g : Sp E n ≃ₗ[E] Sp E n) →
      ∃ h : g ∈ (kOneLevel P n r c ξ).H, (kOneLevel P n r c ξ).lam ⟨g, h⟩ = 1 := by
  have hq0 : ((qOf P : ℕ) : E) ≠ 0 := by exact_mod_cast (Formalism.L2.Ker.qOf_pos P).ne'
  have hq : ((qOf P : ℕ) : 𝓞 E) ∈ P.asIdeal := ciQ_mem P
  have hv0 : P.valuation E ((qOf P : ℕ) : E) ≠ 0 := (map_ne_zero _).2 hq0
  have hvq1 : P.valuation E (qOf P : E) ≤ 1 := qth_vq_le P (qOf P)
  obtain ⟨e, he⟩ : ∃ e : ℕ, WithZero.exp (-(e : ℤ)) ≤ P.valuation E ((qOf P : ℕ) : E) := by
    refine ⟨(-(WithZero.log (P.valuation E ((qOf P : ℕ) : E)))).toNat, ?_⟩
    conv_rhs => rw [← WithZero.exp_log hv0]
    rw [WithZero.exp_le_exp]
    have := Int.self_le_toNat (-(WithZero.log (P.valuation E ((qOf P : ℕ) : E))))
    omega
  refine ⟨(e + 1) * c, Nat.mul_pos (Nat.succ_pos _) hc, fun g hg => ?_⟩

  have hexp : WithZero.exp (-(((e + 1) * c : ℕ) : ℤ)) ≤ P.valuation E (qOf P : E) ^ c := by
    calc WithZero.exp (-(((e + 1) * c : ℕ) : ℤ)) ≤ WithZero.exp (-(e : ℤ)) ^ c := by
          rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]; push_cast; nlinarith
      _ ≤ _ := pow_le_pow_left' he c
  have hqc : P.valuation E (qOf P : E) ^ c ≤ P.valuation E (qOf P : E) := by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hvq1 d)
  have hWc : ∀ (y : ↥(GLint E n P)), lqPrinc P ((e + 1) * c) (y : Sp E n ≃ₗ[E] Sp E n) →
      ∀ i j, P.valuation E ((((toGLm E n (y : Sp E n ≃ₗ[E] Sp E n) : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) - 1) i j) ≤
        P.valuation E (qOf P : E) ^ c := fun y hy i j => le_trans (hy i j) hexp
  have hg' := qth_princ_inv P g hg
  have c1 := hWc g hg
  have c2 := hWc g⁻¹ hg'
  have q1 : QClose P (qOf P) (g : Sp E n ≃ₗ[E] Sp E n) := fun i j => le_trans (c1 i j) hqc
  have q2 : QClose P (qOf P) ((g⁻¹ : ↥(GLint E n P)) : Sp E n ≃ₗ[E] Sp E n) := fun i j => le_trans (c2 i j) hqc
  have hstab : ∀ (f : ℕ → ℤ), (∀ l, 0 ≤ f l ∧ f l ≤ c) → (g : Sp E n ≃ₗ[E] Sp E n) ∈ stabL E n (LocE.sclLat P (qOf P) n f) :=
    fun f hf x => ⟨fun hx => by
      have := twClose_c P f hf hq0 _ c2 hx
      rwa [show ((g⁻¹ : ↥(GLint E n P)) : Sp E n ≃ₗ[E] Sp E n) ((g : Sp E n ≃ₗ[E] Sp E n) x) = x from
        (g : Sp E n ≃ₗ[E] Sp E n).symm_apply_apply x] at this,
      fun hx => twClose_c P f hf hq0 _ c1 hx⟩
  have hbound : ∀ l, 0 ≤ kOneLastExponents n c l ∧ kOneLastExponents n c l ≤ c := fun l => by unfold kOneLastExponents; split_ifs <;> omega
  have hboundX : ∀ l, 0 ≤ twistedLevelExponent n c l ∧ twistedLevelExponent n c l ≤ c := fun l => by unfold twistedLevelExponent; split_ifs <;> omega
  have hS : ∀ w ∈ LocE.sclLat P (qOf P) n (twistedLevelExponent n c),
      (g : Sp E n ≃ₗ[E] Sp E n) w - w ∈ LocE.sclLat P (qOf P) n (fun _ => (c : ℤ)) := by
    intro w hw
    rw [ciMem_sclLat] at hw ⊢
    have hwl : ∀ l : Fin n, P.valuation E (w l) ≤ 1 := fun l => by
      have h1 := (qth_intAt_iff P _).1 (hw l)
      rw [map_mul, map_inv₀, map_zpow₀] at h1
      have hpow : P.valuation E (qOf P : E) ^ twistedLevelExponent n c l.1 ≤ 1 := by
        rw [show twistedLevelExponent n c l.1 = (((twistedLevelExponent n c l.1).toNat : ℕ) : ℤ) by have := (hboundX l.1).1; omega, zpow_natCast]
        exact pow_le_one' hvq1 _
      have h2 : P.valuation E (qOf P : E) ^ twistedLevelExponent n c l.1 ≠ 0 := zpow_ne_zero _ hv0
      calc P.valuation E (w l) = P.valuation E (qOf P : E) ^ twistedLevelExponent n c l.1 *
            ((P.valuation E (qOf P : E) ^ twistedLevelExponent n c l.1)⁻¹ * P.valuation E (w l)) := by
            rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
        _ ≤ 1 * 1 := mul_le_mul' hpow h1
        _ = 1 := one_mul 1
    intro i
    rw [qth_mulVec, Pi.sub_apply, Pi.add_apply, add_sub_cancel_left]
    rw [qth_intAt_iff, map_mul, map_inv₀, map_zpow₀, Matrix.mulVec, dotProduct]
    have hsum : P.valuation E (∑ l, (((toGLm E n (g : Sp E n ≃ₗ[E] Sp E n) : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) - 1) i l * w l) ≤
        P.valuation E (qOf P : E) ^ c := by
      refine Valuation.map_sum_le _ fun l _ => ?_
      rw [map_mul]
      calc _ ≤ P.valuation E (qOf P : E) ^ c * 1 := mul_le_mul' (c1 i l) (hwl l)
        _ = _ := mul_one _
    calc (P.valuation E (qOf P : E) ^ ((c : ℕ) : ℤ))⁻¹ * _ ≤ (P.valuation E (qOf P : E) ^ ((c : ℕ) : ℤ))⁻¹ * P.valuation E (qOf P : E) ^ c :=
          mul_le_mul' le_rfl hsum
      _ = 1 := by rw [zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hv0)]
  have hmem : g ∈ (kOneLevel P n r c ξ).H :=
    ⟨qth_mem_JQ P (qOf P) hq0 (n := n) (c := 0) r (g : Sp E n ≃ₗ[E] Sp E n) q1 q2, hstab _ hbound, hstab _ hboundX, hS⟩
  refine ⟨hmem, Units.ext ?_⟩
  show LocE.lamQB ξ r n ((g : Sp E n ≃ₗ[E] Sp E n) : Sp E n →ₗ[E] Sp E n) = 1
  exact twLamQB_one P hq hq0 ξ (le_refl n) _ q1
end Formalism.L2.Col
