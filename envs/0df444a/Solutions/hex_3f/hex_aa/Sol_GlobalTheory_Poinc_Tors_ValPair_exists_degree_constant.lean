-- Prove2me | solution 1 for GlobalTheory.Poinc.Tors.ValPair.exists_degree_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:01.307662+00:00
-- url     : https://prove2.me/submissions/7dcb61ba-ca81-467b-b66b-75220ad7e707

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_0c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumIOfFinite
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaTableAlgClosedCompleteSingleValued
import Definitions.hex_d5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAdicSumAtImageOfZeroPair
import Theorems.hex_41.hex_8b.Thm_GlobalTheory_Poinc_Tors_ValPair_sumF_conv
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2b.hex_cf.Thm_GlobalTheory_AdicSum_sumF_calculus
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.ValPair
open GlobalTheory.AdicSum
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.Poinc.Tors.ValPair
theorem _root_.solution (hI : AdmBase R I) {X : Type} [AddCommGroup X] (Rel : ℕ → (X → F) → F → Prop) (n : ℕ)
    (hn : 1 ≤ n) (hsum : ∀ k a c, 1 ≤ k → Rel k a c → ∃ r, SumF I F a r)
    (hmul : ∀ k k' a a' c c', 1 ≤ k → 1 ≤ k' → Rel k a c → Rel k' a' c' →
      ∃ a'', Rel (k + k') a'' (c * c') ∧ ∀ α, SumF I F (fun χ => a χ * a' (α - χ)) (a'' α))
    (hex : ∀ k, 4 ≤ k → ∃ a c, Rel k a c ∧ c ≠ 0)
    (hlev : ∀ m, 1 ≤ m → ∃ κ : F, κ ≠ 0 ∧ ∀ a c, Rel (n * m) a c → SumF I F a (κ * c)) :
    ∃ l : F, l ≠ 0 ∧ ∀ k a c, 1 ≤ k → Rel k a c → SumF I F a (l ^ k * c) := by
  have uniq : ∀ {a : X → F} {s s'}, SumF I F a s → SumF I F a s' → s = s' := fun h h' =>
    (sumF_calculus R I hI F _ _ (fun _ => 0) _ _).1 h h'
  have hcompl : ∀ k, ∃ k', 4 ≤ k' ∧ ∃ κ : F, κ ≠ 0 ∧ ∀ a c, Rel (k + k') a c → SumF I F a (κ * c) := fun k => by
    obtain ⟨k', e, h4⟩ : ∃ k', n * (k + 4) = k + k' ∧ 4 ≤ k' := by
      have : k + 4 ≤ n * (k + 4) := Nat.le_mul_of_pos_left _ hn
      exact ⟨n * (k + 4) - k, by omega, by omega⟩
    exact ⟨k', h4, e ▸ hlev (k + 4) (by omega)⟩
  have hne : ∀ k a c r, 1 ≤ k → Rel k a c → c ≠ 0 → SumF I F a r → r ≠ 0 := by
    intro k a c r hk ha hc hr h0
    obtain ⟨k', h4, κ, hκ, H⟩ := hcompl k
    obtain ⟨a', c', h', hc'⟩ := hex k' h4
    obtain ⟨r', hr'⟩ := hsum k' a' c' (by omega) h'
    obtain ⟨a'', h₁, h₂⟩ := hmul _ _ _ _ _ _ hk (by omega) ha h'
    have := sumF_conv hI hr hr' h₂ (H _ _ h₁)
    rw [h0, zero_mul] at this
    exact mul_ne_zero hκ (mul_ne_zero hc hc') this
  have hmu : ∀ k, 1 ≤ k → ∃ mu : F, mu ≠ 0 ∧ ∀ a c, Rel k a c → SumF I F a (mu * c) := by
    intro k hk
    obtain ⟨k', h4, κ, hκ, H⟩ := hcompl k
    obtain ⟨a', c', h', hc'⟩ := hex k' h4
    obtain ⟨r', hr'⟩ := hsum k' a' c' (by omega) h'
    have h0 := hne k' a' c' r' (by omega) h' hc' hr'
    refine ⟨κ * c' / r', div_ne_zero (mul_ne_zero hκ hc') h0, fun a c ha => ?_⟩
    obtain ⟨r, hr⟩ := hsum k a c hk ha
    obtain ⟨a'', h₁, h₂⟩ := hmul _ _ _ _ _ _ hk (by omega) ha h'
    have := sumF_conv hI hr hr' h₂ (H _ _ h₁)
    rwa [show κ * c' / r' * c = r by field_simp; linear_combination this]
  choose! mu hmu0 hmu using hmu
  have hq : ∀ k k', 1 ≤ k → 4 ≤ k' → ∀ a c, Rel k a c → SumF I F a (mu (k + k') / mu k' * c) := by
    intro k k' hk hk' a c ha
    obtain ⟨a', c', h', hc'⟩ := hex k' hk'
    obtain ⟨a'', h₁, h₂⟩ := hmul _ _ _ _ _ _ hk (by omega) ha h'
    have h0 := hmu0 k' (by omega)
    have := sumF_conv hI (hmu k hk _ _ ha) (hmu k' (by omega) _ _ h') h₂ (hmu _ (by omega) _ _ h₁)
    have e : mu (k + k') * c = mu k * c * mu k' := mul_right_cancel₀ hc' (by linear_combination this)
    rw [show mu (k + k') / mu k' * c = mu k * c by field_simp; linear_combination e]
    exact hmu k hk _ _ ha
  have hm : ∀ k k', 4 ≤ k → 4 ≤ k' → mu (k + k') = mu k * mu k' := by
    intro k k' hk hk'
    obtain ⟨a, c, h, hc⟩ := hex k hk
    have e := mul_right_cancel₀ hc (uniq (hq k k' (by omega) hk' a c h) (hmu k (by omega) a c h))
    exact (div_eq_iff (hmu0 k' (by omega))).1 e
  have h40 := hmu0 4 (by omega)
  have h50 := hmu0 5 (by omega)
  have h20 : mu 5 ^ 4 = mu 4 ^ 5 := by
    have a₁ : mu 8 = _ := hm 4 4 le_rfl le_rfl
    have a₂ : mu 16 = _ := hm 8 8 (by omega) (by omega)
    have a₃ : mu 20 = _ := hm 16 4 (by omega) le_rfl
    have b₁ : mu 10 = _ := hm 5 5 (by omega) (by omega)
    have b₂ : mu 20 = _ := hm 10 10 (by omega) (by omega)
    rw [b₁] at b₂
    rw [a₂, a₁, b₂] at a₃
    linear_combination a₃
  have hp : ∀ k, mu (k + 4) = (mu 5 / mu 4) ^ (k + 4) := by
    intro k
    induction k with
    | zero => rw [zero_add, div_pow, h20]; field_simp
    | succ k ih =>
      have a₁ : mu (k + 1 + 4 + 4) = _ := hm (k + 1 + 4) 4 (by omega) le_rfl
      have a₂ : mu (k + 1 + 4 + 4) = _ := hm (k + 4) 5 (by omega) (by omega)
      rw [show k + 1 + 4 = k + 4 + 1 from rfl, pow_succ, ← ih, mul_div_assoc', eq_div_iff h40]
      exact a₁.symm.trans a₂
  refine ⟨mu 5 / mu 4, div_ne_zero h50 h40, fun k a c hk ha => ?_⟩
  have := hq k 4 hk le_rfl a c ha
  have h4 : mu 4 = (mu 5 / mu 4) ^ 4 := hp 0
  rwa [hp k, pow_add, ← h4, mul_div_cancel_right₀ _ h40] at this
end GlobalTheory.Poinc.Tors.ValPair
