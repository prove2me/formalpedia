-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.cores_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:03:35.63839+00:00
-- url     : https://prove2.me/submissions/3ec92d69-ee29-412d-9e74-fca4087f6187

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_3f.hex_49.Thm_GlobalTheory_Glue_CorShap_nat_mem
import Theorems.hex_d1.hex_6c.Thm_GlobalTheory_Glue_CorShap_cg_refl
import Theorems.hex_4d.hex_33.Thm_GlobalTheory_Glue_CorShap_cg_trans
import Theorems.hex_5c.hex_eb.Thm_GlobalTheory_Glue_CorShap_cg_add
import Theorems.hex_dd.hex_2c.Thm_GlobalTheory_Glue_CorShap_cg_mul
import Theorems.hex_0c.hex_d9.Thm_GlobalTheory_Glue_CorShap_cg_congr
import Theorems.hex_19.hex_a1.Thm_GlobalTheory_Glue_CorShap_stab_pow
import Theorems.hex_f1.hex_70.Thm_GlobalTheory_Glue_CorShap_mem_of_inZl
import Theorems.hex_c1.hex_93.Thm_GlobalTheory_Glue_CorShap_lc_mul
import Theorems.hex_cb.hex_58.Thm_GlobalTheory_Glue_CorShap_fix_iff
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_Glue_CorShap_pows_eq
import Theorems.hex_1d.hex_42.Thm_GlobalTheory_Glue_CorShap_fix_pow
import Theorems.hex_45.hex_e9.Thm_GlobalTheory_Glue_CorShap_tt_exists
import Theorems.hex_80.hex_40.Thm_GlobalTheory_Glue_CorShap_tt_transfer
import Theorems.hex_3b.hex_5f.Thm_GlobalTheory_Glue_CorShap_abel_sum
import Theorems.hex_24.hex_c6.Thm_GlobalTheory_Glue_CorShap_shapiro
import Theorems.hex_51.hex_a2.Thm_GlobalTheory_Glue_CorShap_mem_ine_iff
import Theorems.hex_b0.hex_8c.Thm_GlobalTheory_Glue_CorShap_exists_ine_pow
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_d7.hex_f9.Thm_GlobalTheory_Glue_InZl_mem_adjoin
import Theorems.hex_45.hex_71.Thm_GlobalTheory_Glue_IsNTr_apply_eq_of_mem_adjoin
import Theorems.hex_d5.hex_38.Thm_GlobalTheory_Glue_IsNTr_isPrimitiveRoot_zt
import Theorems.hex_36.hex_98.Thm_GlobalTheory_Glue_IsNTr_zt_pow
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_94.hex_f8.Thm_GlobalTheory_NTr_normTrace_exists_unique
import Theorems.hex_a9.hex_de.Thm_GlobalTheory_NTr_zt_pow
import Theorems.hex_96.hex_80.Thm_GlobalTheory_TateInv_key
import Theorems.hex_42.hex_62.Thm_GlobalTheory_TateInv_tate_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ c : ℕ, ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (A : ValuationSubring Ω), ((p : ℕ) : Ω) ∈ A.nonunits →
  ∀ (L n m : ℕ), 1 ≤ m → m ≤ n → n ≤ L → ∀ χ : (Ω ≃ₐ[ℚ] Ω) → (ZMod (p ^ L))ˣ, (∀ s, s (zt ε p L) = zt ε p L ^ (χ s : ZMod (p ^ L)).val) →
  ∀ z : (Ω ≃ₐ[ℚ] Ω) → (ZMod (p ^ L))ˣ → ℚ → Ω, (∀ s x r, z s x r ∈ A) →
  (∀ s t, Stab A s → Stab A t → ∀ x r, CgA A p n (z (s * t) x r) (z s x r + s (z t (x * (χ s)⁻¹) r))) →
  ∀ ξ F : ℚ → Ω, (∀ r, ξ r ∈ A ∧ InZl ε p L (F r)) →
  (∀ s, Stab A s → (∀ x ∈ A, A.valuation (s x - x) < 1) → χ s = 1 → ∀ tt : ZMod (p ^ n), s (zt ε p (L + n)) = zt ε p n ^ tt.val * zt ε p (L + n) →
    ∀ r, CgA A p n (z s 1 r) (s (ξ r) - ξ r + F r * (tt.val : Ω))) →
  ∀ F' : ℚ → Ω, (∀ r, IsNT ε p L m (F r) (F' r)) →
  ∃ ξ' : ℚ → Ω, (∀ r, ξ' r ∈ A) ∧ ∀ s, Stab A s → (∀ x ∈ A, A.valuation (s x - x) < 1) → s (zt ε p m) = zt ε p m → ∀ tt : ZMod (p ^ n), IsLamG ε p n m s tt →
    ∀ r, CgA A p n ((p : Ω) ^ c * ∑ x ∈ Finset.univ.filter (fun x : (ZMod (p ^ L))ˣ => (x : ZMod (p ^ L)).val ≡ 1 [MOD p ^ m]), z s x r)
      (s (ξ' r) - ξ' r + (p : Ω) ^ c * (F' r * (tt.val : Ω))) := by
  intro p _ hp2
  obtain ⟨c, hc⟩ := GlobalTheory.TateInv.tate_inv p hp2
  refine ⟨c, ?_⟩
  intro Ω _ _ _ ε A hpA L n m hm hmn hnL χ₀ hχ₀ z hzA hcoc ξ F hξF hz1 F' hF'
  have hpp : p.Prime := Fact.out
  have hmL : m ≤ L := hmn.trans hnL
  haveI : NeZero (p ^ L) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  haveI : Fact (1 < p ^ L) := ⟨Nat.one_lt_pow (by omega) hpp.one_lt⟩
  have hζL := IsNTr.isPrimitiveRoot_zt ε p L
  let χ : (Ω ≃ₐ[ℚ] Ω) →* (ZMod (p ^ L))ˣ := MonoidHom.mk' χ₀ fun s t =>
    Units.ext (lc_mul ε p L (fun g => (χ₀ g : ZMod (p ^ L))) hχ₀ s t)
  have hχ : ∀ s, s (zt ε p L) = zt ε p L ^ (χ s : ZMod (p ^ L)).val := hχ₀
  have fixL : ∀ g, χ g = 1 → g (zt ε p L) = zt ε p L := fun g h => by
    rw [hχ, h, Units.val_one, ZMod.val_one, pow_one]
  have hcop : Nat.Coprime (1 + p ^ m) (p ^ L) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    intro h
    exact hpp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (by omega))).1 h)
  obtain ⟨g, hgI, hg⟩ := exists_ine_pow ε p A hpA L (ZMod.unitOfCoprime (1 + p ^ m) hcop)
  have hgA : Stab A g := (mem_ine_iff.1 hgI).1
  have hχg : χ g = ZMod.unitOfCoprime (1 + p ^ m) hcop :=
    Units.ext (ZMod.val_injective _ (hζL.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by rw [← hχ, hg])))
  have hgL : g (zt ε p L) = zt ε p L ^ (1 + p ^ m) := by
    rw [hg, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div (1 + p ^ m) (p ^ L), pow_add, pow_mul, hζL.pow_eq_one, one_pow, mul_one]
  obtain ⟨hord, himg⟩ := pows_eq p hp2 L m hm hmL (χ g) (by rw [hχg, ZMod.coe_unitOfCoprime]; push_cast; rfl)
  have hgm : g (zt ε p m) = zt ε p m := by
    have hz := IsNTr.zt_pow ε p m (L - m)
    rw [Nat.add_sub_cancel' hmL] at hz
    rw [← hz, map_pow, hgL, ← pow_mul, add_mul, one_mul, ← pow_add, Nat.add_sub_cancel' hmL, pow_add, hζL.pow_eq_one, mul_one]
  have hlam := fun s hs tt tt' => GlobalTheory.LamEq.lam_eq ε p hp2 L n m hm hmn hnL s hs tt tt'
  generalize hN : p ^ (L - m) = N at hord himg hlam
  have huN : χ g ^ N = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hb : (g ^ N) (zt ε p L) = zt ε p L := fixL _ (by rw [map_pow, huN])
  obtain ⟨tb, htb⟩ := tt_exists (n := n) hb
  choose H hHZ hH using fun r => hc ε L m hm hmL (F r) (F' r) (hξF r).2 (hF' r) g hgL
  have hHA : ∀ r, H r ∈ A := fun r => mem_of_inZl ε p A hpA L _ (hHZ r)
  have hF'Z : ∀ r, InZl ε p m (F' r) := fun r => by
    obtain ⟨F'', -, h1, h2⟩ := GlobalTheory.NTr.normTrace_exists_unique ε p L m hm hmL (F r) (hξF r).2
    rw [h2 _ (hF' r)]; exact h1
  have hpc : (p : Ω) ^ c ∈ A := pow_mem (nat_mem p) c
  refine ⟨fun r => (p : Ω) ^ c * (∑ k ∈ Finset.range N, ((g ^ k) (ξ r) - z (g ^ k) (χ g ^ k) r)) + H r * (tb.val : Ω),
    fun r => add_mem (mul_mem hpc (sum_mem fun k _ => sub_mem ((stab_pow hgA k _).2 (hξF r).1) (hzA _ _ _)))
      (mul_mem (hHA r) (nat_mem _)), fun s hsA hsI hsm tt htt r => ?_⟩
  obtain ⟨j, hjN, hj⟩ : ∃ j < N, χ g ^ j = χ s := by
    have h : χ s ∈ (Finset.range N).image (fun k => χ g ^ k) := by
      rw [himg, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (fix_iff ε p L m hmL s _ (hχ s)).1 hsm⟩
    simpa using h
  have ha : ((g ^ j)⁻¹ * s) (zt ε p L) = zt ε p L := fixL _ (by rw [map_mul, map_inv, map_pow, hj, inv_mul_cancel])
  obtain ⟨ta, hta⟩ := tt_exists (n := n) ha
  obtain ⟨t1, t2, t3⟩ := tt_transfer (by omega) hnL g s N j ta tb ha hb hta htb
  have hkp : ∀ k < N, (k + N - j) % N + j = if k < j then k + N else k := fun k hk => by
    split_ifs with h
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show k + N - j = (k - j) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have hx : ∀ k < N, χ g ^ k * (χ s)⁻¹ = χ g ^ ((k + N - j) % N) := fun k hk => by
    rw [mul_inv_eq_iff_eq_mul, ← hj, ← pow_add, hkp k hk]
    split_ifs
    · rw [pow_add, huN, mul_one]
    · rfl
  have key := shapiro (A := A) (l := p) (n := n) χ (fun s x => z s x r) (fun s t hs ht x => hcoc s t hs ht x r) g s hgA hsA N j hjN (ξ r)
    (fun k => F r * (((if k < j then ta + tb else ta).val : ℕ) : Ω)) hx (fun k hk => by
      have hI := mem_ine_iff.1 (mul_mem (mul_mem (inv_mem (pow_mem hgI k)) (mem_ine_iff.2 ⟨hsA, hsI⟩))
        (pow_mem hgI ((k + N - j) % N)))
      refine hz1 _ hI.1 hI.2 ?_ _ ?_ r
      · show χ _ = 1
        rw [map_mul, map_mul, map_inv, map_pow, map_pow, ← hx k hk, mul_comm (χ g ^ k), mul_assoc, mul_inv_cancel_left,
          inv_mul_cancel]
      · have h := hkp k hk
        split_ifs at h ⊢
        · exact t2 _ _ h
        · exact t1 _ _ h)
  have hsum : ∑ x ∈ Finset.univ.filter (fun x : (ZMod (p ^ L))ˣ => (x : ZMod (p ^ L)).val ≡ 1 [MOD p ^ m]), z s x r =
      ∑ k ∈ Finset.range N, z s (χ g ^ k) r := by
    rw [← himg, Finset.sum_image]
    intro a ha b hb hab
    have := (pow_inj_mod (x := χ g)).1 hab
    rwa [hord, Nat.mod_eq_of_lt (Finset.mem_range.1 ha), Nat.mod_eq_of_lt (Finset.mem_range.1 hb)] at this
  have hab := abel_sum (A := A) (l := p) (n := n) N j hjN.le ((p : Ω) ^ c * F' r)
    (mul_mem hpc (mem_of_inZl ε p A hpA m _ (hF'Z r))) (fun k => (g ^ k) (H r)) (fun k => (stab_pow hgA k _).2 (hHA r))
    (IsNTr.apply_eq_of_mem_adjoin (hHZ r).mem_adjoin (by rw [hb, pow_zero, AlgEquiv.one_apply])) ta tb
  have hjs : (g ^ j) (H r) = s (H r) :=
    IsNTr.apply_eq_of_mem_adjoin (hHZ r).mem_adjoin (by rw [hχ (g ^ j), hχ s, map_pow, hj])
  rw [← hlam s hsm tt _ htt t3, hjs, pow_zero, AlgEquiv.one_apply] at hab
  have hterm : (p : Ω) ^ c * ∑ k ∈ Finset.range N, (g ^ k) (F r * (((if k < j then ta + tb else ta).val : ℕ) : Ω)) =
      ∑ k ∈ Finset.range N, ((p : Ω) ^ c * F' r + ((g ^ (k + 1)) (H r) - (g ^ k) (H r))) *
        (((if k < j then ta + tb else ta).val : ℕ) : Ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := congrArg (g ^ k) (hH r)
    have h2 : (g ^ k) (F' r) = (1 : Ω ≃ₐ[ℚ] Ω) (F' r) :=
      IsNTr.apply_eq_of_mem_adjoin (hF'Z r).mem_adjoin (by rw [fix_pow hgm, AlgEquiv.one_apply])
    rw [map_mul, map_pow, map_natCast, map_sub, map_sub, h2, AlgEquiv.one_apply, ← AlgEquiv.mul_apply, ← pow_succ] at h1
    rw [map_mul, map_natCast, ← h1]; ring
  rw [hsum]
  have k2 := cg_mul _ hpc key
  rw [mul_add, hterm] at k2
  refine cg_congr (cg_trans k2 (cg_add (cg_refl _) hab)) rfl ?_
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring
end GlobalTheory.Glue.CorShap
