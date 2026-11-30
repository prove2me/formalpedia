-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.card_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:47:57.860519+00:00
-- url     : https://prove2.me/submissions/b8ddd340-25ee-4c62-a5c3-6722046f409b

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows
open QEC.Coding MetricSelfDualCompletion.Completion.Host.AG
namespace CardFibreProof
theorem card_F256 : Fintype.card F256 = 256 := by
  have hf : QEC.Coding.f256Modulus ≠ 0 := QEC.Coding.f256Modulus_monic.ne_zero
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F256)
  have h2 : Module.finrank (ZMod 2) F256 = 8 := by
    rw [(AdjoinRoot.powerBasis hf).finrank, AdjoinRoot.powerBasis_dim, QEC.Coding.f256Modulus_natDegree]
  rw [h1, h2, ZMod.card]; norm_num
instance charP2 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2
theorem pow256 (x : F256) : x ^ 256 = x := by
  have := FiniteField.pow_card x; rwa [card_F256] at this
theorem frob16_add (a b : F256) : (a + b) ^ 16 = a ^ 16 + b ^ 16 := by
  have := add_pow_char_pow (R := F256) (p := 2) a b (n := 4); norm_num at this; exact this
noncomputable def T : F256 →+ F256 where
  toFun y := y ^ 16 + y
  map_zero' := by simp
  map_add' a b := by rw [frob16_add]; ring
theorem T_apply (y : F256) : T y = y ^ 16 + y := rfl
theorem neg_eq (a : F256) : -a = a := CharTwo.neg_eq a
theorem T_eq_zero_iff (y : F256) : T y = 0 ↔ y ^ 16 = y := by
  rw [T_apply, add_eq_zero_iff_eq_neg, neg_eq]
theorem T_pow16 (y : F256) : (T y) ^ 16 = T y := by
  rw [T_apply, frob16_add, ← pow_mul, pow256]; ring
theorem card_S_le : (Finset.univ.filter (fun c : F256 => c ^ 16 = c)).card ≤ 16 := by
  classical
  have hp : (Polynomial.X ^ 16 - Polynomial.X : Polynomial F256) ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] at this <;> simp at this ⊢
  have hdeg : (Polynomial.X ^ 16 - Polynomial.X : Polynomial F256).natDegree = 16 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  calc (Finset.univ.filter (fun c : F256 => c ^ 16 = c)).card
      ≤ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F256).roots.toFinset.card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [Multiset.mem_toFinset, Polynomial.mem_roots hp, hc]
    _ ≤ (Polynomial.X ^ 16 - Polynomial.X : Polynomial F256).roots.card :=
        Multiset.toFinset_card_le _
    _ ≤ 16 := (Polynomial.card_roots' _).trans hdeg.le
theorem card_fiber (c : F256) (hc : c ^ 16 = c) :
    Fintype.card {y : F256 // y ^ 16 + y = c} = 16 := by
  classical
  set S := Finset.univ.filter (fun c : F256 => c ^ 16 = c)
  have hker : ∀ y, T y = 0 ↔ y ∈ S := by
    intro y; simp [S, T_eq_zero_iff]
  have hfib : ∀ y0 : F256, (Finset.univ.filter (fun y => T y = T y0)).card = S.card := by
    intro y0
    apply Finset.card_bij (fun y _ => y - y0)
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [← hker, map_sub, hy, sub_self]
    · intro a _ b _ hab; simpa using hab
    · intro z hz
      refine ⟨z + y0, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_add, (hker z).2 hz, zero_add]
  have himS : Finset.univ.image T ⊆ S := by
    intro c hc'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc'
    obtain ⟨y, rfl⟩ := hc'
    simp [S, T_pow16]
  have hsum : (Finset.univ : Finset F256).card = (Finset.univ.image T).card * S.card := by
    rw [Finset.card_eq_sum_card_image T Finset.univ]
    rw [Finset.sum_const_nat]
    intro c hc'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc'
    obtain ⟨y0, rfl⟩ := hc'
    rw [← hfib y0]
  rw [Finset.card_univ, card_F256] at hsum
  have hle := Finset.card_le_card himS
  have hS16 : S.card ≤ 16 := card_S_le
  have hSeq : S.card = 16 := by
    by_contra hne
    have : S.card ≤ 15 := by omega
    have : (Finset.univ.image T).card * S.card ≤ 15 * 15 :=
      Nat.mul_le_mul (le_trans hle this) this
    omega
  have himeq : Finset.univ.image T = S := by
    apply Finset.eq_of_subset_of_card_le himS
    rw [hSeq]; nlinarith [hsum, hSeq]
  have hcS : c ∈ Finset.univ.image T := by rw [himeq]; simp [S, hc]
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hcS
  obtain ⟨y0, rfl⟩ := hcS
  have hf := hfib y0
  rw [hSeq] at hf
  rw [Fintype.card_subtype]
  refine Eq.trans ?_ hf
  exact Finset.card_bij (fun y _ => y)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hy).2; simpa [T_apply] using this⟩)
    (by intros; assumption)
    (fun y hy => ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hy).2; simpa [T_apply] using this⟩, rfl⟩)
theorem phi_good (p : F256) (hp : p ^ 16 + p ≠ 0) :
    (p ^ 16 / (p ^ 15 + 1)) ^ 16 = p ^ 16 / (p ^ 15 + 1) ∧ p ^ 16 / (p ^ 15 + 1) ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hd : p ^ 15 + 1 ≠ 0 := by
    intro h0
    apply hp
    have h1 : p ^ 15 = 1 := by
      have := eq_neg_of_add_eq_zero_left h0; rw [neg_eq] at this; exact this
    have : p ^ 16 = p := by rw [pow_succ, h1, one_mul]
    rw [this, CharTwo.add_self_eq_zero]
  constructor
  · rw [div_pow, ← pow_mul, frob16_add, ← pow_mul, one_pow]
    have h256 : p ^ (16 * 16) = p := pow256 p
    have hd2 : p ^ (15 * 16) + 1 ≠ 0 := by
      have : p ^ (15 * 16) + 1 = (p ^ 15 + 1) ^ 16 := by rw [frob16_add, ← pow_mul, one_pow]
      rw [this]; exact pow_ne_zero _ hd
    rw [h256, div_eq_div_iff hd2 hd]
    have e1 : p * (p ^ 15 + 1) = p ^ 16 + p := by ring
    have e2 : p ^ 16 * (p ^ (15 * 16) + 1) = p ^ (16 * 16) + p ^ 16 := by ring
    rw [e1, e2, h256]; ring
  · exact div_ne_zero (pow_ne_zero _ hp0) hd
theorem good_coord (h : ℕ) (p : Fin (h + 1) → F256) (hp : IsGoodPt h p) :
    ∀ i : Fin (h + 1), p i ^ 16 + p i ≠ 0 := by
  intro i
  induction i using Fin.induction with
  | zero => exact hp.1
  | succ i ih =>
    rw [hp.2 i]; exact (phi_good _ ih).2
theorem isGood_succ_iff (h : ℕ) (q : Fin (h + 2) → F256) :
    IsGoodPt (h + 1) q ↔ IsGoodPt h (Fin.init q) ∧
      q (Fin.last (h + 1)) ^ 16 + q (Fin.last (h + 1)) =
        Fin.init q (Fin.last h) ^ 16 / (Fin.init q (Fin.last h) ^ 15 + 1) := by
  constructor
  · rintro ⟨h0, hs⟩
    refine ⟨⟨by simpa [Fin.init] using h0, fun i => ?_⟩, ?_⟩
    · have := hs i.castSucc
      simpa [Fin.init] using this
    · have := hs (Fin.last h)
      simpa [Fin.init] using this
  · rintro ⟨⟨h0, hs⟩, hl⟩
    refine ⟨by simpa [Fin.init] using h0, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [Fin.init] using hl
    | cast j =>
      have := hs j
      simpa [Fin.init] using this
def ptSuccEquiv (h : ℕ) :
    Pt (h + 1) ≃ Σ p : Pt h, {y : F256 // y ^ 16 + y = p.1 (Fin.last h) ^ 16 / (p.1 (Fin.last h) ^ 15 + 1)} where
  toFun q := ⟨⟨Fin.init q.1, ((isGood_succ_iff h q.1).1 q.2).1⟩,
    ⟨q.1 (Fin.last (h + 1)), ((isGood_succ_iff h q.1).1 q.2).2⟩⟩
  invFun x := ⟨Fin.snoc x.1.1 x.2.1, by
    rw [isGood_succ_iff]
    refine ⟨by simpa using x.1.2, ?_⟩
    simpa using x.2.2⟩
  left_inv q := by
    apply Subtype.ext; simp
  right_inv x := by
    rcases x with ⟨⟨p, hp⟩, ⟨y, hy⟩⟩
    refine Sigma.ext (Subtype.ext (show Fin.init (Fin.snoc p y : Fin (h + 2) → F256) = p from Fin.init_snoc _ _)) ?_
    refine (Subtype.heq_iff_coe_eq ?_).2 ?_
    · intro z; simp only [Fin.init_snoc]
    · simp
theorem fibre_sum (β : F256) (hβ : β ^ 16 + β ≠ 0) : ∀ h : ℕ,
    (∑ P : Pt h, if P.1 0 = β then (1 : ℕ) else 0) = 16 ^ h := by
  intro h
  induction h with
  | zero =>
    let P0 : Pt 0 := ⟨fun _ => β, ⟨hβ, fun i => i.elim0⟩⟩
    rw [Fintype.sum_eq_single P0]
    · simp [P0]
    · intro P hP
      rw [if_neg]
      intro h0; apply hP
      apply Subtype.ext; funext i; fin_cases i; exact h0
  | succ h ih =>
    rw [← Equiv.sum_comp (ptSuccEquiv h).symm, Fintype.sum_sigma]
    have hin : ∀ (p : Pt h) (y : {y : F256 // y ^ 16 + y =
        p.1 (Fin.last h) ^ 16 / (p.1 (Fin.last h) ^ 15 + 1)}),
        (((ptSuccEquiv h).symm ⟨p, y⟩).1 0 = β) ↔ p.1 0 = β := by
      intro p y
      show (Fin.snoc p.1 y.1 : Fin (h + 2) → F256) 0 = β ↔ _
      simp [Fin.snoc]
    simp_rw [hin]
    have : ∀ p : Pt h, (∑ y : {y : F256 // y ^ 16 + y =
        p.1 (Fin.last h) ^ 16 / (p.1 (Fin.last h) ^ 15 + 1)},
        (if p.1 0 = β then (1 : ℕ) else 0)) = 16 * (if p.1 0 = β then 1 else 0) := by
      intro p
      rw [Finset.sum_const, Finset.card_univ, card_fiber _ (phi_good _ (good_coord h p.1 p.2 (Fin.last h))).1,
        smul_eq_mul]
    simp_rw [this, ← Finset.mul_sum, ih]
    ring
end CardFibreProof
open Classical in
theorem solution (h : ℕ) (β : F256) (hβ : β ^ 16 + β ≠ 0) :
    Fintype.card {P : Pt h // P.1 0 = β} = 16 ^ h := by
  rw [Fintype.card_subtype, Finset.card_filter]
  convert CardFibreProof.fibre_sum β hβ h
