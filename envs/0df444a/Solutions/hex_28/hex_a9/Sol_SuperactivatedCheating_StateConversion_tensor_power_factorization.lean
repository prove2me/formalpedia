-- Prove2me | solution 1 for SuperactivatedCheating.StateConversion.tensor_power_factorization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:00:08.148051+00:00
-- url     : https://prove2.me/submissions/fc9004f5-10e9-405e-9ade-5b64b99c3050

import Mathlib
import Definitions.hex_05.hex_9d.Def_SuperactivatedCheating_StateConversion_GameSC

namespace TPF

open Polynomial SuperactivatedCheating.StateConversion

noncomputable def vals {α : Type*} [Fintype α] (u : α → ℝ) : Multiset ℝ :=
  Finset.univ.val.map u

noncomputable def mprod (M N : Multiset ℝ) : Multiset ℝ :=
  M.bind (fun x => N.map (fun y => x * y))

noncomputable def mpow (M : Multiset ℝ) : ℕ → Multiset ℝ
  | 0 => {1}
  | n + 1 => mprod M (mpow M n)

noncomputable def enc (f : ℕ[X]) (t : ℝ) : Multiset ℝ :=
  f.sum (fun e c => Multiset.replicate c (t * 2 ^ e))

lemma mprod_add_left (M M' N : Multiset ℝ) : mprod (M + M') N = mprod M N + mprod M' N := by
  simp [mprod, Multiset.add_bind]

lemma mprod_add_right (M N N' : Multiset ℝ) : mprod M (N + N') = mprod M N + mprod M N' := by
  simp [mprod, Multiset.bind_add]

lemma mprod_rep (c d : ℕ) (x y : ℝ) :
    mprod (Multiset.replicate c x) (Multiset.replicate d y) =
      Multiset.replicate (c * d) (x * y) := by
  induction c with
  | zero => simp [mprod]
  | succ c ih =>
    rw [Multiset.replicate_succ, mprod, Multiset.cons_bind, ← mprod, ih, Multiset.map_replicate,
      Nat.succ_mul, Multiset.replicate_add, add_comm]

lemma enc_add (f g : ℕ[X]) (t : ℝ) : enc (f + g) t = enc f t + enc g t := by
  unfold enc
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp)
    (fun _ _ _ => Multiset.replicate_add _ _ _)

lemma enc_monomial (n c : ℕ) (t : ℝ) :
    enc (monomial n c) t = Multiset.replicate c (t * 2 ^ n) := by
  unfold enc
  rw [Polynomial.sum_monomial_index]
  simp

lemma enc_mul (f g : ℕ[X]) (t u : ℝ) : enc (f * g) (t * u) = mprod (enc f t) (enc g u) := by
  induction f using Polynomial.induction_on' with
  | add f1 f2 h1 h2 => rw [add_mul, enc_add, enc_add, h1, h2, mprod_add_left]
  | monomial n c =>
    induction g using Polynomial.induction_on' with
    | add g1 g2 h1 h2 => rw [mul_add, enc_add, enc_add, h1, h2, mprod_add_right]
    | monomial m d =>
      rw [monomial_mul_monomial, enc_monomial, enc_monomial, enc_monomial, mprod_rep]
      congr 1; rw [pow_add]; ring

lemma enc_one : enc 1 1 = {1} := by
  rw [← monomial_zero_one, enc_monomial]; simp; rfl

lemma mpow_enc (f : ℕ[X]) (t : ℝ) (n : ℕ) : mpow (enc f t) n = enc (f ^ n) (t ^ n) := by
  induction n with
  | zero => simp [mpow, enc_one]
  | succ n ih => rw [mpow, ih, pow_succ', pow_succ', enc_mul]

lemma enc_sum (f : ℕ[X]) (t : ℝ) : (enc f t).sum = t * f.eval₂ (Nat.castRingHom ℝ) 2 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [enc_add, Multiset.sum_add, hf, hg, eval₂_add]; ring
  | monomial n c => rw [enc_monomial, Multiset.sum_replicate, eval₂_monomial]; simp; ring

lemma enc_mem (f : ℕ[X]) (t : ℝ) : ∀ x ∈ enc f t, ∃ e : ℕ, x = t * 2 ^ e := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    intro x hx
    rw [enc_add, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact hf x hx
    · exact hg x hx
  | monomial n c =>
    intro x hx
    rw [enc_monomial] at hx
    exact ⟨n, Multiset.eq_of_mem_replicate hx⟩

lemma vals_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (u : β → ℝ) :
    vals u = vals (u ∘ e) := by
  unfold vals
  rw [← Multiset.map_map]
  congr 1
  have := congrArg Finset.val (Finset.univ_map_equiv_to_embedding e)
  rw [Finset.map_val] at this
  exact this.symm

lemma vals_vtensor {α β : Type*} [Fintype α] [Fintype β] (u : α → ℝ) (v : β → ℝ) :
    vals (vtensor u v) = mprod (vals u) (vals v) := by
  unfold vals mprod vtensor
  rw [← Finset.univ_product_univ, Finset.product_val, Multiset.bind_map]
  change Multiset.map _ (Multiset.product _ _) = _
  unfold Multiset.product
  rw [Multiset.map_bind]
  simp [Multiset.map_map]

lemma vals_vpow {α : Type*} [Fintype α] (p : α → ℝ) (n : ℕ) :
    vals (vpow p n) = mpow (vals p) n := by
  induction n with
  | zero => simp [vals, vpow, mpow]
  | succ n ih =>
    rw [vals_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α)), mpow, ← ih, ← vals_vtensor]
    congr 1
    funext x
    simp [vpow, vtensor, Fin.prod_univ_succ, Fin.consEquiv]

noncomputable def PP : ℕ[X] := 1 + 2*X + 3*X^2 + X^3 + X^4 + 3*X^5 + X^6
noncomputable def S2 : ℕ[X] :=
  1 + 2*X + 5*X^2 + 2*X^3 + 6*X^4 + 2*X^5 + 11*X^6 + 2*X^8 + 4*X^9 + X^10
noncomputable def S3 : ℕ[X] :=
  1 + 3*X + 9*X^2 + 10*X^3 + 18*X^4 + 12*X^5 + 35*X^6 + 18*X^7 + 36*X^8 + 5*X^9 + 33*X^10 +
    18*X^11 + 2*X^12 + 9*X^13 + 6*X^14 + X^15

lemma hP2 : PP ^ 2 = (1 + X) ^ 2 * S2 := by unfold PP S2; ring
lemma hP3 : PP ^ 3 = (1 + X) ^ 3 * S3 := by unfold PP S3; ring

lemma evS2 : S2.eval₂ (Nat.castRingHom ℝ) 2 = 4489 := by
  norm_num [S2]
lemma evS3 : S3.eval₂ (Nat.castRingHom ℝ) 2 = 300763 := by
  norm_num [S3]

lemma vals_pWit : vals pWit = enc PP (1 / 201) := by
  have : PP = monomial 0 1 + monomial 1 2 + monomial 2 3 + monomial 3 1 + monomial 4 1 +
      monomial 5 3 + monomial 6 1 := by
    simp only [← C_mul_X_pow_eq_monomial]; unfold PP; simp
  rw [this]; simp only [enc_add, enc_monomial, ← Multiset.coe_replicate, Multiset.coe_add]
  unfold vals
  rw [Fin.univ_val_map]
  congr 1
  simp [List.ofFn_succ, pWit, List.replicate]
  norm_num

lemma vals_qWit : vals qWit = enc (1 + X) (1 / 3) := by
  have : (1 + X : ℕ[X]) = monomial 0 1 + monomial 1 1 := by
    simp only [← C_mul_X_pow_eq_monomial]; simp
  rw [this]; simp only [enc_add, enc_monomial, ← Multiset.coe_replicate, Multiset.coe_add]
  unfold vals
  rw [Fin.univ_val_map]
  congr 1
  simp [List.ofFn_succ, qWit, List.replicate]
  norm_num

end TPF

open TPF Polynomial SuperactivatedCheating.StateConversion in
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    ∃ (d : ℕ) (r : Fin d → ℝ), IsProbVec r ∧
      EqUpToPerm (vpow pWit n) (vtensor (vpow qWit n) r) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, n = 2 * a + 3 * b := ⟨(n - 3 * (n % 2)) / 2, n % 2, by omega⟩
  set N := 2 * a + 3 * b with hN
  set c : ℝ := (3 : ℝ) ^ N / 201 ^ N with hc
  set M := enc (S2 ^ a * S3 ^ b) c with hM
  set L := M.toList with hL
  refine ⟨L.length, L.get, ?_, ?_⟩
  · have hvr : vals L.get = M := by
      unfold vals; rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
    refine ⟨fun i => ?_, ?_⟩
    · have hi : L.get i ∈ M := Multiset.mem_toList.1 (List.get_mem _ _)
      obtain ⟨e, he⟩ := enc_mem _ _ _ hi
      rw [he, hc]; positivity
    · rw [Finset.sum_eq_multiset_sum]
      change (vals L.get).sum = 1
      rw [hvr, hM, enc_sum, eval₂_mul, eval₂_pow, eval₂_pow, evS2, evS3, hc,
        div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity), hN,
        pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
      have h1 : ((201 : ℝ) ^ 2) ^ a = (3 ^ 2) ^ a * 4489 ^ a := by rw [← mul_pow]; norm_num
      have h2 : ((201 : ℝ) ^ 3) ^ b = (3 ^ 3) ^ b * 300763 ^ b := by rw [← mul_pow]; norm_num
      rw [h1, h2]; ring
  · have key : vals (vpow pWit N) = vals (vtensor (vpow qWit N) L.get) := by
      have hvr : vals L.get = M := by
        unfold vals; rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
      have hPN : PP ^ N = (1 + X) ^ N * (S2 ^ a * S3 ^ b) := by
        rw [hN, pow_add, pow_mul, pow_mul, hP2, hP3, mul_pow, mul_pow, pow_add, pow_mul, pow_mul]; ring
      have ht : ((1 : ℝ) / 201) ^ N = ((1 : ℝ) / 3) ^ N * c := by
        rw [hc, div_pow, div_pow, one_pow]; field_simp
      rw [vals_vpow, vals_pWit, mpow_enc, hPN, ht, enc_mul, vals_vtensor, vals_vpow, vals_qWit,
        mpow_enc, hvr]
    unfold EqUpToPerm
    change (vals (vpow pWit N)).filter (· ≠ 0) = (vals (vtensor (vpow qWit N) L.get)).filter (· ≠ 0)
    rw [key]
