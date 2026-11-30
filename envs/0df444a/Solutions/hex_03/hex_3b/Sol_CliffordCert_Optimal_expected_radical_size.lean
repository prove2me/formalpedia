-- Prove2me | solution 1 for CliffordCert.Optimal.expected_radical_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:52:25.27741+00:00
-- url     : https://prove2.me/submissions/211dbef1-ec70-4c7a-a4ef-2e9bac97bbea

import Definitions.hex_0b.hex_91.Def_CliffordCert_Optimal_symplectic
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open CliffordCert.Optimal Module
namespace ERAux
attribute [local instance] Classical.propDecidable Classical.decEq
variable {N : ℕ}
noncomputable instance fintypeSub (N : ℕ) : Fintype (Submodule F₂ (Binary N)) := Fintype.ofFinite _
lemma skew {B : Form N} (hB : IsSymplectic B) (v w : Binary N) : B v w = B w v := by
  have h := hB.1 (v + w)
  simp only [map_add, LinearMap.add_apply, hB.1 v, hB.1 w, zero_add, add_zero] at h
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination h - (B w v) * h2
lemma card_sub (S : Submodule F₂ (Binary N)) :
    (Finset.univ.filter (fun v => v ∈ S)).card = 2 ^ finrank F₂ S := by
  have h := Module.card_eq_pow_finrank (K := F₂) (V := S)
  rw [ZMod.card] at h
  rw [← h, Fintype.card_subtype]
lemma finrank_perp {B : Form N} (hB : IsSymplectic B) (W : Submodule F₂ (Binary N)) :
    finrank F₂ (perpendicular B W) = N - finrank F₂ W := by
  have hnd : (B : LinearMap.BilinForm F₂ (Binary N)).Nondegenerate := by
    refine ⟨fun x hx => hB.2 x hx, fun y hy => hB.2 y (fun w => ?_)⟩
    rw [skew hB]; exact hy w
  have heq : perpendicular B W = LinearMap.BilinForm.orthogonal (B : LinearMap.BilinForm F₂ (Binary N)) W := by
    ext v
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    change (∀ w ∈ W, B v w = 0) ↔ _
    constructor
    · intro h n hn; rw [skew hB]; exact h n hn
    · intro h n hn; rw [skew hB]; exact h n hn
  rw [heq, LinearMap.BilinForm.finrank_orthogonal hnd, finrank_fin_fun]
lemma card_perp {B : Form N} (hB : IsSymplectic B) (W : Submodule F₂ (Binary N)) :
    (Finset.univ.filter (fun y => W ≤ LinearMap.ker (B y))).card = 2 ^ (N - finrank F₂ W) := by
  rw [← finrank_perp hB W, ← card_sub]
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h w hw; exact h hw
  · intro h w hw; exact h w hw
lemma finrank_comap_subtype (E U : Submodule F₂ (Binary N)) (h : U ≤ E) :
    finrank F₂ (U.comap E.subtype) = finrank F₂ U := by
  have h1 : (U.comap E.subtype).map E.subtype = U := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.mpr h
  conv_rhs => rw [← h1]
  exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
def cnt (E : Submodule F₂ (Binary N)) (b : ℕ) : ℕ :=
  (Finset.univ.filter (fun U : Submodule F₂ (Binary N) => U ≤ E ∧ finrank F₂ U = b)).card
lemma cnt_le (E E' : Submodule F₂ (Binary N)) (h : finrank F₂ E = finrank F₂ E') (b : ℕ) :
    cnt E b ≤ cnt E' b := by
  let e := LinearEquiv.ofFinrankEq E E' h
  let f : E →ₗ[F₂] Binary N := E'.subtype ∘ₗ e.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  apply Finset.card_le_card_of_injOn (fun U => (U.comap E.subtype).map f)
  · intro U hU
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hU ⊢
    constructor
    · rintro _ ⟨y, -, rfl⟩; exact (e y).2
    · rw [← (Submodule.equivMapOfInjective f hf _).finrank_eq, finrank_comap_subtype E U hU.1, hU.2]
  · intro U hU U' hU' hEq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hU hU'
    have h0 := Submodule.map_injective_of_injective hf hEq
    have h1 := congrArg (Submodule.map E.subtype) h0
    rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.mpr hU.1,
      inf_eq_right.mpr hU'.1] at h1
    exact h1
lemma cnt_eq (E E' : Submodule F₂ (Binary N)) (h : finrank F₂ E = finrank F₂ E') (b : ℕ) :
    cnt E b = cnt E' b := le_antisymm (cnt_le E E' h b) (cnt_le E' E h.symm b)
lemma mem_grass (k : ℕ) (W : Submodule F₂ (Binary N)) :
    W ∈ grassmannian N k ↔ finrank F₂ W = k := by
  simp [grassmannian]
def cc (B : Form N) (k : ℕ) (x y : Binary N) : ℕ :=
  ((grassmannian N k).filter (fun W => x ∈ W ∧ W ≤ LinearMap.ker (B y))).card
lemma cc_eq_cnt {B : Form N} (hB : IsSymplectic B) {k : ℕ} (hk : 1 ≤ k) (x y : Binary N)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : B y x = 0) :
    ∃ C : Submodule F₂ (Binary N), finrank F₂ C = N - 2 ∧ cc B k x y = cnt C (k - 1) := by
  set H := LinearMap.ker (B y) with hH
  have hBy : B y ≠ 0 := fun h => hy (hB.2 y (fun w => by simp [h]))
  have hrange : finrank F₂ (LinearMap.range (B y)) = 1 := by
    have h1 : finrank F₂ (LinearMap.range (B y)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range (B y)); simpa using this
    have h2 : finrank F₂ (LinearMap.range (B y)) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]; exact hBy
    omega
  have hrk := LinearMap.finrank_range_add_finrank_ker (B y)
  rw [finrank_fin_fun, ← hH] at hrk
  set X := Submodule.span F₂ {x} with hXdef
  have hX1 : finrank F₂ X = 1 := finrank_span_singleton hx
  have hXH : X ≤ H := by
    rw [Submodule.span_singleton_le_iff_mem]; exact LinearMap.mem_ker.mpr hxy
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl X
  set C := C' ⊓ H with hCdef
  have hXC : X ⊔ C = H := by rw [← sup_inf_assoc_of_le C' hXH, hC'.sup_eq_top, top_inf_eq]
  have hXC0 : X ⊓ C = ⊥ := eq_bot_iff.mpr (le_trans (inf_le_inf_left X inf_le_left) hC'.inf_eq_bot.le)
  have hCH : C ≤ H := inf_le_right
  have hdimC : finrank F₂ C = N - 2 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq X C
    rw [hXC, hXC0, finrank_bot, hX1] at this
    omega
  refine ⟨C, hdimC, ?_⟩
  have hsup : ∀ W : Submodule F₂ (Binary N), x ∈ W → W ≤ H → W ⊓ C ⊔ X = W := by
    intro W hxW hWH
    have hxW' : X ≤ W := (Submodule.span_singleton_le_iff_mem _ _).mpr hxW
    rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le C hxW', hXC, inf_eq_right.mpr hWH]
  unfold cc cnt
  apply Finset.card_nbij' (fun W => W ⊓ C) (fun U => U ⊔ X)
  · intro W hW
    simp only [Finset.coe_filter, mem_grass, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hW ⊢
    refine ⟨inf_le_right, ?_⟩
    have hinf : W ⊓ C ⊓ X = ⊥ :=
      eq_bot_iff.mpr (le_trans (inf_le_inf_right X inf_le_right) (by rw [inf_comm, hXC0]))
    have := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ C) X
    rw [hsup W hW.2.1 hW.2.2, hinf, finrank_bot, hX1, hW.1] at this
    omega
  · intro U hU
    simp only [Finset.coe_filter, mem_grass, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hU ⊢
    have hinf : U ⊓ X = ⊥ :=
      eq_bot_iff.mpr (le_trans (inf_le_inf_right X hU.1) (by rw [inf_comm, hXC0]))
    refine ⟨?_, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x),
      sup_le (hU.1.trans hCH) hXH⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq U X
    rw [hinf, finrank_bot, hX1, hU.2] at this
    omega
  · intro W hW
    simp only [Finset.coe_filter, mem_grass, Set.mem_setOf_eq] at hW
    exact hsup W hW.2.1 hW.2.2
  · intro U hU
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hU
    show (U ⊔ X) ⊓ C = U
    rw [sup_inf_assoc_of_le X hU.1, hXC0, sup_bot_eq]
lemma cc_const {B : Form N} (hB : IsSymplectic B) {k : ℕ} (hk : 1 ≤ k) (x y x' y' : Binary N)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : B y x = 0)
    (hx' : x' ≠ 0) (hy' : y' ≠ 0) (hxy' : B y' x' = 0) : cc B k x y = cc B k x' y' := by
  obtain ⟨C, hC, h1⟩ := cc_eq_cnt hB hk x y hx hy hxy
  obtain ⟨C', hC', h2⟩ := cc_eq_cnt hB hk x' y' hx' hy' hxy'
  rw [h1, h2]; exact cnt_eq C C' (by rw [hC, hC']) _
lemma card_nz_perp {B : Form N} (hB : IsSymplectic B) (W : Submodule F₂ (Binary N)) :
    (Finset.univ.filter (fun y => y ≠ 0 ∧ W ≤ LinearMap.ker (B y))).card =
      2 ^ (N - finrank F₂ W) - 1 := by
  rw [← card_perp hB W]
  have : (Finset.univ.filter (fun y => y ≠ 0 ∧ W ≤ LinearMap.ker (B y))) =
      (Finset.univ.filter (fun y => W ≤ LinearMap.ker (B y))).erase 0 := by
    ext y; simp [and_comm]
  rw [this, Finset.card_erase_of_mem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro w _; simp
lemma card_nz_mem (W : Submodule F₂ (Binary N)) :
    (Finset.univ.filter (fun x => x ∈ W ∧ x ≠ 0)).card = 2 ^ finrank F₂ W - 1 := by
  rw [← card_sub W]
  have : (Finset.univ.filter (fun x => x ∈ W ∧ x ≠ 0)) =
      (Finset.univ.filter (fun x => x ∈ W)).erase 0 := by
    ext y; simp [and_comm]
  rw [this, Finset.card_erase_of_mem]
  simp
lemma flag_sum {B : Form N} (hB : IsSymplectic B) (k : ℕ) :
    ∑ x : Binary N, ∑ y : Binary N, (if (x ≠ 0 ∧ y ≠ 0 ∧ B y x = 0) then cc B k x y else 0) =
      ∑ W ∈ grassmannian N k, (2 ^ k - 1) * (2 ^ (N - k) - 1) := by
  have step1 : ∀ x y : Binary N, (if (x ≠ 0 ∧ y ≠ 0 ∧ B y x = 0) then cc B k x y else 0) =
      ∑ W ∈ grassmannian N k, (if (x ∈ W ∧ x ≠ 0) ∧ (y ≠ 0 ∧ W ≤ LinearMap.ker (B y))
        then 1 else 0) := by
    intro x y
    unfold cc
    rw [Finset.card_filter]
    by_cases hp : x ≠ 0 ∧ y ≠ 0 ∧ B y x = 0
    · rw [if_pos hp]
      apply Finset.sum_congr rfl
      intro W _
      by_cases hq : x ∈ W ∧ W ≤ LinearMap.ker (B y)
      · rw [if_pos hq, if_pos ⟨⟨hq.1, hp.1⟩, hp.2.1, hq.2⟩]
      · rw [if_neg hq, if_neg (fun h => hq ⟨h.1.1, h.2.2⟩)]
    · rw [if_neg hp]
      symm
      apply Finset.sum_eq_zero
      intro W _
      rw [if_neg]
      intro h
      exact hp ⟨h.1.2, h.2.1, LinearMap.mem_ker.mp (h.2.2 h.1.1)⟩
  simp_rw [step1]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro W hW
  rw [mem_grass] at hW
  have step2 : ∀ x y : Binary N, (if (x ∈ W ∧ x ≠ 0) ∧ (y ≠ 0 ∧ W ≤ LinearMap.ker (B y))
        then 1 else 0) = (if (x ∈ W ∧ x ≠ 0) then 1 else 0) *
          (if (y ≠ 0 ∧ W ≤ LinearMap.ker (B y)) then 1 else 0) := by
    intro x y
    by_cases h1 : x ∈ W ∧ x ≠ 0
    · by_cases h2 : y ≠ 0 ∧ W ≤ LinearMap.ker (B y)
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, mul_one]
      · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
  simp_rw [step2]
  rw [← Finset.sum_mul_sum, ← Finset.card_filter, ← Finset.card_filter, card_nz_mem,
    card_nz_perp hB, hW]
end ERAux
open ERAux in
theorem solution {N : ℕ} (B : Form N) (hB : IsSymplectic B)
    (hN : 2 ≤ N) (k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    (grassmannian N k).Nonempty ∧
    expectedRadical B k = 1 + (((2 : ℝ)^k - 1) * ((2 : ℝ)^(N-k) - 1)) /
      ((2 : ℝ)^(N-1) - 1) ∧ expectedRadical B k < 3 := by
  classical
  have hne : (grassmannian N k).Nonempty := by
    let f : Fin k → Binary N := fun i => Pi.single (Fin.castLE hkN i) 1
    have hli0 := (Pi.basisFun F₂ (Fin N)).linearIndependent.comp (Fin.castLE hkN)
      (Fin.castLE_injective hkN)
    have hli : LinearIndependent F₂ f := by
      convert hli0 using 1
      funext i; simp [f, Pi.basisFun_apply]
    refine ⟨Submodule.span F₂ (Set.range f), ?_⟩
    rw [mem_grass, finrank_span_eq_card hli, Fintype.card_fin]
  have hrad : ∀ W : Submodule F₂ (Binary N), Nat.card (radical B W) =
      (Finset.univ.filter fun v => v ∈ W ∧ W ≤ LinearMap.ker (B v)).card := by
    intro W
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change v ∈ W ∧ (∀ w ∈ W, B v w = 0) ↔ _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun w hw => h2 w hw⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun w hw => h2 hw⟩
  have hS : (∑ W ∈ grassmannian N k, Nat.card (radical B W)) = ∑ v : Binary N, cc B k v v := by
    simp_rw [hrad, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    unfold cc; rw [Finset.card_filter]
  have hN0 : 0 < N := by omega
  set v0 : Binary N := Pi.single ⟨0, hN0⟩ 1 with hv0
  have hv0ne : v0 ≠ 0 := by
    intro h; have := congrFun h ⟨0, hN0⟩; simp [hv0] at this
  have hv0v0 : B v0 v0 = 0 := hB.1 v0
  set c0 := cc B k v0 v0 with hc0
  have hcc0 : cc B k 0 0 = (grassmannian N k).card := by
    unfold cc; congr 1; apply Finset.filter_true_of_mem; intro W _
    exact ⟨W.zero_mem, by simp⟩
  have hcardV : Fintype.card (Binary N) = 2 ^ N := by simp [Fintype.card_fun]
  have hsumv : ∑ v : Binary N, cc B k v v = (grassmannian N k).card + (2^N - 1) * c0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Binary N)), hcc0]
    congr 1
    have hc : ∀ v ∈ (Finset.univ : Finset (Binary N)).erase 0, cc B k v v = c0 := by
      intro v hv
      exact cc_const hB hk v v v0 v0 (Finset.ne_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
        (hB.1 v) hv0ne hv0ne hv0v0
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, smul_eq_mul, hcardV]
  have hflag : c0 * ((2^N - 1) * (2^(N-1) - 1)) =
      (grassmannian N k).card * ((2^k - 1) * (2^(N-k) - 1)) := by
    have h := flag_sum hB k
    rw [Finset.sum_const, smul_eq_mul] at h
    rw [← h]
    have hpt : ∀ x y : Binary N, (if (x ≠ 0 ∧ y ≠ 0 ∧ B y x = 0) then cc B k x y else 0) =
        c0 * (if (x ≠ 0 ∧ y ≠ 0 ∧ B y x = 0) then 1 else 0) := by
      intro x y; split_ifs with hp
      · rw [mul_one]; exact cc_const hB hk x y v0 v0 hp.1 hp.2.1 hp.2.2 hv0ne hv0ne hv0v0
      · rw [mul_zero]
    simp_rw [hpt, ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Binary N))]
    simp only [ne_eq, not_true_eq_false, false_and, if_false, Finset.sum_const_zero, zero_add]
    have hc : ∀ x ∈ (Finset.univ : Finset (Binary N)).erase 0,
        (∑ y : Binary N, if (¬ x = 0 ∧ ¬ y = 0 ∧ B y x = 0) then 1 else 0) = 2^(N-1) - 1 := by
      intro x hx
      have hx0 := Finset.ne_of_mem_erase hx
      rw [← Finset.card_filter]
      have := card_nz_perp hB (Submodule.span F₂ {x})
      rw [finrank_span_singleton hx0] at this
      rw [← this]; congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      tauto
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, smul_eq_mul, hcardV]
  refine ⟨hne, ?_⟩
  set g : ℝ := ((grassmannian N k).card : ℝ) with hg
  have hG : (0 : ℝ) < g := by rw [hg]; exact_mod_cast hne.card_pos
  have e1 : (((2^N - 1 : ℕ)) : ℝ) = (2:ℝ)^N - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have e2 : (((2^(N-1) - 1 : ℕ)) : ℝ) = (2:ℝ)^(N-1) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have e3 : (((2^k - 1 : ℕ)) : ℝ) = (2:ℝ)^k - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have e4 : (((2^(N-k) - 1 : ℕ)) : ℝ) = (2:ℝ)^(N-k) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have hflagR : (c0 : ℝ) * (((2:ℝ)^N - 1) * ((2:ℝ)^(N-1) - 1)) =
      g * (((2:ℝ)^k - 1) * ((2:ℝ)^(N-k) - 1)) := by
    have := congrArg (Nat.cast (R := ℝ)) hflag
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, e1, e2, e3, e4] at this
    exact this
  have hER : expectedRadical B k = (g + ((2:ℝ)^N - 1) * c0) / g := by
    unfold expectedRadical
    rw [show (∑ W ∈ grassmannian N k, (Nat.card (radical B W) : ℝ)) =
        ((∑ W ∈ grassmannian N k, Nat.card (radical B W) : ℕ) : ℝ) by push_cast; rfl, hS, hsumv]
    rw [Nat.cast_add, Nat.cast_mul, e1]
  have hb2 : (2:ℝ) ≤ (2:ℝ)^(N-1) := by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^(N-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (0:ℝ) < (2:ℝ)^(N-1) - 1 := by linarith
  have hEq : expectedRadical B k = 1 + (((2 : ℝ)^k - 1) * ((2 : ℝ)^(N-k) - 1)) /
      ((2 : ℝ)^(N-1) - 1) := by
    rw [hER]
    field_simp
    linear_combination hflagR
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hxy : (2:ℝ)^k * 2^(N-k) = 2^N := by rw [← pow_add]; congr 1; omega
  have h2N : (2:ℝ)^N = 2 * 2^(N-1) := by rw [← pow_succ']; congr 1; omega
  have hx2 : (2:ℝ) ≤ 2^k := by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  have hy1 : (1:ℝ) ≤ 2^(N-k) := one_le_pow₀ (by norm_num)
  have hsum : (3:ℝ) < 2^k + 2^(N-k) := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      have : (2:ℝ) ≤ 2^(N-k) := by
        calc (2:ℝ) = 2^1 := by norm_num
          _ ≤ 2^(N-k) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have : (4:ℝ) ≤ 2^k := by
        calc (4:ℝ) = 2^2 := by norm_num
          _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk2
      linarith
  have : ((2 : ℝ)^k - 1) * ((2 : ℝ)^(N-k) - 1) / ((2 : ℝ)^(N-1) - 1) < 2 := by
    rw [div_lt_iff₀ hb]
    nlinarith
  linarith
