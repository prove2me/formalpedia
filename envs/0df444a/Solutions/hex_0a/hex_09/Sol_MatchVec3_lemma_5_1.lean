-- Prove2me | solution 1 for MatchVec3.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:38:23.133846+00:00
-- url     : https://prove2.me/submissions/f65762b6-0c9c-41ce-bbc5-aede1f82d607

import Mathlib
import Definitions.hex_2e.hex_7c.Def_MatchVec3_IsMVFamily
import Definitions.hex_3c.hex_e4.Def_MatchVec3_ResidueStructure
import Definitions.hex_e2.hex_b6.Def_MatchVec3_OffDiagIn
import Definitions.hex_7b.hex_d9.Def_MatchVec3_fiberMax

set_option autoImplicit false

namespace MatchVec3


lemma image_mul_card_ge {p a : ℕ} (hp : p.Prime) (γ : ZMod (p ^ a)) (hγ : γ ≠ 0) :
    haveI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
    p ≤ (Finset.univ.image fun x : ZMod (p ^ a) => γ * x).card := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set f : ZMod (p ^ a) →+ ZMod (p ^ a) := AddMonoidHom.mulLeft γ
  have h1 : Nat.card f.range ∣ Nat.card (ZMod (p ^ a)) := AddSubgroup.card_addSubgroup_dvd_card _
  rw [Nat.card_zmod] at h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h1
  have h2 : Nat.card f.range = (Finset.univ.image fun x : ZMod (p ^ a) => γ * x).card := by
    classical
    rw [← SetLike.coe_sort_coe, Nat.card_eq_card_toFinset]
    congr 1
    ext y
    rw [Set.mem_toFinset, Finset.mem_image]
    simp [f]
  have h3 : 1 < (Finset.univ.image fun x : ZMod (p ^ a) => γ * x).card := by
    rw [Finset.one_lt_card]
    exact ⟨0, Finset.mem_image.mpr ⟨0, by simp, by simp⟩, γ, Finset.mem_image.mpr ⟨1, by simp, by simp⟩, fun h => hγ h.symm⟩
  rw [← h2, hk] at h3 ⊢
  have hk0 : k ≠ 0 := by rintro rfl; simp at h3
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hk0)

theorem lemma_2_2' {p a n T : ℕ} (hp : p.Prime) (γ : ZMod (p ^ a)) (hγ : γ ≠ 0)
    (U V : Fin T → Fin n → ZMod (p ^ a)) (hfam : IsMVFamily U V)
    (hoff : ∀ i j, i ≠ j → U i ⬝ᵥ V j = γ) :
    T ≤ a * n + 1 := by
  haveI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases T with _ | T'
  · omega
  set w : Fin T' → Fin n → ZMod (p ^ a) := fun i => U i.succ - U 0 with hw
  have hwv : ∀ i j : Fin T', w i ⬝ᵥ V j.succ = if i = j then -γ else 0 := by
    intro i j
    rw [hw]
    simp only [sub_dotProduct]
    rw [hoff 0 j.succ (Fin.succ_ne_zero j).symm]
    by_cases hij : i = j
    · subst hij; rw [hfam.1, if_pos rfl]; ring
    · rw [hoff _ _ (fun h => hij (Fin.succ_injective _ h)), if_neg hij, sub_self]
  let L : (Fin T' → ZMod (p ^ a)) → (Fin n → ZMod (p ^ a)) := fun c => ∑ i, c i • w i
  let G : (Fin n → ZMod (p ^ a)) → (Fin T' → ZMod (p ^ a)) := fun x j => -(x ⬝ᵥ V j.succ)
  let Φ : (Fin T' → ZMod (p ^ a)) → (Fin T' → ZMod (p ^ a)) := fun c j => γ * c j
  have hΦ : ∀ c, Φ c = G (L c) := by
    intro c
    funext j
    simp only [Φ, G, L, sum_dotProduct, smul_dotProduct, hwv, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hS := image_mul_card_ge hp γ hγ
  set S := Finset.univ.image fun x : ZMod (p ^ a) => γ * x
  have himg : Finset.univ.image Φ = Fintype.piFinset fun _ => S := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fintype.mem_piFinset, S]
    constructor
    · rintro ⟨c, rfl⟩ j
      exact ⟨c j, rfl⟩
    · intro h
      choose c hc using h
      exact ⟨c, funext hc⟩
  have hcard1 : (Finset.univ.image Φ).card = S.card ^ T' := by
    rw [himg, Fintype.card_piFinset]; simp
  have hcard2 : (Finset.univ.image Φ).card ≤ (p ^ a) ^ n := by
    have e1 : Finset.univ.image Φ ⊆ (Finset.univ.image L).image G := by
      intro f hf
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf ⊢
      obtain ⟨c, rfl⟩ := hf
      exact ⟨L c, ⟨c, rfl⟩, (hΦ c).symm⟩
    calc (Finset.univ.image Φ).card ≤ ((Finset.univ.image L).image G).card := Finset.card_le_card e1
      _ ≤ (Finset.univ.image L).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin n → ZMod (p ^ a))).card := Finset.card_le_univ _
      _ = (p ^ a) ^ n := by simp
  have h3 : p ^ T' ≤ p ^ (a * n) := by
    calc p ^ T' ≤ S.card ^ T' := Nat.pow_le_pow_left hS _
      _ ≤ (p ^ a) ^ n := hcard1 ▸ hcard2
      _ = p ^ (a * n) := (pow_mul p a n).symm
  have := (Nat.pow_le_pow_iff_right hp.one_lt).mp h3
  omega




lemma count_cong {m ℓ e : ℕ} [NeZero m] (hℓ : ℓ.Prime) (he : 1 ≤ e) (hdvd : ℓ ^ e ∣ m)
    (x y : ZMod m) (hx1 : ℓ ^ (e - 1) ∣ x.val) (hx2 : ¬ ℓ ^ e ∣ x.val) (hy : ℓ ^ e ∣ y.val)
    (c1 d1 c2 d2 : ℕ) (h : (c1 : ZMod m) * x + d1 * y = c2 * x + d2 * y) :
    (ℓ : ℤ) ∣ (c2 : ℤ) - c1 := by
  have h' := congrArg (ZMod.castHom hdvd (ZMod (ℓ ^ e))) h
  simp only [map_add, map_mul, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val] at h'
  have hy0 : ((y.val : ℕ) : ZMod (ℓ ^ e)) = 0 := (CharP.cast_eq_zero_iff (ZMod (ℓ ^ e)) (ℓ ^ e) _).mpr hy
  rw [hy0, mul_zero, add_zero, mul_zero, add_zero] at h'
  have h2 : (((c1 * x.val : ℕ) : ℤ) : ZMod (ℓ ^ e)) = (((c2 * x.val : ℕ) : ℤ) : ZMod (ℓ ^ e)) := by
    push_cast; exact h'
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
  obtain ⟨r, hr⟩ := hx1
  have hr' : ¬ ℓ ∣ r := by
    rintro ⟨s, rfl⟩
    apply hx2
    rw [hr, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
    exact dvd_mul_right _ _
  have h3 : ((ℓ : ℤ) ^ (e - 1)) * (ℓ : ℤ) ∣ ((ℓ : ℤ) ^ (e - 1)) * (((c2 : ℤ) - c1) * r) := by
    have : (ℓ : ℤ) ^ (e - 1) * ℓ = ((ℓ ^ e : ℕ) : ℤ) := by
      push_cast; rw [← pow_succ, Nat.sub_add_cancel he]
    rw [this]
    have e2 : ((c2 * x.val : ℕ) : ℤ) - ((c1 * x.val : ℕ) : ℤ) = (ℓ : ℤ) ^ (e - 1) * (((c2 : ℤ) - c1) * r) := by
      rw [hr]; push_cast; ring
    rw [← e2]; exact h2
  have hpos : (ℓ : ℤ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h4 := (mul_dvd_mul_iff_left hpos).mp h3
  rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h4 with h5 | h5
  · exact h5
  · exact absurd (Int.natCast_dvd_natCast.mp h5) hr'

/-- Sum of a `{α, β}`-valued family as a count combination. -/
lemma sum_two_values {m K : ℕ} (α β : ZMod m) (S : Finset (Fin K)) (f : Fin K → ZMod m)
    (hf : ∀ k ∈ S, f k = α ∨ f k = β) :
    ∑ k ∈ S, f k = ((S.filter fun k => f k = α).card : ZMod m) * α +
      ((S.filter fun k => f k ≠ α).card : ZMod m) * β := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => f k = α)]
  congr 1
  · rw [Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2), Finset.sum_const, nsmul_eq_mul]
  · rw [Finset.sum_congr rfl (fun k hk => ((hf k (Finset.mem_filter.mp hk).1).resolve_left
      (Finset.mem_filter.mp hk).2)), Finset.sum_const, nsmul_eq_mul]

lemma alpha_ne_beta {m p q a b : ℕ} {α β : ZMod m} (hstr : ResidueStructure m p q a b α β) :
    α ≠ β := by
  intro h
  apply hstr.α_not_dvd
  rw [h]
  exact (Dvd.intro_left _ rfl).trans hstr.β_dvd

lemma core {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β)
    (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β)
    (A B : Finset (Fin K)) (hA : A.card = q) (hB : B.card = q)
    (hsum : ∑ i ∈ A, U i = ∑ j ∈ B, U j) (i : Fin K) (hiA : i ∈ A) (hiB : i ∉ B) :
    (∀ j ∈ B, U j ⬝ᵥ V i = α) ∧ (∀ k ∈ A, k ≠ i → U k ⬝ᵥ V i = β) := by
  classical
  have hm0 : m ≠ 0 := by
    rw [hstr.m_eq]; exact mul_ne_zero (pow_ne_zero _ hstr.p_prime.ne_zero)
      (pow_ne_zero _ hstr.q_prime.ne_zero)
  haveI : NeZero m := ⟨hm0⟩
  have hαβ := alpha_ne_beta hstr
  set f : Fin K → ZMod m := fun k => U k ⬝ᵥ V i with hf
  have hval : ∀ k, k ≠ i → f k = α ∨ f k = β := fun k hk => hoff k i hk
  have hL : (∑ k ∈ A, U k) ⬝ᵥ V i = ∑ k ∈ A.erase i, f k := by
    rw [_root_.sum_dotProduct, ← Finset.add_sum_erase A _ hiA, hfam.1 i, zero_add]
  have hR : (∑ k ∈ B, U k) ⬝ᵥ V i = ∑ k ∈ B, f k := _root_.sum_dotProduct _ _ _
  have hE := hL.symm.trans ((congrArg (· ⬝ᵥ V i) hsum).trans hR)
  rw [sum_two_values α β _ f (fun k hk => hval k (Finset.ne_of_mem_erase hk)),
    sum_two_values α β _ f (fun k hk => hval k (fun h => hiB (h ▸ hk)))] at hE
  set aA := ((A.erase i).filter fun k => f k = α).card
  set bA := ((A.erase i).filter fun k => f k ≠ α).card
  set aB := (B.filter fun k => f k = α).card
  set bB := (B.filter fun k => f k ≠ α).card
  have hcA : aA + bA = q - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hiA, hA]
  have hcB : aB + bB = q := by
    rw [Finset.card_filter_add_card_filter_not, hB]
  have hq2 := hstr.q_prime.two_le
  have hp2 := hstr.p_prime.two_le
  have hqm : q ^ b ∣ m := by rw [hstr.m_eq]; exact Dvd.intro_left _ rfl
  have hpm : p ^ a ∣ m := by rw [hstr.m_eq]; exact Dvd.intro _ rfl
  have h1 : (q : ℤ) ∣ (aB : ℤ) - aA :=
    count_cong hstr.q_prime hstr.b_pos hqm α β ((Dvd.intro_left _ rfl).trans hstr.α_dvd)
      hstr.α_not_dvd ((Dvd.intro_left _ rfl).trans hstr.β_dvd) aA bA aB bB hE
  have h2 : (p : ℤ) ∣ (bB : ℤ) - bA := by
    refine count_cong hstr.p_prime hstr.a_pos hpm β α ((Dvd.intro _ rfl).trans hstr.β_dvd)
      hstr.β_not_dvd ((Dvd.intro _ rfl).trans hstr.α_dvd) bA aA bB aB ?_
    rw [add_comm, hE, add_comm]
  obtain ⟨k, hkq⟩ := h1
  have hcA' : (aA : ℤ) + bA = q - 1 := by
    have : aA + bA + 1 = q := by omega
    have : ((aA + bA + 1 : ℕ) : ℤ) = q := by exact_mod_cast this
    push_cast at this; linarith
  have hcB' : (aB : ℤ) + bB = q := by exact_mod_cast hcB
  have hqz : (2 : ℤ) ≤ q := by exact_mod_cast hq2
  have hk0 : 0 ≤ k := by
    by_contra hneg
    have : k ≤ -1 := by omega
    have : (q : ℤ) * k ≤ -q := by nlinarith
    have : (0 : ℤ) ≤ bA := by positivity
    have : (0 : ℤ) ≤ aB := by positivity
    linarith
  have hk1 : k ≤ 1 := by
    by_contra hneg
    have : 2 ≤ k := by omega
    have : (q : ℤ) * 2 ≤ q * k := by nlinarith
    have : (0 : ℤ) ≤ aA := by positivity
    have : (0 : ℤ) ≤ bB := by positivity
    linarith
  have hkk : k = 1 := by
    rcases (show k = 0 ∨ k = 1 by omega) with h0 | h0
    · exfalso
      rw [h0, mul_zero] at hkq
      have hb1 : (bB : ℤ) - bA = 1 := by linarith
      rw [hb1] at h2
      have := Int.eq_one_of_dvd_one (by positivity) h2
      have : p = 1 := by exact_mod_cast this
      omega
    · exact h0
  rw [hkk, mul_one] at hkq
  have haA : aA = 0 := by
    have : (0 : ℤ) ≤ bB := by positivity
    have : (aA : ℤ) = 0 := by linarith
    exact_mod_cast this
  have hbB : bB = 0 := by
    have : (0 : ℤ) ≤ aA := by positivity
    have : (0 : ℤ) ≤ bA := by positivity
    have : (bB : ℤ) = 0 := by linarith
    exact_mod_cast this
  constructor
  · intro j hj
    by_contra hne
    have : j ∈ B.filter fun k => f k ≠ α := Finset.mem_filter.mpr ⟨hj, hne⟩
    have hpos := Finset.card_pos.mpr ⟨j, this⟩
    omega
  · intro k hk hki
    have hmem : k ∈ A.erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
    rcases hval k hki with h | h
    · exfalso
      have : k ∈ (A.erase i).filter fun k => f k = α := Finset.mem_filter.mpr ⟨hmem, h⟩
      have hpos := Finset.card_pos.mpr ⟨k, this⟩
      omega
    · exact h

theorem lemma_5_1_key' {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β)
    (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β)
    (A B : Finset (Fin K)) (hA : A.card = q) (hB : B.card = q) (hAB : A ≠ B)
    (hsum : ∑ i ∈ A, U i = ∑ j ∈ B, U j) :
    Disjoint A B ∧ ∀ i ∈ A, ∀ j ∈ B, U j ⬝ᵥ V i = α := by
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hex : ∃ j ∈ B, j ∉ A := by
      by_contra hne
      have hsub : B ⊆ A := fun j hj => by
        by_contra hjA; exact hne ⟨j, hj, hjA⟩
      exact hAB (Finset.eq_of_subset_of_card_le hsub (by rw [hA, hB])).symm
    obtain ⟨j, hjB, hjA⟩ := hex
    have hc := core hstr U V hfam hoff B A hB hA hsum.symm j hjB hjA
    have e1 := hc.1 i hiA
    have e2 := hc.2 i hiB (fun h => hjA (h ▸ hiA))
    exact alpha_ne_beta hstr (e1.symm.trans e2)
  refine ⟨hdisj, fun i hi j hj => ?_⟩
  exact (core hstr U V hfam hoff A B hA hB hsum i hi (Finset.disjoint_left.mp hdisj hi)).1 j hj



lemma fiber_card_le {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β)
    (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β)
    (x : Fin n → ZMod m) : (fiber U q x).card ≤ b * n + 1 := by
  classical
  have hm0 : m ≠ 0 := by
    rw [hstr.m_eq]; exact mul_ne_zero (pow_ne_zero _ hstr.p_prime.ne_zero)
      (pow_ne_zero _ hstr.q_prime.ne_zero)
  haveI : NeZero m := ⟨hm0⟩
  haveI : NeZero (q ^ b) := ⟨pow_ne_zero _ hstr.q_prime.ne_zero⟩
  set F := fiber U q x with hF
  have hmem : ∀ A ∈ F, A.card = q ∧ ∑ i ∈ A, U i = x := by
    intro A hA
    simp only [hF, fiber, Finset.mem_filter, Finset.mem_powersetCard] at hA
    exact ⟨hA.1.2, hA.2⟩
  have hne : ∀ A ∈ F, A.Nonempty := by
    intro A hA
    rw [← Finset.card_pos, (hmem A hA).1]
    exact hstr.q_prime.pos
  let e : { A // A ∈ F } ≃ Fin F.card := F.equivFin
  let rep : Fin F.card → Fin K := fun s => (hne _ (e.symm s).2).choose
  have hrep : ∀ s, rep s ∈ ((e.symm s : { A // A ∈ F }) : Finset (Fin K)) :=
    fun s => (hne _ (e.symm s).2).choose_spec
  have hqm : q ^ b ∣ m := by rw [hstr.m_eq]; exact Dvd.intro_left _ rfl
  let ψ : ZMod m →+* ZMod (q ^ b) := ZMod.castHom hqm (ZMod (q ^ b))
  let U' : Fin F.card → Fin n → ZMod (q ^ b) := fun s k => ψ (U (rep s) k)
  let V' : Fin F.card → Fin n → ZMod (q ^ b) := fun s k => ψ (V (rep s) k)
  have hdot : ∀ s r, U' s ⬝ᵥ V' r = ψ (U (rep s) ⬝ᵥ V (rep r)) := fun s r =>
    (RingHom.map_dotProduct ψ _ _).symm
  have hkey : ∀ s r, s ≠ r → U (rep s) ⬝ᵥ V (rep r) = α := by
    intro s r hsr
    have hAB : ((e.symm r : { A // A ∈ F }) : Finset (Fin K)) ≠ (e.symm s : { A // A ∈ F }) := by
      intro h
      exact hsr (e.symm.injective (Subtype.ext h)).symm
    have h := lemma_5_1_key' hstr U V hfam hoff _ _ (hmem _ (e.symm r).2).1 (hmem _ (e.symm s).2).1
      hAB ((hmem _ (e.symm r).2).2.trans (hmem _ (e.symm s).2).2.symm)
    exact h.2 (rep r) (hrep r) (rep s) (hrep s)
  have hα0 : ψ α ≠ 0 := by
    simp only [ψ, ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [Ne, CharP.cast_eq_zero_iff (ZMod (q ^ b)) (q ^ b)]
    exact hstr.α_not_dvd
  have hfam' : IsMVFamily U' V' := by
    refine ⟨fun s => ?_, fun s r hsr => ?_⟩
    · rw [hdot, hfam.1, map_zero]
    · rw [hdot, hkey s r hsr]; exact hα0
  exact lemma_2_2' hstr.q_prime (ψ α) hα0 U' V' hfam' (fun s r hsr => by rw [hdot, hkey s r hsr])

theorem lemma_5_1' {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β)
    (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β) :
    fiberMax U q ≤ b * n + 1 := by
  unfold fiberMax
  exact Finset.sup_le fun A _ => fiber_card_le hstr U V hfam hoff _

end MatchVec3

open MatchVec3 in
theorem solution {m p q a b n K : ℕ} {α β : ZMod m}
    (hstr : ResidueStructure m p q a b α β)
    (U V : Fin K → Fin n → ZMod m) (hfam : IsMVFamily U V) (hoff : OffDiagIn U V α β) :
    fiberMax U q ≤ b * n + 1 :=
  lemma_5_1' hstr U V hfam hoff

#print axioms solution
