-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Aux.sslb_soundness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:58:24.237368+00:00
-- url     : https://prove2.me/submissions/c362f3cb-f692-4fba-89c6-7c995652d7d9

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux.S33
open AMRangeAvoid.Characterization

section Cl
open Classical

theorem foldl_congr' {α β : Type} (l : List α) (f g : β → α → β)
    (h : ∀ x ∈ l, ∀ v, f v x = g v x) (init : β) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp)]
    exact ih (fun x hx v => h x (by simp [hx]) v) _

theorem dotRow_congr (a : ProtocolParameters) (L L' s s' : Bits) (row : ℕ)
    (hL : ∀ j < a.N, L.getD (row * a.N + j) false = L'.getD (row * a.N + j) false)
    (hs : ∀ j < a.N, s.getD j false = s'.getD j false) :
    dotRow a L s row = dotRow a L' s' row := by
  unfold dotRow
  apply foldl_congr'
  intro j hj v
  rw [List.mem_range] at hj
  rw [hL j hj, hs j hj]

theorem getD_ofFn {n : ℕ} (f : Fin n → Bool) (i : ℕ) :
    (List.ofFn f).getD i false = if h : i < n then f ⟨i, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem slice_length (b : Bits) (st c : ℕ) : (slice b st c).length = c := by
  simp [slice]

theorem slice_getD (b : Bits) (st c m : ℕ) (hm : m < c) :
    (slice b st c).getD m false = b.getD (st + m) false := by
  simp [slice, List.getD_eq_getElem?_getD, hm]

theorem wordBits_bitsWord {m : ℕ} (L : Bits) (hL : L.length = m) :
    wordBits (bitsWord m L) = L := by
  apply List.ext_getElem
  · simp [wordBits, hL]
  · intro i h1 h2
    simp [wordBits, bitsWord, List.getD_eq_getElem?_getD, h2]

section Sets
variable (I : SSLBInstance) (a : ProtocolParameters)

def goodL (rho : Bits) : Prop :=
  ∃ s : Bits, (∀ row < a.k, dotRow a rho s row = rho.getD (a.k * a.N + row) false) ∧
    ∀ u < a.d, ∃ wit : Bits, wit.length = I.witness ∧
      (I.membership.eval (slice s (u * I.n) I.n ++ wit)).getD 0 false = true

noncomputable def Gset : Finset (Fin a.R → Bool) :=
  Finset.univ.filter (fun ρ => goodL I a (List.ofFn ρ))

noncomputable def Xset : Finset (Fin a.N → Bool) :=
  Finset.univ.filter (fun sF => ∀ u < a.d,
    bitsWord I.n (slice (List.ofFn sF) (u * I.n) I.n) ∈ I.elements)

noncomputable def Hset (sF : Fin a.N → Bool) : Finset (Fin a.R → Bool) :=
  Finset.univ.filter (fun ρ => ∀ row < a.k,
    dotRow a (List.ofFn ρ) (List.ofFn sF) row = (List.ofFn ρ).getD (a.k * a.N + row) false)

theorem G_sub (hN : a.N = a.d * I.n) :
    Gset I a ⊆ (Xset I a).biUnion (Hset a) := by
  intro ρ hρ
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
  obtain ⟨s, hdot, hmem⟩ := hρ
  let sF : Fin a.N → Bool := fun j => s.getD j.1 false
  have hsF : ∀ j < a.N, (List.ofFn sF).getD j false = s.getD j false := by
    intro j hj; rw [getD_ofFn]; simp [hj, sF]
  rw [Finset.mem_biUnion]
  refine ⟨sF, ?_, ?_⟩
  · simp only [Xset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u hu
    have hsl : slice (List.ofFn sF) (u * I.n) I.n = slice s (u * I.n) I.n := by
      unfold slice
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      apply hsF
      have : (u + 1) * I.n ≤ a.d * I.n := Nat.mul_le_mul_right _ hu
      rw [hN]; nlinarith
    rw [hsl]
    obtain ⟨wit, hwl, hev⟩ := hmem u hu
    simp only [SSLBInstance.elements, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨bitsWord I.witness wit, ?_⟩
    rw [wordBits_bitsWord _ (slice_length _ _ _), wordBits_bitsWord _ hwl]
    exact hev
  · simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]
    intro row hrow
    rw [← hdot row hrow]
    exact dotRow_congr a _ _ _ _ row (fun _ _ => rfl) (fun j hj => hsF j hj)

theorem X_card (hN : a.N = a.d * I.n) (hn : 0 < I.n) :
    (Xset I a).card ≤ I.elements.card ^ a.d := by
  have h := Finset.card_le_card_of_injOn
    (s := Xset I a) (t := Fintype.piFinset (fun _ : Fin a.d => I.elements))
    (fun sF u => bitsWord I.n (slice (List.ofFn sF) (u.1 * I.n) I.n)) ?_ ?_
  · simpa [Fintype.card_piFinset] using h
  · intro sF hsF
    simp only [Xset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hsF
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro u; exact hsF u.1 u.2
  · intro sF _ sF' _ heq
    funext j
    have hj : j.1 < a.d * I.n := hN ▸ j.2
    have hu : j.1 / I.n < a.d := (Nat.div_lt_iff_lt_mul hn).2 hj
    have hm : j.1 % I.n < I.n := Nat.mod_lt _ hn
    have e := congrFun (congrFun heq ⟨j.1 / I.n, hu⟩) ⟨j.1 % I.n, hm⟩
    simp only [bitsWord] at e
    rw [slice_getD _ _ _ _ hm, slice_getD _ _ _ _ hm] at e
    have hidx : j.1 / I.n * I.n + j.1 % I.n = j.1 := Nat.div_add_mod' _ _
    rw [hidx, getD_ofFn, getD_ofFn] at e
    simpa [j.2] using e

theorem H_card (hR : a.R = a.k * a.N + a.k) (sF : Fin a.N → Bool) :
    (Hset a sF).card ≤ 2 ^ (a.k * a.N) := by
  have hle : a.k * a.N ≤ a.R := by omega
  have h := Finset.card_le_card_of_injOn (s := Hset a sF)
    (t := (Finset.univ : Finset (Fin (a.k * a.N) → Bool)))
    (fun ρ q => ρ ⟨q.1, lt_of_lt_of_le q.2 hle⟩) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro ρ hρ ρ' hρ' heq
    simp only [Hset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hρ hρ'
    have hlow : ∀ q (hq : q < a.k * a.N), ρ ⟨q, lt_of_lt_of_le hq hle⟩ = ρ' ⟨q, lt_of_lt_of_le hq hle⟩ :=
      fun q hq => congrFun heq ⟨q, hq⟩
    funext q
    by_cases hq : q.1 < a.k * a.N
    · exact hlow q.1 hq
    · have hrow : q.1 - a.k * a.N < a.k := by have := q.2; omega
      have e1 := hρ _ hrow
      have e2 := hρ' _ hrow
      have hq' : a.k * a.N + (q.1 - a.k * a.N) = q.1 := by omega
      rw [hq', getD_ofFn] at e1 e2
      simp only [q.2, dite_true] at e1 e2
      rw [← e1, ← e2]
      apply dotRow_congr
      · intro j hj
        have hlt : (q.1 - a.k * a.N) * a.N + j < a.k * a.N := by
          have : (q.1 - a.k * a.N + 1) * a.N ≤ a.k * a.N := Nat.mul_le_mul_right _ hrow
          nlinarith
        rw [getD_ofFn, getD_ofFn]
        simp only [show (q.1 - a.k * a.N) * a.N + j < a.R by omega, dite_true]
        exact hlow _ hlt
      · intro j _; rfl

theorem G_card (hN : a.N = a.d * I.n) (hn : 0 < I.n) (hR : a.R = a.k * a.N + a.k) :
    (Gset I a).card ≤ I.elements.card ^ a.d * 2 ^ (a.k * a.N) := by
  calc (Gset I a).card ≤ ((Xset I a).biUnion (Hset a)).card := Finset.card_le_card (G_sub I a hN)
    _ ≤ ∑ sF ∈ Xset I a, (Hset a sF).card := Finset.card_biUnion_le
    _ ≤ ∑ _sF ∈ Xset I a, 2 ^ (a.k * a.N) := Finset.sum_le_sum (fun sF _ => H_card a hR sF)
    _ = (Xset I a).card * 2 ^ (a.k * a.N) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ I.elements.card ^ a.d * 2 ^ (a.k * a.N) :=
        Nat.mul_le_mul_right _ (X_card I a hN hn)

end Sets


section Count
variable (I : SSLBInstance) (a : ProtocolParameters)

noncomputable def Uset (Δ : Fin a.ell → Fin a.R → Bool) : Finset (Fin a.R → Bool) :=
  Finset.univ.filter (fun ρ => ∃ j, (fun q => xor (ρ q) (Δ j q)) ∈ Gset I a)

noncomputable def Bset : Finset (Fin a.t → Fin a.R → Bool) :=
  Finset.univ.filter (fun c => ∃ Δ : Fin a.ell → Fin a.R → Bool, ∀ i, c i ∈ Uset I a Δ)

theorem U_card (Δ : Fin a.ell → Fin a.R → Bool) :
    (Uset I a Δ).card ≤ a.ell * (Gset I a).card := by
  have hsub : Uset I a Δ ⊆ Finset.univ.biUnion
      (fun j => (Gset I a).image (fun ρ q => xor (ρ q) (Δ j q))) := by
    intro ρ hρ
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    obtain ⟨j, hj⟩ := hρ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨j, _, hj, by funext q; simp⟩
  calc (Uset I a Δ).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j, ((Gset I a).image (fun ρ q => xor (ρ q) (Δ j q))).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin a.ell, (Gset I a).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = a.ell * (Gset I a).card := by simp

theorem B_card : (Bset I a).card ≤ (2 ^ a.R) ^ a.ell * (a.ell * (Gset I a).card) ^ a.t := by
  have hsub : Bset I a ⊆ Finset.univ.biUnion
      (fun Δ => Fintype.piFinset (fun _ : Fin a.t => Uset I a Δ)) := by
    intro c hc
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨Δ, hΔ⟩ := hc
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨Δ, hΔ⟩
  calc (Bset I a).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ Δ, (Fintype.piFinset (fun _ : Fin a.t => Uset I a Δ)).card := Finset.card_biUnion_le
    _ ≤ ∑ _Δ : Fin a.ell → Fin a.R → Bool, (a.ell * (Gset I a).card) ^ a.t := by
        apply Finset.sum_le_sum
        intro Δ _
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (U_card I a Δ) _
    _ = (2 ^ a.R) ^ a.ell * (a.ell * (Gset I a).card) ^ a.t := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]; simp

theorem idx_lt {t R P : ℕ} (h : t * R ≤ P) (i : Fin t) (q : Fin R) : i.1 * R + q.1 < P := by
  have h1 : i.1 * R + q.1 < (i.1 + 1) * R := by rw [add_mul, one_mul]; omega
  have h2 : (i.1 + 1) * R ≤ t * R := Nat.mul_le_mul_right _ i.2
  omega

def cOf {P : ℕ} (htR : a.t * a.R ≤ P) (rr : Word P) : Fin a.t → Fin a.R → Bool :=
  fun i q => rr ⟨i.1 * a.R + q.1, idx_lt htR i q⟩

theorem fiber_card {P : ℕ} (htR : a.t * a.R ≤ P) (Bs : Finset (Fin a.t → Fin a.R → Bool)) :
    (Finset.univ.filter (fun rr : Word P => cOf a htR rr ∈ Bs)).card ≤
      Bs.card * 2 ^ (P - a.t * a.R) := by
  have h := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun rr : Word P => cOf a htR rr ∈ Bs))
    (t := Bs ×ˢ (Finset.univ : Finset (Fin (P - a.t * a.R) → Bool)))
    (fun rr => (cOf a htR rr, fun m : Fin (P - a.t * a.R) => rr ⟨a.t * a.R + m.1, by omega⟩)) ?_ ?_
  · simpa [Finset.card_product] using h
  · intro rr hrr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hrr
    simp [hrr]
  · intro rr _ rr' _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    funext p
    by_cases hp : p.1 < a.t * a.R
    · have hR : 0 < a.R := by
        rcases Nat.eq_zero_or_pos a.R with h0 | h0
        · rw [h0] at hp; simp at hp
        · exact h0
      have hi : p.1 / a.R < a.t := (Nat.div_lt_iff_lt_mul hR).2 hp
      have hq : p.1 % a.R < a.R := Nat.mod_lt _ hR
      have e := congrFun (congrFun h1 ⟨p.1 / a.R, hi⟩) ⟨p.1 % a.R, hq⟩
      simp only [cOf] at e
      have hidx : p.1 / a.R * a.R + p.1 % a.R = p.1 := Nat.div_add_mod' _ _
      have : (⟨p.1 / a.R * a.R + p.1 % a.R, idx_lt htR ⟨p.1 / a.R, hi⟩ ⟨p.1 % a.R, hq⟩⟩ : Fin P) = p :=
        Fin.ext hidx
      rw [this] at e
      exact e
    · have e := congrFun h2 ⟨p.1 - a.t * a.R, by omega⟩
      have : (⟨a.t * a.R + (p.1 - a.t * a.R), by omega⟩ : Fin P) = p := Fin.ext (by simp; omega)
      simp only at e
      rw [this] at e
      exact e

end Count

theorem accept_spec (x r w : Bits) (I : SSLBInstance) (hdec : decodeSSLB x = some I)
    (h : protocolAccept x r w = true) :
    r.length = protocolBound x.length ∧ w.length = protocolBound x.length ∧
      4 * I.threshold ≤ 2 ^ I.n ∧ (parameters I).rawRandom ≤ r.length ∧
      (parameters I).rawResponse I.witness ≤ w.length ∧
      (List.range (parameters I).t).all (checkResponseBlock I (parameters I) r w) = true := by
  unfold protocolAccept at h
  rw [hdec] at h
  split_ifs at h with h1
  simp only at h
  split_ifs at h
  rename_i h4 h5
  exact ⟨h1.1, h1.2, h4, h5.1, h5.2, h⟩

theorem block_good (I : SSLBInstance) (a : ProtocolParameters) {P : ℕ} (htR : a.t * a.R ≤ P)
    (rr ww : Word P) (i : Fin a.t)
    (h : checkResponseBlock I a (wordBits rr) (wordBits ww) i.1 = true) :
    cOf a htR rr i ∈ Uset I a (fun j q => (wordBits ww).getD (j.1 * a.R + q.1) false) := by
  simp only [checkResponseBlock, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨hj, hdot⟩, hmem⟩ := h
  simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨_, hj⟩, ?_⟩
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and]
  set start := a.ell * a.R + i.1 * a.blockResponse I.witness
  set j := bitsNat (slice (wordBits ww) start a.h)
  have hrho : List.ofFn (fun q : Fin a.R => xor (cOf a htR rr i q)
      ((wordBits ww).getD (j * a.R + q.1) false)) =
      (List.range a.R).map (fun q => xor ((wordBits rr).getD (i.1 * a.R + q) false)
        ((wordBits ww).getD (j * a.R + q) false)) := by
    apply List.ext_getElem
    · simp
    · intro q h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, cOf]
      congr 1
      simp only [wordBits]
      rw [getD_ofFn]
      have := idx_lt htR i ⟨q, by simpa using h1⟩
      simp [this]
  rw [hrho]
  refine ⟨slice (wordBits ww) (start + a.h) a.N, hdot, ?_⟩
  intro u hu
  exact ⟨_, slice_length _ _ _, hmem u hu⟩

theorem ell_bound (n : ℕ) (hn : 2 ≤ n) :
    12 * n * n * (12 * n * n + 1) + 1 + 1 ≤ 2 ^ (2 * (12 * n) - 3) := by
  have h4 : n ^ 4 < 2 ^ (4 * n) := by
    rw [pow_mul']
    exact Nat.pow_lt_pow_left n.lt_two_pow_self (by norm_num)
  have hn4 : n * n ≤ n ^ 4 := by
    have e : n ^ 4 = (n * n) * (n * n) := by ring
    have : 1 ≤ n * n := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have h1 : 12 * n * n * (12 * n * n + 1) + 1 + 1 ≤ 158 * n ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h2 : 158 * 2 ^ (4 * n) ≤ 2 ^ (4 * n + 8) := by rw [pow_add]; omega
  have h3 : 2 ^ (4 * n + 8) ≤ 2 ^ (2 * (12 * n) - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem exp_identity (R ell t P : ℕ) (hR : 1 ≤ R) (ht : t = ell * R + 2) (hP : t * R ≤ P) :
    (2 ^ R) ^ ell * (2 ^ (R - 1)) ^ t * 2 ^ (P - t * R) * 4 = 2 ^ P := by
  have key : R * ell + (R - 1) * t + 2 = t * R := by
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    subst ht
    simp only [Nat.add_sub_cancel]
    ring
  rw [← pow_mul, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  generalize t * R = X at key hP
  omega

theorem core (x : Bits) (I : SSLBInstance) (hdec : decodeSSLB x = some I)
    (hτ : 0 < I.threshold) (hcard : I.elements.card ≤ I.threshold) {P : ℕ}
    (hP : P = protocolBound x.length) (S : Finset (Word P))
    (hS : ∀ rr ∈ S, ∃ ww : Word P, protocolAccept x (wordBits rr) (wordBits ww) = true) :
    3 * S.card ≤ 2 ^ P := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨rr0, hrr0⟩
  · simp [h0]
  obtain ⟨ww0, hacc0⟩ := hS rr0 hrr0
  obtain ⟨-, -, h4τ, hraw, -, -⟩ := accept_spec x _ _ I hdec hacc0
  set a := parameters I with ha
  have hlenr : (wordBits rr0).length = P := by simp [wordBits]
  have htR : a.t * a.R ≤ P := by
    have : a.rawRandom = a.t * a.R := rfl
    omega
  -- S ⊆ preimage of B
  have hsub : S ⊆ Finset.univ.filter (fun rr : Word P => cOf a htR rr ∈ Bset I a) := by
    intro rr hrr
    obtain ⟨ww, hacc⟩ := hS rr hrr
    obtain ⟨-, -, -, -, -, hall⟩ := accept_spec x _ _ I hdec hacc
    rw [List.all_eq_true] at hall
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bset]
    exact ⟨_, fun i => block_good I a htR rr ww i (hall i.1 (List.mem_range.2 i.2))⟩
  have hS1 : S.card ≤ (Bset I a).card * 2 ^ (P - a.t * a.R) :=
    (Finset.card_le_card hsub).trans (fiber_card a htR _)
  -- parameters
  have hd : a.d = 12 * I.n := rfl
  have hN : a.N = a.d * I.n := rfl
  have hk : a.k = 2 * a.d - 1 + Nat.log 2 (I.threshold ^ a.d) := rfl
  have hR : a.R = a.k * (a.N + 1) := rfl
  have hl : a.ell = a.R + 1 := rfl
  have ht : a.t = a.ell * a.R + 2 := rfl
  have hn2 : 2 ≤ I.n := by
    have h4 : 2 ^ 2 ≤ 2 ^ I.n := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h4
  have hτle : I.threshold ≤ 2 ^ (I.n - 2) := by
    have : 2 ^ I.n = 2 ^ (I.n - 2) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hn2]
    omega
  set L := Nat.log 2 (I.threshold ^ a.d) with hLdef
  have hL : L ≤ (I.n - 2) * a.d := by
    have : I.threshold ^ a.d ≤ 2 ^ ((I.n - 2) * a.d) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hτle _
    calc L ≤ Nat.log 2 (2 ^ ((I.n - 2) * a.d)) := Nat.log_mono_right this
      _ = (I.n - 2) * a.d := Nat.log_pow (by norm_num) _
  have hdn : (I.n - 2) * a.d + 2 * a.d = a.d * I.n := by
    rw [← add_mul, Nat.sub_add_cancel hn2, mul_comm]
  have hd1 : 24 ≤ a.d := by omega
  have hkN : a.k ≤ a.N := by omega
  have hk1 : 1 ≤ a.k := by omega
  have hR1 : 1 ≤ a.R := by rw [hR]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hRe : a.R = a.k * a.N + a.k := by rw [hR]; ring
  -- |G| * 2^(2d-2) < 2^R
  have hGc : (Gset I a).card ≤ I.threshold ^ a.d * 2 ^ (a.k * a.N) :=
    (G_card I a hN (by omega) hRe).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard _))
  have hτL : I.threshold ^ a.d < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hpk : 2 ^ (L + 1) * 2 ^ (2 * a.d - 2) = 2 ^ a.k := by
    rw [← pow_add]; congr 1; omega
  have hG : (Gset I a).card * 2 ^ (2 * a.d - 2) < 2 ^ a.R := by
    calc (Gset I a).card * 2 ^ (2 * a.d - 2)
        ≤ I.threshold ^ a.d * 2 ^ (a.k * a.N) * 2 ^ (2 * a.d - 2) := Nat.mul_le_mul_right _ hGc
      _ < 2 ^ (L + 1) * 2 ^ (a.k * a.N) * 2 ^ (2 * a.d - 2) := by
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          exact Nat.mul_lt_mul_of_pos_right hτL (by positivity)
      _ = 2 ^ a.k * 2 ^ (a.k * a.N) := by rw [← hpk]; ring
      _ = 2 ^ a.R := by rw [← pow_add, hRe]; ring_nf
  -- ell ≤ 2^(2d-3)
  have hlb : a.ell ≤ 2 ^ (2 * a.d - 3) := by
    have hb := ell_bound I.n hn2
    have hRle : a.R ≤ 12 * I.n * I.n * (12 * I.n * I.n + 1) := by
      rw [hR, show 12 * I.n * I.n = a.N by rw [hN, hd]]
      exact Nat.mul_le_mul_right _ hkN
    rw [hd]; omega
  have hlG : a.ell * (Gset I a).card ≤ 2 ^ (a.R - 1) := by
    have h2 : 2 ^ (2 * a.d - 2) = 2 * 2 ^ (2 * a.d - 3) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : 2 ^ a.R = 2 * 2 ^ (a.R - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h5 : 2 ^ (2 * a.d - 3) * (Gset I a).card < 2 ^ (a.R - 1) := by
      rw [h2, h3] at hG; nlinarith
    calc a.ell * (Gset I a).card ≤ 2 ^ (2 * a.d - 3) * (Gset I a).card :=
          Nat.mul_le_mul_right _ hlb
      _ ≤ 2 ^ (a.R - 1) := h5.le
  have hB := B_card I a
  have hB2 : (Bset I a).card ≤ (2 ^ a.R) ^ a.ell * (2 ^ (a.R - 1)) ^ a.t :=
    hB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlG _))
  have hid := exp_identity a.R a.ell a.t P hR1 ht htR
  calc 3 * S.card ≤ 3 * ((2 ^ a.R) ^ a.ell * (2 ^ (a.R - 1)) ^ a.t * 2 ^ (P - a.t * a.R)) := by
        apply Nat.mul_le_mul_left
        exact hS1.trans (Nat.mul_le_mul_right _ hB2)
    _ ≤ 2 ^ P := by omega

end Cl

theorem gen_bound (V : AMVerifier) (h1 : V.random = protocolLength) (h2 : V.response = protocolLength)
    (h3 : V.run = protocolAccept) (x : Bits) (I : SSLBInstance) (hdec : decodeSSLB x = some I)
    (hτ : 0 < I.threshold) (hcard : I.elements.card ≤ I.threshold) :
    3 * V.answerableCount x ≤ 2 ^ (V.random.value x.length) := by
  obtain ⟨rnd, rsp, run⟩ := V
  simp only at h1 h2 h3
  subst h1 h2 h3
  unfold AMVerifier.answerableCount
  simp only
  have hPv : protocolLength.value x.length = protocolBound x.length :=
    congrFun (show protocolLength.value = protocolBound from rfl) _
  generalize protocolLength.value x.length = P at hPv ⊢
  refine core x I hdec hτ hcard hPv _ ?_
  intro rr hrr
  exact (Finset.mem_filter.1 hrr).2

theorem sslb_soundness_main : ∀ x ∈ SSLB.no,
    3 * sslbVerifier.answerableCount x ≤ 2 ^ (sslbVerifier.random.value x.length) := by
  intro x hx
  obtain ⟨I, hdec, hτ, hcard, -⟩ := hx
  exact gen_bound sslbVerifier rfl rfl rfl x I hdec hτ hcard

end AMRangeAvoid.Characterization.Aux.S33

open AMRangeAvoid.Characterization in
theorem solution : ∀ x ∈ SSLB.no,
    3 * sslbVerifier.answerableCount x ≤ 2 ^ (sslbVerifier.random.value x.length) :=
  AMRangeAvoid.Characterization.Aux.S33.sslb_soundness_main
