-- Prove2me | solution 1 for QuantumPRC.lemma_7_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:47:50.591493+00:00
-- url     : https://prove2.me/submissions/997891b3-017c-461a-bb52-b38644eb2280

import Mathlib
import Definitions.hex_34.hex_1e.Def_QuantumPRC_pfIso

open Finset Function

namespace QPRC710
open QuantumPRC

section General

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem exists_perm_extend {Y : Type*} (φ ψ : Y → X) (hφ : Injective φ) (hψ : Injective ψ) :
    ∃ τ : Equiv.Perm X, ∀ y, τ (φ y) = ψ y := by
  classical
  let e : {x // x ∈ Set.range φ} ≃ {x // x ∈ Set.range ψ} :=
    (Equiv.ofInjective φ hφ).symm.trans (Equiv.ofInjective ψ hψ)
  refine ⟨e.extendSubtype, fun y => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (φ y) ⟨y, rfl⟩]
  simp [e, Equiv.ofInjective_symm_apply]

theorem card_fiber_eq {Y : Type*} [Fintype Y] (ι φ ψ : Y → X) (hφ : Injective φ)
    (hψ : Injective ψ) :
    (univ.filter fun π : Equiv.Perm X => ∀ y, π (ι y) = φ y).card =
      (univ.filter fun π : Equiv.Perm X => ∀ y, π (ι y) = ψ y).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_extend φ ψ hφ hψ
  apply Finset.card_nbij' (fun π => τ * π) (fun π => τ⁻¹ * π)
  · intro π hπ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Equiv.Perm.mul_apply] at hπ ⊢
    intro y; rw [hπ, hτ]
  · intro π hπ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Equiv.Perm.mul_apply] at hπ ⊢
    intro y; rw [hπ, ← hτ y]; simp
  · intro π _; simp
  · intro π _; simp

theorem sum_fiber_card {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ] (g : β → γ) :
    ∑ c, ((univ.filter fun b => g b = c).card : ℝ) = Fintype.card β := by
  have := Finset.card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ) (by simp)
  rw [card_univ] at this
  exact_mod_cast this.symm

theorem sd_le {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (P Q : α → ℝ) (p q : ℝ)
    (hPS : ∀ h ∈ S, P h = p) (hPo : ∀ h ∉ S, P h = 0) (hP1 : ∑ h, P h = 1)
    (hQ0 : ∀ h, 0 ≤ Q h) (hQ1 : ∑ h, Q h = 1) (hQS : ∀ h ∈ S, Q h = q) :
    (1 / 2 : ℝ) * ∑ h, |P h - Q h| ≤ ∑ h ∈ Sᶜ, Q h := by
  have hsplit : ∀ F : α → ℝ, ∑ h, F h = ∑ h ∈ S, F h + ∑ h ∈ Sᶜ, F h :=
    fun F => (sum_add_sum_compl S F).symm
  have hP : ∑ h, P h = S.card * p := by
    rw [hsplit, sum_congr rfl hPS, sum_congr rfl (fun h hh => hPo h (mem_compl.1 hh))]; simp
  have hQS' : ∑ h ∈ S, Q h = S.card * q := by rw [sum_congr rfl hQS]; simp
  have h1 : (S.card : ℝ) * p = 1 := hP ▸ hP1
  have h2 : (S.card : ℝ) * q + ∑ h ∈ Sᶜ, Q h = 1 := by rw [← hQ1, hsplit Q, hQS']
  have hQc : 0 ≤ ∑ h ∈ Sᶜ, Q h := sum_nonneg fun h _ => hQ0 h
  have hc : (0 : ℝ) < S.card := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h] at h1; simp at h1
    · exact_mod_cast h
  have hqp : q ≤ p := by
    by_contra hc'
    push Not at hc'
    nlinarith
  rw [hsplit]
  have e1 : ∑ h ∈ S, |P h - Q h| = S.card * (p - q) := by
    rw [sum_congr rfl (fun h hh => by rw [hPS h hh, hQS h hh, abs_of_nonneg (by linarith)])]
    simp; ring
  have e2 : ∑ h ∈ Sᶜ, |P h - Q h| = ∑ h ∈ Sᶜ, Q h := sum_congr rfl fun h hh => by
    rw [hPo h (mem_compl.1 hh), zero_sub, abs_neg, abs_of_nonneg (hQ0 h)]
  rw [e1, e2]
  have : (S.card : ℝ) * (p - q) = S.card * p - S.card * q := by ring
  linarith

theorem union_bound {β Z W : Type*} [Fintype β] [Fintype Z] [DecidableEq Z] [DecidableEq W]
    (g : β → Z → W) [DecidablePred fun b => ¬ Injective (g b)] :
    2 * (univ.filter fun b => ¬ Injective (g b)).card ≤
      ∑ q ∈ (univ : Finset Z).offDiag, (univ.filter fun b => g b q.1 = g b q.2).card := by
  simp only [card_filter]
  rw [Finset.sum_comm, mul_sum]
  calc ∑ b, 2 * (if ¬ Injective (g b) then 1 else 0)
      ≤ ∑ b, ∑ q ∈ (univ : Finset Z).offDiag, (if g b q.1 = g b q.2 then 1 else 0) := by
        apply sum_le_sum
        intro b _
        by_cases hb : Injective (g b)
        · simp [hb]
        · simp only [hb, not_false_eq_true, if_true, mul_one]
          simp only [Injective, not_forall] at hb
          obtain ⟨z1, z2, he, hne⟩ := hb
          rw [← card_filter]
          have hsub : ({(z1, z2), (z2, z1)} : Finset (Z × Z)) ⊆
              (univ : Finset Z).offDiag.filter fun q => g b q.1 = g b q.2 := by
            intro q hq
            simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl
            · simp [he, hne]
            · simp [he, Ne.symm hne]
          have h2 : ({(z1, z2), (z2, z1)} : Finset (Z × Z)).card = 2 := by
            rw [card_pair_eq_two_iff]; simp [hne]
          simpa [h2] using card_le_card hsub

end General

section Specific

/-- First `k` bits. -/
def pre {k m : ℕ} (w : Bits (k + m)) : Bits k := fun i => w (Fin.castAdd m i)

/-- Last `m` bits. -/
def suf {k m : ℕ} (w : Bits (k + m)) : Bits m := fun j => w (Fin.natAdd k j)

theorem append_eq_iff {k m : ℕ} (a : Bits k) (b : Bits m) (w : Bits (k + m)) :
    Fin.append a b = w ↔ pre w = a ∧ suf w = b := by
  constructor
  · rintro rfl
    exact ⟨funext fun i => Fin.append_left a b i, funext fun j => Fin.append_right a b j⟩
  · rintro ⟨rfl, rfl⟩; exact Fin.append_castAdd_natAdd

theorem pre_append {k m : ℕ} (a : Bits k) (b : Bits m) : pre (Fin.append a b) = a :=
  ((append_eq_iff a b _).1 rfl).1

theorem suf_append {k m : ℕ} (a : Bits k) (b : Bits m) : suf (Fin.append a b) = b :=
  ((append_eq_iff a b _).1 rfl).2

theorem inj_app0 (k m : ℕ) : Injective fun z : Bits k => Fin.append z (zeros m) := by
  intro a b hab
  have := congrArg pre hab
  simpa [pre_append] using this

theorem card_bits (k : ℕ) : Fintype.card (Bits k) = 2 ^ k := by simp [Bits]

/-- `card {π | pre (π a) = pre (π b)} · 2^k ≤ card (Perm)` for `a ≠ b`. -/
theorem pair_bound (k m : ℕ) (a b : Bits (k + m)) (hab : a ≠ b) :
    ((univ.filter fun π : Equiv.Perm (Bits (k + m)) => pre (π a) = pre (π b)).card : ℝ) *
        2 ^ k ≤ Fintype.card (Equiv.Perm (Bits (k + m))) := by
  let F : (Bits (k + m)) × (Bits (k + m)) → Finset (Equiv.Perm (Bits (k + m))) := fun q => univ.filter fun π => (π a, π b) = q
  let c2 := (F (a, b)).card
  have hF : ∀ q ∈ (univ : Finset (Bits (k + m))).offDiag, (F q).card = c2 := by
    intro q hq
    simp only [mem_offDiag, mem_univ, true_and] at hq
    have key := card_fiber_eq (fun t : Bool => if t then a else b)
      (fun t => if t then q.1 else q.2) (fun t => if t then a else b)
      (by intro s t hst; cases s <;> cases t <;> simp at hst ⊢ <;>
            first | exact hq hst.symm | exact hq hst)
      (by intro s t hst; cases s <;> cases t <;> simp at hst ⊢ <;>
            first | exact hab hst.symm | exact hab hst)
    have hconv : ∀ u v : (Bits (k + m)), (F (u, v)) =
        univ.filter fun π : Equiv.Perm (Bits (k + m)) => ∀ t : Bool, π (if t then a else b) = if t then u else v := by
      intro u v
      apply filter_congr
      intro π _
      simp [Bool.forall_bool, Prod.ext_iff, and_comm]
    show (F q).card = (F (a, b)).card
    rw [show q = (q.1, q.2) from rfl, hconv, hconv]
    convert key
  have hK : Fintype.card (Equiv.Perm (Bits (k + m))) = (univ : Finset (Bits (k + m))).offDiag.card * c2 := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Bits (k + m)) => (π a, π b))
      (t := (univ : Finset (Bits (k + m))).offDiag)]
    · rw [sum_const_nat hF]
    · intro π _
      simp [hab]
  let T := (univ : Finset (Bits (k + m))).offDiag.filter fun q => pre q.1 = pre q.2
  have hP : (univ.filter fun π : Equiv.Perm (Bits (k + m)) => pre (π a) = pre (π b)).card = T.card * c2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Bits (k + m)) => (π a, π b)) (t := T)]
    · rw [← sum_const_nat (fun q hq => hF q (mem_filter.1 hq).1)]
      apply sum_congr rfl
      intro q hq
      congr 1
      ext π
      simp only [mem_filter, mem_univ, true_and, F]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩
        rw [← h] at hq; simpa [T] using (mem_filter.1 hq).2
    · intro π hπ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ
      simp [T, hπ, hab]
  have hTu : ∀ u : (Bits (k + m)), (T.filter fun q => q.1 = u).card + 1 = 2 ^ m := by
    intro u
    have h1 : (T.filter fun q => q.1 = u).card =
        ((univ.filter fun v : (Bits (k + m)) => pre v = pre u).erase u).card := by
      apply Finset.card_nbij' (fun q => q.2) (fun v => (u, v))
      · intro q hq
        simp only [coe_filter, mem_filter, mem_offDiag, mem_univ, true_and, T,
          Set.mem_ofPred_eq] at hq
        simp only [coe_erase, coe_filter, mem_univ, true_and, Set.mem_sdiff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff]
        obtain ⟨⟨hne, hpre⟩, rfl⟩ := hq
        exact ⟨hpre.symm, Ne.symm hne⟩
      · intro v hv
        simp only [coe_erase, coe_filter, mem_univ, true_and, Set.mem_sdiff, Set.mem_ofPred_eq,
          Set.mem_singleton_iff] at hv
        simp only [coe_filter, mem_filter, mem_offDiag, mem_univ, true_and, T,
          Set.mem_ofPred_eq]
        exact ⟨⟨Ne.symm hv.2, hv.1.symm⟩, trivial⟩
      · intro q hq
        simp only [coe_filter, mem_filter, T, Set.mem_ofPred_eq] at hq
        simp [← hq.2]
      · intro v _; rfl
    have h2 : (univ.filter fun v : (Bits (k + m)) => pre v = pre u).card = 2 ^ m := by
      rw [← card_bits m, ← card_univ]
      apply Finset.card_nbij' (fun v => suf v) (fun s => Fin.append (pre u) s)
      · intro v _; simp
      · intro s _; simp [pre_append]
      · intro v hv
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
        simp only
        rw [append_eq_iff]; exact ⟨hv, rfl⟩
      · intro s _; simp [suf_append]
    rw [h1, card_erase_add_one (by simp), h2]
  have hT : (T.card : ℝ) + 2 ^ (k + m) = 2 ^ (k + m) * 2 ^ m := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun q : (Bits (k + m)) × (Bits (k + m)) => q.1) (s := T)
      (t := univ) (by simp)
    have h' : T.card + Fintype.card (Bits (k + m)) = Fintype.card (Bits (k + m)) * 2 ^ m := by
      have hs : ∑ u : Bits (k + m), ((T.filter fun q => q.1 = u).card + 1) =
          ∑ _u : Bits (k + m), 2 ^ m := sum_congr rfl fun u _ => hTu u
      rw [sum_add_distrib, sum_const, sum_const, card_univ] at hs
      rw [this]
      simpa [mul_comm] using hs
    rw [card_bits] at h'
    exact_mod_cast h'
  have hoff : ((univ : Finset (Bits (k + m))).offDiag.card : ℝ) = 2 ^ (k + m) * 2 ^ (k + m) - 2 ^ (k + m) := by
    rw [offDiag_card, card_univ, card_bits, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  rw [hP, hK]
  push_cast
  rw [hoff]
  have hc2 : (0 : ℝ) ≤ c2 := Nat.cast_nonneg _
  have hT' : (T.card : ℝ) = 2 ^ (k + m) * 2 ^ m - 2 ^ (k + m) := by linarith
  rw [hT', pow_add]
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hm : (0 : ℝ) ≤ 2 ^ m := by positivity
  have hkm : (0 : ℝ) ≤ 2 ^ k * 2 ^ m := by positivity
  nlinarith [mul_nonneg (mul_nonneg hc2 hkm) (sub_nonneg.2 hk), mul_nonneg hc2 hm]

end Specific

section Main

variable (n r m : ℕ)

/-- `z ↦ z∥0^r`. -/
def iota : Bits n → Bits (n + r) := fun z => Fin.append z (zeros r)

/-- `z ↦ z∥0^{r+m}`. -/
def iota' : Bits n → Bits (n + r + m) := fun z => Fin.append (Fin.append z (zeros r)) (zeros m)

theorem iota'_inj : Injective (iota' n r m) := (inj_app0 _ m).comp (inj_app0 n r)

theorem lawD_zero (h : Bits n → Bits (n + r + m)) (hh : ¬ Injective fun z => pre (h z)) :
    lawD n r m h = 0 := by
  unfold lawD
  rw [Finset.card_eq_zero.2, Nat.cast_zero, mul_zero]
  rw [Finset.filter_eq_empty_iff]
  rintro ⟨f, π⟩ _ hp
  apply hh
  subst hp
  have : (fun z => pre (injD f π z)) = fun z => π (Fin.append z (zeros r)) := by
    funext z; simp [injD, pre_append]
  rw [this]
  exact π.injective.comp (inj_app0 n r)

theorem lawD_const (h : Bits n → Bits (n + r + m)) (hh : Injective fun z => pre (h z)) :
    lawD n r m h = ((Fintype.card (Bits n → Bits m) : ℝ) *
      Fintype.card (Equiv.Perm (Bits (n + r))))⁻¹ *
      (univ.filter fun π : Equiv.Perm (Bits (n + r)) => ∀ z, π (iota n r z) = iota n r z).card := by
  unfold lawD
  congr 2
  rw [← card_fiber_eq (iota n r) (fun z => pre (h z)) (iota n r) hh (inj_app0 n r)]
  apply Finset.card_nbij' (fun p => p.2) (fun π => (fun z => suf (h z), π))
  · rintro ⟨f, π⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    intro z
    have := congrFun hp z
    simp only [injD] at this
    exact (((append_eq_iff _ _ _).1 this).1).symm
  · intro π hπ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    funext z
    simp only [injD]
    rw [append_eq_iff]
    exact ⟨(hπ z).symm, rfl⟩
  · rintro ⟨f, π⟩ hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [Prod.mk.injEq, and_true]
    funext z
    have := congrFun hp z
    simp only [injD] at this
    exact ((append_eq_iff _ _ _).1 this).2
  · intro π _; rfl

theorem lawD_sum : ∑ h, lawD n r m h = 1 := by
  unfold lawD
  rw [← mul_sum]
  have := sum_fiber_card (fun p : (Bits n → Bits m) × Equiv.Perm (Bits (n + r)) => injD p.1 p.2)
  rw [this, Fintype.card_prod]
  push_cast
  have h1 : (Fintype.card (Bits n → Bits m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (Fintype.card (Equiv.Perm (Bits (n + r))) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem lawD'_nonneg (h : Bits n → Bits (n + r + m)) : 0 ≤ lawD' n r m h := by
  unfold lawD'; positivity

theorem lawD'_sum : ∑ h, lawD' n r m h = 1 := by
  unfold lawD'
  rw [← mul_sum]
  have := sum_fiber_card (fun π : Equiv.Perm (Bits (n + r + m)) => injD' π)
  rw [this]
  have h2 : (Fintype.card (Equiv.Perm (Bits (n + r + m))) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem lawD'_const (h : Bits n → Bits (n + r + m)) (hh : Injective h) :
    lawD' n r m h = (Fintype.card (Equiv.Perm (Bits (n + r + m))) : ℝ)⁻¹ *
      (univ.filter fun π : Equiv.Perm (Bits (n + r + m)) =>
        ∀ z, π (iota' n r m z) = iota' n r m z).card := by
  unfold lawD'
  congr 2
  rw [← card_fiber_eq (iota' n r m) h (iota' n r m) hh (iota'_inj n r m)]
  congr 1
  apply filter_congr
  intro π _
  rw [funext_iff]
  rfl

theorem target_eq : (2 : ℝ) ^ ((n : ℤ) - r - 1) * (2 * 2 ^ (n + r)) = 2 ^ n * 2 ^ n := by
  rw [zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, zpow_one,
    pow_add]
  field_simp

end Main

end QPRC710

open QPRC710 in
theorem solution (n r m : ℕ) :
    (1 / 2 : ℝ) * ∑ h : QuantumPRC.Bits n → QuantumPRC.Bits (n + r + m),
        |QuantumPRC.lawD n r m h - QuantumPRC.lawD' n r m h| ≤
      (2 : ℝ) ^ ((n : ℤ) - r - 1) := by
  classical
  set S : Finset (QuantumPRC.Bits n → QuantumPRC.Bits (n + r + m)) :=
    univ.filter fun h => Injective fun z => pre (h z) with hS
  refine (sd_le S (QuantumPRC.lawD n r m) (QuantumPRC.lawD' n r m) _ _
    (fun h hh => lawD_const n r m h (mem_filter.1 hh).2)
    (fun h hh => lawD_zero n r m h (fun hi => hh (by simp [hS, hi])))
    (lawD_sum n r m) (lawD'_nonneg n r m) (lawD'_sum n r m)
    (fun h hh => lawD'_const n r m h (Injective.of_comp (f := pre) (mem_filter.1 hh).2))).trans ?_
  set K : ℝ := (Fintype.card (Equiv.Perm (QuantumPRC.Bits (n + r + m))) : ℝ) with hK
  have hKpos : 0 < K := by rw [hK]; exact_mod_cast Fintype.card_pos
  let g : Equiv.Perm (QuantumPRC.Bits (n + r + m)) → QuantumPRC.Bits n → QuantumPRC.Bits (n + r) :=
    fun π z => pre (π (iota' n r m z))
  have hbad : ∑ h ∈ Sᶜ, QuantumPRC.lawD' n r m h =
      K⁻¹ * (univ.filter fun π => ¬ Injective (g π)).card := by
    unfold QuantumPRC.lawD'
    rw [← mul_sum]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    apply filter_congr
    intro π _
    simp [hS, g, QuantumPRC.injD', iota']
  rw [hbad]
  have hU := union_bound g
  have hpair : ∀ q ∈ (univ : Finset (QuantumPRC.Bits n)).offDiag,
      ((univ.filter fun π => g π q.1 = g π q.2).card : ℝ) * 2 ^ (n + r) ≤ K := by
    intro q hq
    simp only [mem_offDiag, mem_univ, true_and] at hq
    exact pair_bound (n + r) m _ _ (fun he => hq (iota'_inj n r m he))
  have hsum : (2 * ((univ.filter fun π => ¬ Injective (g π)).card : ℝ)) * 2 ^ (n + r) ≤
      ((univ : Finset (QuantumPRC.Bits n)).offDiag.card : ℝ) * K := by
    have h1 : (2 * ((univ.filter fun π => ¬ Injective (g π)).card : ℝ)) ≤
        ∑ q ∈ (univ : Finset (QuantumPRC.Bits n)).offDiag,
          ((univ.filter fun π => g π q.1 = g π q.2).card : ℝ) := by
      exact_mod_cast hU
    calc (2 * ((univ.filter fun π => ¬ Injective (g π)).card : ℝ)) * 2 ^ (n + r)
        ≤ (∑ q ∈ (univ : Finset (QuantumPRC.Bits n)).offDiag,
          ((univ.filter fun π => g π q.1 = g π q.2).card : ℝ)) * 2 ^ (n + r) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ∑ q ∈ (univ : Finset (QuantumPRC.Bits n)).offDiag,
          ((univ.filter fun π => g π q.1 = g π q.2).card : ℝ) * 2 ^ (n + r) := sum_mul _ _ _
      _ ≤ ∑ _q ∈ (univ : Finset (QuantumPRC.Bits n)).offDiag, K := sum_le_sum hpair
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hoff : ((univ : Finset (QuantumPRC.Bits n)).offDiag.card : ℝ) ≤ 2 ^ n * 2 ^ n := by
    have : (univ : Finset (QuantumPRC.Bits n)).offDiag.card ≤ 2 ^ n * 2 ^ n := by
      rw [offDiag_card, card_univ, card_bits]; exact Nat.sub_le _ _
    exact_mod_cast this
  have hT := target_eq n r
  set B : ℝ := ((univ.filter fun π => ¬ Injective (g π)).card : ℝ)
  set T : ℝ := (2 : ℝ) ^ ((n : ℤ) - r - 1)
  have hA : (0 : ℝ) < 2 * 2 ^ (n + r) := by positivity
  have hBK : B * (2 * 2 ^ (n + r)) ≤ (T * K) * (2 * 2 ^ (n + r)) := by
    have := mul_le_mul_of_nonneg_right hoff hKpos.le
    calc B * (2 * 2 ^ (n + r)) = 2 * B * 2 ^ (n + r) := by ring
      _ ≤ _ := hsum.trans this
      _ = (T * (2 * 2 ^ (n + r))) * K := by rw [hT]
      _ = _ := by ring
  have := le_of_mul_le_mul_right hBK hA
  rw [inv_mul_le_iff₀ hKpos]
  linarith [this, mul_comm T K]
