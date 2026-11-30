-- Prove2me | solution 1 for UniversalNonstochastic.Main.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:28:26.510309+00:00
-- url     : https://prove2.me/submissions/e649dc9c-db28-4cc2-8f7a-a20556554907

import Mathlib
import Definitions.hex_61.hex_9e.Def_UniversalNonstochastic_Main_UniversalMeasure
import Definitions.hex_bc.hex_bf.Def_UniversalNonstochastic_Main_Complexity
import Definitions.hex_f0.hex_76.Def_UniversalNonstochastic_Main_Stochasticity
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
def bval : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0
theorem bval_cons (b : Bool) (l : List Bool) : bval (b :: l) = 2 * bval l + (if b then 1 else 0) := rfl
theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  induction l with
  | nil => simp [bval]
  | cons b l ih =>
    rw [bval_cons, List.length_cons, pow_succ]
    split_ifs <;> omega
theorem exists_bits (s d : ℕ) (h : d < 2 ^ s) : ∃ l : List Bool, l.length = s ∧ bval l = d := by
  induction s generalizing d with
  | zero => exact ⟨[], rfl, by simp at h; simp [bval, h]⟩
  | succ s ih =>
    obtain ⟨l, hl, hv⟩ := ih (d / 2) (by rw [pow_succ] at h; omega)
    refine ⟨(d % 2 == 1) :: l, by simp [hl], ?_⟩
    rw [bval_cons, hv]
    rcases Nat.mod_two_eq_zero_or_one d with h2 | h2 <;> simp [h2] <;> omega
theorem primrec_bval : Primrec bval := by
  have h : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) => 2 * p.2 + (if p.1 then 1 else 0)) := by
    refine Primrec₂.mk ?_
    refine Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) ?_
    exact Primrec.ite (PrimrecPred.of_eq (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true)) (by simp))
      (Primrec.const 1) (Primrec.const 0)
  have := Primrec.list_foldr (f := fun l : List Bool => l) (g := fun _ => (0 : ℕ)) Primrec.id (Primrec.const 0) h
  exact this.of_eq (fun l => rfl)
theorem primrec_log2 : Primrec (fun n : ℕ => Nat.log 2 n) := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hrel : PrimrecRel (fun (n k : ℕ) => 2 ^ k ≤ n) :=
    Primrec.nat_le.comp (hpow.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  have h2 := Primrec.nat_findGreatest (f := fun n : ℕ => n) Primrec.id hrel
  refine h2.of_eq (fun n => ?_)
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Nat.log_lt_self 2 hn.ne').le
  · intro h0
    have hn : n ≠ 0 := by intro hn; subst hn; simp at h0
    exact Nat.pow_log_le_self 2 hn
  · intro k hk _ hle
    have hn : n ≠ 0 := by intro hn; subst hn; simp at hle
    have := (Nat.le_log_iff_pow_le (by norm_num) hn).2 hle
    omega
def lenOf (y : ℕ) : ℕ := ((Encodable.decode y : Option (List ℕ)).map List.length).getD 0
theorem primrec_lenOf : Primrec lenOf := by
  unfold lenOf
  exact Primrec.option_getD.comp (Primrec.option_map Primrec.decode (Primrec.list_length.comp Primrec.snd).to₂)
    (Primrec.const 0)
theorem lenOf_setCode (Ω : Finset ℕ+) : lenOf (setCode Ω) = Ω.card := by
  simp [lenOf, setCode, Finset.length_sort]
def sortedList (Ω : Finset ℕ+) : List ℕ := (Ω.sort (· ≤ ·)).map fun a : ℕ+ => (a : ℕ)
theorem setCode_eq (Ω : Finset ℕ+) : setCode Ω = Encodable.encode (sortedList Ω) := rfl
theorem sortedList_length (Ω : Finset ℕ+) : (sortedList Ω).length = Ω.card := by
  simp [sortedList, Finset.length_sort]
theorem exists_idx (Ω : Finset ℕ+) (ω : ℕ+) (h : ω ∈ Ω) :
    ∃ i, i < Ω.card ∧ (sortedList Ω)[i]? = some (ω : ℕ) := by
  have hm : ω ∈ Ω.sort (· ≤ ·) := (Finset.mem_sort _).2 h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  refine ⟨i, ?_, ?_⟩
  · have := (List.getElem?_eq_some_iff.1 hi).1
    simpa [Finset.length_sort] using this
  · simp [sortedList, hi]
theorem setCode_singleton (ω : ℕ+) : setCode {ω} = Encodable.encode ([(ω : ℕ)] : List ℕ) := by
  simp [setCode, Finset.sort_singleton]
theorem descLen_le_length {D : Decoder} {x y : ℕ} {p : List Bool} (h : x ∈ D (p, y)) :
    descLen D x y ≤ (p.length : ℕ∞) := by
  exact iInf₂_le p h
theorem exists_of_descLen_ne_top {D : Decoder} {x y : ℕ} (h : descLen D x y ≠ ⊤) :
    ∃ p, x ∈ D (p, y) ∧ (p.length : ℕ∞) = descLen D x y := by
  obtain ⟨p, hp⟩ := ENat.exists_eq_iInf (fun p : List Bool => ⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞))
  by_cases hx : x ∈ D (p, y)
  · refine ⟨p, hx, ?_⟩
    have : (⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞)) = p.length := by simp [hx]
    rw [← this, hp]; rfl
  · exfalso; apply h
    have : (⨅ (_ : x ∈ D (p, y)), (p.length : ℕ∞)) = ⊤ := by simp [hx]
    rw [this] at hp
    unfold descLen; rw [← hp]
theorem exists_of_descLen_le {D : Decoder} {x y : ℕ} {n : ℕ} (h : descLen D x y ≤ (n : ℕ∞)) :
    ∃ p, x ∈ D (p, y) ∧ p.length ≤ n := by
  have hne : descLen D x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨p, hp, hl⟩ := exists_of_descLen_ne_top hne
  exact ⟨p, hp, by rw [← hl] at h; exact_mod_cast h⟩
theorem w_nonneg (m : UniversalSemimeasure) (n : ℕ+) : 0 ≤ m.w n := m.isSemimeasure.1 n
theorem summable_indicator (m : UniversalSemimeasure) (A : Set ℕ+) : Summable (A.indicator m.w) := by
  refine summable_of_sum_le (c := 1) (fun n => Set.indicator_nonneg (fun i _ => w_nonneg m i) n) (fun u => ?_)
  calc ∑ x ∈ u, A.indicator m.w x ≤ ∑ x ∈ u, m.w x :=
        Finset.sum_le_sum (fun i _ => Set.indicator_le_self' (fun j _ => w_nonneg m j) i)
    _ ≤ 1 := m.isSemimeasure.2 u
theorem mass_nonneg (m : UniversalSemimeasure) (A : Set ℕ+) : 0 ≤ mass m A := by
  exact tsum_nonneg (fun n => Set.indicator_nonneg (fun i _ => w_nonneg m i) n)
theorem mass_mono (m : UniversalSemimeasure) {A B : Set ℕ+} (h : A ⊆ B) : mass m A ≤ mass m B := by
  exact Summable.tsum_le_tsum (fun n => Set.indicator_le_indicator_of_subset h (fun i => w_nonneg m i) n)
    (summable_indicator m A) (summable_indicator m B)
theorem mass_le_one (m : UniversalSemimeasure) (A : Set ℕ+) : mass m A ≤ 1 := by
  refine (summable_indicator m A).tsum_le_of_sum_le (fun u => ?_)
  calc ∑ x ∈ u, A.indicator m.w x ≤ ∑ x ∈ u, m.w x :=
        Finset.sum_le_sum (fun i _ => Set.indicator_le_self' (fun j _ => w_nonneg m j) i)
    _ ≤ 1 := m.isSemimeasure.2 u
theorem sum_le_mass (m : UniversalSemimeasure) (A : Set ℕ+) (s : Finset ℕ+) (hs : ∀ i ∈ s, i ∈ A) :
    ∑ i ∈ s, m.w i ≤ mass m A := by
  have : ∑ i ∈ s, m.w i = ∑ i ∈ s, A.indicator m.w i :=
    Finset.sum_congr rfl (fun i hi => (Set.indicator_of_mem (hs i hi) _).symm)
  rw [this]
  exact (summable_indicator m A).sum_le_tsum s (fun i _ => Set.indicator_nonneg (fun j _ => w_nonneg m j) i)
theorem mass_le_of_sum_le (m : UniversalSemimeasure) (A : Set ℕ+) (C : ℝ)
    (h : ∀ s : Finset ℕ+, (∀ i ∈ s, i ∈ A) → ∑ i ∈ s, m.w i ≤ C) : mass m A ≤ C := by
  classical
  refine (summable_indicator m A).tsum_le_of_sum_le (fun u => ?_)
  have : ∑ x ∈ u, A.indicator m.w x = ∑ x ∈ u.filter (· ∈ A), m.w x := by
    rw [Finset.sum_filter]; rfl
  rw [this]
  exact h _ (fun i hi => (Finset.mem_filter.1 hi).2)
theorem tail_antitone (m : UniversalSemimeasure) : Antitone (tail m) := by
  intro a b hab
  exact mass_mono m (fun n (hn : b < ((n : ℕ) : ℝ)) => show a < ((n : ℕ) : ℝ) from lt_of_le_of_lt hab hn)
theorem tail_eq_mass (m : UniversalSemimeasure) (t : ℕ) :
    tail m (t : ℝ) = mass m {n : ℕ+ | t < (n : ℕ)} := by
  unfold tail
  congr 1
  ext n
  simp
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
open Encodable
namespace UniversalNonstochastic.Main
namespace UNAux
theorem comp_primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow
theorem int_encode_ofNat (n : ℕ) : encode ((n : ℤ)) = 2 * n := by
  show Equiv.intEquivNat (n : ℤ) = 2 * n
  rfl
theorem int_encode_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  show Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  rfl
theorem comp_pnat_encode (n : ℕ+) : encode n = (n : ℕ) - 1 := by
  show Equiv.pnatEquivNat n = (n : ℕ) - 1
  simp [Equiv.pnatEquivNat, PNat.natPred]
def mulPowEnc (E k : ℕ) : ℕ :=
  if E % 2 = 0 then 2 * (E / 2 * 2 ^ k) else 2 * ((E / 2 + 1) * 2 ^ k - 1) + 1
theorem encode_mul_pow (z : ℤ) (k : ℕ) : encode (z * 2 ^ k) = mulPowEnc (encode z) k := by
  rcases z with n | n
  · have : (Int.ofNat n * 2 ^ k : ℤ) = ((n * 2 ^ k : ℕ) : ℤ) := by push_cast; rfl
    rw [this, int_encode_ofNat]
    show _ = mulPowEnc (encode ((n:ℤ))) k
    rw [int_encode_ofNat]; simp [mulPowEnc]
  · have hp : 1 ≤ (n + 1) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : (Int.negSucc n * 2 ^ k : ℤ) = Int.negSucc ((n + 1) * 2 ^ k - 1) := by
      rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast [Nat.cast_sub hp]; ring
    rw [this, int_encode_negSucc, int_encode_negSucc]
    have h2 : (2 * n + 1) / 2 = n := by omega
    have h3 : (2 * n + 1) % 2 = 1 := by omega
    simp [mulPowEnc, h2, h3]
theorem primrec_mulPowEnc : Primrec₂ mulPowEnc := by
  unfold mulPowEnc
  refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)) ?_ ?_
  · exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)) (comp_primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
  · exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.nat_div.comp Primrec.fst (Primrec.const 2))) (comp_primrec_nat_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 1)))
theorem primrec_int_mul_pow : Primrec (fun p : ℤ × ℕ => p.1 * 2 ^ p.2) := by
  refine Primrec.encode_iff.1 ?_
  refine (primrec_mulPowEnc.comp (Primrec.encode.comp Primrec.fst) Primrec.snd).of_eq ?_
  intro p; rw [encode_mul_pow]
theorem primrecPred_int_lt_nat : PrimrecPred (fun p : ℤ × ℕ => p.1 < (p.2 : ℤ)) := by
  have h : PrimrecPred (fun p : ℤ × ℕ => encode p.1 % 2 = 1 ∨ encode p.1 / 2 < p.2) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)) (Primrec.const 1)).or
      (Primrec.nat_lt.comp (Primrec.nat_div.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2)) Primrec.snd)
  refine h.of_eq ?_
  rintro ⟨z, n⟩
  rcases z with a | a
  · show encode ((a:ℤ)) % 2 = 1 ∨ encode ((a:ℤ)) / 2 < n ↔ (a:ℤ) < (n:ℤ)
    rw [int_encode_ofNat]; omega
  · rw [int_encode_negSucc]; simp only
    constructor
    · intro _; have := Int.negSucc_lt_zero a; omega
    · intro _; left; omega
theorem comp_primrec_pnat_val : Primrec (fun n : ℕ+ => (n : ℕ)) := by
  refine (Primrec.succ.comp Primrec.encode).of_eq ?_
  intro n; rw [comp_pnat_encode]; have := n.pos; omega
theorem REPred_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop} (hp : REPred p)
    {f : α → β} (hf : Computable f) : REPred (fun a => p (f a)) := by
  unfold REPred at *
  exact hp.comp hf
theorem computable_int_mul_pow : Computable (fun p : ℤ × ℕ => p.1 * 2 ^ p.2) :=
  primrec_int_mul_pow.to_comp
theorem computablePred_int_lt_nat : ComputablePred (fun p : ℤ × ℕ => p.1 < (p.2 : ℤ)) :=
  primrecPred_int_lt_nat.computablePred
theorem ratVal_mul_pow_lt_iff (a : ℤ) (b k : ℕ) (M : ℝ) :
    ratVal (a * 2 ^ k, b) < M ↔ ratVal (a, b) < M * (1 / 2 : ℝ) ^ k := by
  unfold ratVal
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, one_div, inv_pow]
  rw [div_lt_iff₀ hb, div_lt_iff₀ hb, ← div_eq_mul_inv, div_mul_eq_mul_div, lt_div_iff₀ hk]
theorem transfer (m : UniversalSemimeasure) (h : ℕ+ → ℕ+) (e : ℕ+ → ℕ)
    (hh : Computable h) (he : Computable e)
    (hfib : ∀ (k : ℕ+) (s : Finset ℕ+), ∑ i ∈ s.filter (fun i => h i = k), (1 / 2 : ℝ) ^ (e i) ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a * (m.w (h i) * (1 / 2 : ℝ) ^ (e i)) ≤ m.w i := by
  have hsemi : IsSemimeasure (fun i => m.w (h i) * (1 / 2 : ℝ) ^ (e i)) := by
    refine ⟨fun n => mul_nonneg (w_nonneg m _) (by positivity), fun s => ?_⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := s.image h)
      (fun i hi => Finset.mem_image_of_mem h hi)]
    calc ∑ k ∈ s.image h, ∑ i ∈ s with h i = k, m.w (h i) * (1 / 2 : ℝ) ^ (e i)
        = ∑ k ∈ s.image h, m.w k * ∑ i ∈ s with h i = k, (1 / 2 : ℝ) ^ (e i) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.1 hi).2]
      _ ≤ ∑ k ∈ s.image h, m.w k := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc m.w k * _ ≤ m.w k * 1 := mul_le_mul_of_nonneg_left (hfib k s) (w_nonneg m k)
            _ = m.w k := mul_one _
      _ ≤ 1 := m.isSemimeasure.2 _
  have hlsc : IsLowerSemicomputable (fun i => m.w (h i) * (1 / 2 : ℝ) ^ (e i)) := by
    unfold IsLowerSemicomputable
    have hf : Computable (fun p : ℕ+ × (ℤ × ℕ) => (h p.1, (p.2.1 * 2 ^ (e p.1), p.2.2))) :=
      (hh.comp Computable.fst).pair
        ((computable_int_mul_pow.comp ((Computable.fst.comp Computable.snd).pair
          (he.comp Computable.fst))).pair (Computable.snd.comp Computable.snd))
    refine (REPred_comp m.lowerSemicomputable hf).of_eq ?_
    rintro ⟨i, a, b⟩
    exact ratVal_mul_pow_lt_iff a b (e i) (m.w (h i))
  exact m.universal _ hsemi hlsc
theorem sum_half_pow_pnat_le (s : Finset ℕ+) : ∑ i ∈ s, (1 / 2 : ℝ) ^ (i : ℕ) ≤ 1 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ s, (i : ℕ) < N + 1 :=
    ⟨∑ i ∈ s, (i : ℕ), fun i hi => Nat.lt_succ_of_le (Finset.single_le_sum (by simp) hi)⟩
  have hinj : Set.InjOn (fun i : ℕ+ => (i : ℕ)) s := fun a _ b _ hab => PNat.coe_injective hab
  rw [← Finset.sum_image (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) hinj]
  calc ∑ n ∈ s.image (fun i : ℕ+ => (i : ℕ)), (1 / 2 : ℝ) ^ n
      ≤ ∑ n ∈ Finset.Ico 1 (N + 1), (1 / 2 : ℝ) ^ n := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
        exact Finset.mem_Ico.2 ⟨i.pos, hN i hi⟩
    _ = ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]; simp [add_comm]
    _ = (1 / 2) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_; ring
    _ ≤ (1 / 2) * 2 := by
        gcongr; exact sum_geometric_two_le N
    _ = 1 := by norm_num
theorem w_pos (m : UniversalSemimeasure) (n : ℕ+) : 0 < m.w n := by
  have hsemi : IsSemimeasure (fun i : ℕ+ => (1 / 2 : ℝ) ^ (i : ℕ)) :=
    ⟨fun _ => by positivity, sum_half_pow_pnat_le⟩
  have hlsc : IsLowerSemicomputable (fun i : ℕ+ => (1 / 2 : ℝ) ^ (i : ℕ)) := by
    unfold IsLowerSemicomputable
    have hf : Computable (fun p : ℕ+ × (ℤ × ℕ) => (p.2.1 * 2 ^ (p.1 : ℕ), p.2.2 + 1)) :=
      (computable_int_mul_pow.comp ((Computable.fst.comp Computable.snd).pair
          (comp_primrec_pnat_val.to_comp.comp Computable.fst))).pair
        (Computable.succ.comp (Computable.snd.comp Computable.snd))
    refine (REPred_comp computablePred_int_lt_nat.to_re hf).of_eq ?_
    rintro ⟨i, a, b⟩
    simp only
    have := ratVal_mul_pow_lt_iff a b (i : ℕ) 1
    rw [one_mul] at this
    rw [← this]
    unfold ratVal
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hb, one_mul]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  obtain ⟨a, ha, hle⟩ := m.universal _ hsemi hlsc
  exact lt_of_lt_of_le (mul_pos ha (by positivity)) (hle n)
theorem tail_pos (m : UniversalSemimeasure) (t : ℝ) : 0 < tail m t := by
  obtain ⟨k, hk⟩ := exists_nat_gt t
  let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have hn : t < ((n : ℕ) : ℝ) := by
    show t < ((k + 1 : ℕ) : ℝ); push_cast; linarith
  unfold tail
  calc 0 < m.w n := w_pos m n
    _ = ∑ i ∈ ({n} : Finset ℕ+), m.w i := by simp
    _ ≤ _ := sum_le_mass m _ _ (by intro i hi; rw [Finset.mem_singleton.1 hi]; exact hn)
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
theorem kraft_aux (n : ℕ) : ∀ S : Finset (List Bool), (∀ p ∈ S, p.length ≤ n) →
    (∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) → ∑ p ∈ S, (1 / 2 : ℝ) ^ p.length ≤ 1 := by
  induction n with
  | zero =>
    intro S hlen _
    have hS : S ⊆ {[]} := by
      intro p hp; have := hlen p hp; simp at this; simp [this]
    calc ∑ p ∈ S, (1 / 2 : ℝ) ^ p.length ≤ ∑ p ∈ ({[]} : Finset (List Bool)), (1 / 2 : ℝ) ^ p.length :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | succ n ih =>
    intro S hlen hS
    by_cases h0 : [] ∈ S
    · have : S = {[]} := by
        ext p; constructor
        · intro hp; exact Finset.mem_singleton.2 (hS [] h0 p hp List.nil_prefix).symm
        · intro hp; rw [Finset.mem_singleton.1 hp]; exact h0
      subst this; simp
    · classical
      have hinj : ∀ b : Bool, Set.InjOn (List.cons b) (List.cons b ⁻¹' ↑S) :=
        fun b => (List.cons_injective).injOn
      let f : List Bool → ℝ := fun p => (1 / 2 : ℝ) ^ p.length
      have hsplit : ∑ p ∈ S, f p = ∑ p ∈ S, (if p.head? = some false then f p else 0) +
          ∑ p ∈ S, (if p.head? = some true then f p else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        rcases p with _ | ⟨b, q⟩
        · exact absurd hp h0
        · cases b <;> simp
      have hb : ∀ b : Bool, ∑ p ∈ S, (if p.head? = some b then f p else 0) =
          (1 / 2 : ℝ) * ∑ q ∈ S.preimage (List.cons b) (hinj b), f q := by
        intro b
        rw [← Finset.sum_preimage (List.cons b) S (hinj b) (fun p => if p.head? = some b then f p else 0)]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          simp [f, pow_succ]
        · intro p _ hp
          rcases p with _ | ⟨b', q⟩
          · simp
          · have : b' ≠ b := fun h => hp ⟨q, by rw [h]⟩
            simp [this]
      have hle : ∀ b : Bool, ∑ q ∈ S.preimage (List.cons b) (hinj b), f q ≤ 1 := by
        intro b
        apply ih
        · intro q hq
          have := hlen _ (Finset.mem_preimage.1 hq); simp at this; omega
        · intro p hp q hq hpq
          have := hS _ (Finset.mem_preimage.1 hp) _ (Finset.mem_preimage.1 hq) (List.cons_prefix_cons.2 ⟨rfl, hpq⟩)
          exact List.cons_injective this
      show ∑ p ∈ S, f p ≤ 1
      rw [hsplit, hb false, hb true]
      linarith [hle false, hle true]
theorem kraft_finset (S : Finset (List Bool)) (hS : ∀ p ∈ S, ∀ q ∈ S, p <+: q → p = q) :
    ∑ p ∈ S, (1 / 2 : ℝ) ^ p.length ≤ 1 := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ p ∈ S, p.length ≤ n :=
    ⟨S.sup List.length, fun p hp => Finset.le_sup (f := List.length) hp⟩
  exact kraft_aux n S hn hS
theorem kraft_K (U : OptimalPrefixDecoder) (y : ℕ) (I : Finset ℕ) (hI : ∀ x ∈ I, U.K x y ≠ ⊤) :
    ∑ x ∈ I, (1 / 2 : ℝ) ^ (U.K x y).toNat ≤ 1 := by
  classical
  have hc : ∀ x, ∃ p : List Bool, x ∈ I → (x ∈ U.dec (p, y) ∧ (p.length : ℕ∞) = U.K x y) := by
    intro x
    by_cases hx : x ∈ I
    · obtain ⟨p, hp⟩ := exists_of_descLen_ne_top (hI x hx)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨[], fun h => absurd h hx⟩
  choose P hP using hc
  have h1 : ∑ x ∈ I, (1 / 2 : ℝ) ^ (U.K x y).toNat = ∑ x ∈ I, (1 / 2 : ℝ) ^ (P x).length := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← (hP x hx).2]; simp
  have hinj : Set.InjOn P I := by
    intro x hx x' hx' hxx
    have a := (hP x hx).1
    have b := (hP x' hx').1
    rw [hxx] at a
    exact Part.mem_unique a b
  rw [h1, ← Finset.sum_image (f := fun p : List Bool => (1 / 2 : ℝ) ^ p.length) hinj]
  apply kraft_finset
  intro p hp q hq hpq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hq
  exact U.prefixFree y _ _ (Part.dom_iff_mem.2 ⟨x, (hP x hx).1⟩) (Part.dom_iff_mem.2 ⟨x', (hP x' hx').1⟩) hpq
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
def sdOpt (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) (py : List Bool × ℕ) : Option ℕ :=
  let p := py.1
  let y := py.2
  let s := (p.takeWhile id).length
  let r' := p.drop (s + 1)
  let d := bval (r'.take s)
  let rest := r'.drop s
  if s < p.length ∧ s ≤ r'.length ∧ rest.length = f d y then some (g d rest y) else none
def sdDec (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) : Decoder := fun py => (sdOpt f g py : Part ℕ)
theorem tw_append (p t : List Bool) (h : (p.takeWhile id).length < p.length) :
    (p ++ t).takeWhile id = p.takeWhile id := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [List.cons_append, List.takeWhile_cons, id, if_true, List.length_cons] at h ⊢
      rw [ih (by omega)]
theorem tw_rep (s : ℕ) (l : List Bool) :
    (List.replicate s true ++ false :: l).takeWhile id = List.replicate s true := by
  induction s with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]
theorem comp_ite {α σ : Type*} [Primcodable α] [Primcodable σ] {c : α → Prop} [DecidablePred c]
    {f g : α → σ} (hc : Computable fun a => decide (c a)) (hf : Computable f) (hg : Computable g) :
    Computable fun a => if c a then f a else g a :=
  (Computable.cond hc hf hg).of_eq fun a => by by_cases h : c a <;> simp [h]
theorem comp_dec_le {α : Type*} [Primcodable α] {a b : α → ℕ} (ha : Computable a)
    (hb : Computable b) : Computable fun x => decide (a x ≤ b x) :=
  (Primrec.nat_le.decide.to_comp).comp ha hb
theorem comp_dec_lt {α : Type*} [Primcodable α] {a b : α → ℕ} (ha : Computable a)
    (hb : Computable b) : Computable fun x => decide (a x < b x) :=
  (Primrec.nat_lt.decide.to_comp).comp ha hb
theorem comp_dec_eq {α : Type*} [Primcodable α] {a b : α → ℕ} (ha : Computable a)
    (hb : Computable b) : Computable fun x => decide (a x = b x) :=
  (Primrec.eq.decide.to_comp).comp ha hb
theorem comp_and {α : Type*} [Primcodable α] {a b : α → Bool} (ha : Computable a)
    (hb : Computable b) : Computable fun x => (a x && b x) :=
  Primrec.and.to_comp.comp ha hb
theorem sdOpt_some {f : ℕ → ℕ → ℕ} {g : ℕ → List Bool → ℕ → ℕ} {py : List Bool × ℕ} {x : ℕ}
    (h : sdOpt f g py = some x) :
    (py.1.takeWhile id).length < py.1.length ∧
      (py.1.takeWhile id).length ≤ (py.1.drop ((py.1.takeWhile id).length + 1)).length ∧
      ((py.1.drop ((py.1.takeWhile id).length + 1)).drop (py.1.takeWhile id).length).length =
        f (bval ((py.1.drop ((py.1.takeWhile id).length + 1)).take (py.1.takeWhile id).length)) py.2 := by
  unfold sdOpt at h
  dsimp only at h
  split_ifs at h with hc
  exact hc
theorem sdDec_dom {f : ℕ → ℕ → ℕ} {g : ℕ → List Bool → ℕ → ℕ} {py : List Bool × ℕ}
    (h : (sdDec f g py).Dom) : ∃ x, sdOpt f g py = some x := by
  unfold sdDec at h
  cases hh : sdOpt f g py with
  | none => rw [hh] at h; exact absurd h (by simp)
  | some x => exact ⟨x, rfl⟩
theorem sdDec_partrec (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) (hf : Computable₂ f)
    (hg : Computable (fun x : ℕ × List Bool × ℕ => g x.1 x.2.1 x.2.2)) : Partrec (sdDec f g) := by
  refine Computable.ofOption ?_
  have hs : Computable fun py : List Bool × ℕ => (py.1.takeWhile id).length :=
    Primrec.list_length.to_comp.comp ((Primrec.list_takeWhile Primrec.id).to_comp.comp Computable.fst)
  have hr' : Computable fun py : List Bool × ℕ => py.1.drop ((py.1.takeWhile id).length + 1) :=
    Primrec.list_drop.to_comp.comp (Computable.succ.comp hs) Computable.fst
  have hd : Computable fun py : List Bool × ℕ =>
      bval ((py.1.drop ((py.1.takeWhile id).length + 1)).take (py.1.takeWhile id).length) :=
    primrec_bval.to_comp.comp (Primrec.list_take.to_comp.comp hs hr')
  have hrest : Computable fun py : List Bool × ℕ =>
      (py.1.drop ((py.1.takeWhile id).length + 1)).drop (py.1.takeWhile id).length :=
    Primrec.list_drop.to_comp.comp hs hr'
  have hc := comp_and (comp_dec_lt hs (Primrec.list_length.to_comp.comp Computable.fst))
    (comp_and (comp_dec_le hs (Primrec.list_length.to_comp.comp hr'))
      (comp_dec_eq (Primrec.list_length.to_comp.comp hrest) (hf.comp hd Computable.snd)))
  have hsome : Computable fun py : List Bool × ℕ =>
      some (g (bval ((py.1.drop ((py.1.takeWhile id).length + 1)).take (py.1.takeWhile id).length))
        ((py.1.drop ((py.1.takeWhile id).length + 1)).drop (py.1.takeWhile id).length) py.2) :=
    Computable.option_some.comp (hg.comp (hd.pair (hrest.pair Computable.snd)))
  refine (Computable.cond hc hsome (Computable.const none)).of_eq fun py => ?_
  unfold sdOpt
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases h1 : (py.1.takeWhile id).length < py.1.length <;>
  by_cases h2 : (py.1.takeWhile id).length ≤ (py.1.drop ((py.1.takeWhile id).length + 1)).length <;>
  by_cases h3 : ((py.1.drop ((py.1.takeWhile id).length + 1)).drop (py.1.takeWhile id).length).length =
        f (bval ((py.1.drop ((py.1.takeWhile id).length + 1)).take (py.1.takeWhile id).length)) py.2 <;>
  simp [h1, h2, h3]
theorem sdDec_prefixFree (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) : IsPrefixFree (sdDec f g) := by
  intro y p q hp hq hpq
  obtain ⟨x, hx⟩ := sdDec_dom hp
  obtain ⟨x', hx'⟩ := sdDec_dom hq
  have Hp := sdOpt_some hx
  have Hq := sdOpt_some hx'
  simp only at Hp Hq
  obtain ⟨t, rfl⟩ := hpq
  set s := (p.takeWhile id).length with hsdef
  have hsq : ((p ++ t).takeWhile id).length = s := by rw [tw_append p t Hp.1]
  rw [hsq] at Hq
  have e1 : (p ++ t).drop (s + 1) = p.drop (s + 1) ++ t := List.drop_append_of_le_length (by omega)
  rw [e1] at Hq
  have e2 : (p.drop (s + 1) ++ t).take s = (p.drop (s + 1)).take s :=
    List.take_append_of_le_length Hp.2.1
  have e3 : (p.drop (s + 1) ++ t).drop s = (p.drop (s + 1)).drop s ++ t :=
    List.drop_append_of_le_length Hp.2.1
  rw [e2, e3] at Hq
  have ht : t.length = 0 := by
    have := Hq.2.2
    rw [List.length_append, ← Hp.2.2] at this
    omega
  simp [List.length_eq_zero_iff.1 ht]
theorem sdDec_mem (f : ℕ → ℕ → ℕ) (g : ℕ → List Bool → ℕ → ℕ) (s : ℕ) (db rest : List Bool) (y : ℕ)
    (hdb : db.length = s) (hrest : rest.length = f (bval db) y) :
    g (bval db) rest y ∈ sdDec f g (List.replicate s true ++ false :: (db ++ rest), y) := by
  have key : sdOpt f g (List.replicate s true ++ false :: (db ++ rest), y) =
      some (g (bval db) rest y) := by
    unfold sdOpt
    simp only [tw_rep, List.length_replicate]
    have e1 : (List.replicate s true ++ false :: (db ++ rest)).drop (s + 1) = db ++ rest := by
      have : List.replicate s true ++ false :: (db ++ rest) =
          (List.replicate s true ++ [false]) ++ (db ++ rest) := by simp
      rw [this, List.drop_left' (by simp)]
    rw [e1]
    have e2 : (db ++ rest).take s = db := by rw [← hdb]; simp
    have e3 : (db ++ rest).drop s = rest := by rw [← hdb]; simp
    rw [e2, e3, if_pos]
    refine ⟨by simp, by simp [hdb], hrest⟩
  unfold sdDec
  rw [key]
  simp
noncomputable def uCode (U : OptimalPrefixDecoder) : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.1 U.partrec)
noncomputable def compStep (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    (p : List Bool) (n : ℕ) : Option ℕ :=
  if n.unpair.2 ≤ p.length then
    (Nat.Partrec.Code.evaln n.unpair.1 (uCode U) (Encodable.encode (p.take n.unpair.2, (0 : ℕ)))).bind
      (fun z => if (p.drop n.unpair.2).length = f z then g z (p.drop n.unpair.2) else none)
  else none
noncomputable def compDec (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ) :
    Decoder := fun py => Nat.rfindOpt (compStep U f g py.1)
theorem uCode_eval (U : OptimalPrefixDecoder) :
    (uCode U).eval = fun n : ℕ => Part.bind (Encodable.decode (α := List Bool × ℕ) n)
      fun a => (U.dec a).map Encodable.encode :=
  Classical.choose_spec (Nat.Partrec.Code.exists_code.1 U.partrec)
theorem mem_U_of_evaln (U : OptimalPrefixDecoder) {k : ℕ} {q : List Bool} {z : ℕ}
    (h : z ∈ Nat.Partrec.Code.evaln k (uCode U) (Encodable.encode (q, (0 : ℕ)))) :
    z ∈ U.dec (q, 0) := by
  have := Nat.Partrec.Code.evaln_sound h
  rw [uCode_eval] at this
  simpa using this
theorem evaln_of_mem_U (U : OptimalPrefixDecoder) {q : List Bool} {z : ℕ} (h : z ∈ U.dec (q, 0)) :
    ∃ k, z ∈ Nat.Partrec.Code.evaln k (uCode U) (Encodable.encode (q, (0 : ℕ))) := by
  apply Nat.Partrec.Code.evaln_complete.1
  rw [uCode_eval]
  simpa using h
theorem compStep_spec (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    {p : List Bool} {n x : ℕ} (h : x ∈ compStep U f g p n) :
    ∃ i z, i ≤ p.length ∧ z ∈ U.dec (p.take i, 0) ∧ (p.drop i).length = f z ∧
      g z (p.drop i) = some x := by
  unfold compStep at h
  split_ifs at h with h1
  · rw [Option.mem_def, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h2⟩ := h
    split_ifs at h2 with h3
    exact ⟨_, z, h1, mem_U_of_evaln U hz, h3, h2⟩
  · simp at h
theorem halt_take_unique (U : OptimalPrefixDecoder) {p : List Bool} {i j zi zj : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (hzi : zi ∈ U.dec (p.take i, 0))
    (hzj : zj ∈ U.dec (p.take j, 0)) : i = j := by
  have key : ∀ {i j zi zj : ℕ}, i ≤ p.length → j ≤ p.length → zi ∈ U.dec (p.take i, 0) →
      zj ∈ U.dec (p.take j, 0) → i ≤ j → i = j := by
    intro i j zi zj hi hj hzi hzj h
    have hpre : p.take i <+: p.take j := by
      rw [show p.take i = (p.take j).take i by rw [List.take_take, min_eq_left h]]
      exact List.take_prefix _ _
    have := U.prefixFree 0 _ _ (Part.dom_iff_mem.2 ⟨_, hzi⟩) (Part.dom_iff_mem.2 ⟨_, hzj⟩) hpre
    have := congrArg List.length this
    simp only [List.length_take] at this
    omega
  rcases le_total i j with h | h
  · exact key hi hj hzi hzj h
  · exact (key hj hi hzj hzi h).symm
theorem compStep_computable (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    (hf : Computable f) (hg : Computable₂ g) :
    Computable₂ fun (py : List Bool × ℕ) (n : ℕ) => compStep U f g py.1 n := by
  have hp : Computable fun a : (List Bool × ℕ) × ℕ => a.1.1 := Computable.fst.comp Computable.fst
  have hi : Computable fun a : (List Bool × ℕ) × ℕ => a.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hk : Computable fun a : (List Bool × ℕ) × ℕ => a.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have he1 : Computable fun a : (List Bool × ℕ) × ℕ =>
      Encodable.encode (a.1.1.take a.2.unpair.2, (0 : ℕ)) :=
    (Computable.encode (α := List Bool × ℕ)).comp
      ((Primrec.list_take.to_comp.comp hi hp).pair (Computable.const (0 : ℕ)))
  have he2 : Computable fun a : (List Bool × ℕ) × ℕ =>
      ((a.2.unpair.1, uCode U), Encodable.encode (a.1.1.take a.2.unpair.2, (0 : ℕ))) :=
    (hk.pair (Computable.const (uCode U))).pair he1
  have hev : Computable fun a : (List Bool × ℕ) × ℕ =>
      Nat.Partrec.Code.evaln a.2.unpair.1 (uCode U) (Encodable.encode (a.1.1.take a.2.unpair.2, (0 : ℕ))) :=
    by
      have h3 := Nat.Partrec.Code.primrec_evaln.to_comp.comp he2
      refine h3.of_eq ?_
      intro a
      dsimp only
  have hdrop : Computable fun a : (List Bool × ℕ) × ℕ => a.1.1.drop a.2.unpair.2 :=
    Primrec.list_drop.to_comp.comp hi hp
  have h2 : Computable₂ fun (a : (List Bool × ℕ) × ℕ) (z : ℕ) =>
      if (a.1.1.drop a.2.unpair.2).length = f z then g z (a.1.1.drop a.2.unpair.2) else none :=
    comp_ite (comp_dec_eq (Primrec.list_length.to_comp.comp (hdrop.comp Computable.fst))
        (hf.comp Computable.snd))
      (hg.comp Computable.snd (hdrop.comp Computable.fst)) (Computable.const none)
  have H := comp_ite (comp_dec_le hi (Primrec.list_length.to_comp.comp hp))
      (Computable.option_bind hev h2) (Computable.const none)
  exact H
theorem compDec_partrec (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    (hf : Computable f) (hg : Computable₂ g) : Partrec (compDec U f g) := by
  have H := Partrec.rfindOpt (compStep_computable U f g hf hg)
  exact H
theorem compDec_prefixFree (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ) :
    IsPrefixFree (compDec U f g) := by
  intro y p q hp hq hpq
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hp
  obtain ⟨x', hx'⟩ := Part.dom_iff_mem.1 hq
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hx
  obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec hx'
  obtain ⟨i, z, hi, hz, hlen, -⟩ := compStep_spec U f g hn
  obtain ⟨j, z', hj, hz', hlen', -⟩ := compStep_spec U f g hn'
  simp only at hi hj hz hz' hlen hlen'
  obtain ⟨t, rfl⟩ := hpq
  have hz2 : z ∈ U.dec ((p ++ t).take i, 0) := by rwa [List.take_append_of_le_length hi]
  have hij : i = j := halt_take_unique U (by simp; omega) hj hz2 hz'
  subst hij
  have hzz : z = z' := Part.mem_unique hz2 hz'
  subst hzz
  rw [List.drop_append_of_le_length hi, List.length_append, ← hlen] at hlen'
  have ht : t = [] := List.length_eq_zero_iff.1 (by omega)
  simp [ht]
theorem compDec_mem (U : OptimalPrefixDecoder) (f : ℕ → ℕ) (g : ℕ → List Bool → Option ℕ)
    {q : List Bool} {z : ℕ} (hq : z ∈ U.dec (q, 0)) (rest : List Bool) (hr : rest.length = f z)
    {x : ℕ} (hx : g z rest = some x) (y : ℕ) : x ∈ compDec U f g (q ++ rest, y) := by
  obtain ⟨k, hk⟩ := evaln_of_mem_U U hq
  have hstep : x ∈ compStep U f g (q ++ rest) (Nat.pair k q.length) := by
    unfold compStep
    simp only [Nat.unpair_pair, List.length_append, List.take_left, List.drop_left]
    rw [if_pos (by omega)]
    rw [Option.mem_def] at hk
    rw [hk]
    simp [hr, hx]
  have hdom : (compDec U f g (q ++ rest, y)).Dom := Nat.rfindOpt_dom.2 ⟨_, x, hstep⟩
  obtain ⟨x', hx'⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec hx'
  obtain ⟨i, z', hi, hz', -, hgx⟩ := compStep_spec U f g hn'
  have hq' : z ∈ U.dec ((q ++ rest).take q.length, 0) := by simpa using hq
  have hiq : i = q.length := halt_take_unique U hi (by simp) hz' hq'
  subst hiq
  have hzz : z' = z := Part.mem_unique hz' hq'
  subst hzz
  simp only [List.drop_left] at hgx
  rw [hx] at hgx
  cases hgx
  exact hx'
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
namespace Kern
theorem primrec_succPNat' : Primrec Nat.succPNat :=
  (Primrec.ofNat ℕ+).of_eq fun _ => rfl
theorem primrec_pval' : Primrec (fun n : ℕ+ => (n : ℕ)) :=
  (Primrec.succ.comp Primrec.encode).of_eq fun n => by
    show n.natPred + 1 = n
    exact PNat.natPred_add_one n
theorem primrec_pow' : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow
theorem one_le_log_add_two (x : ℕ) : 1 ≤ Nat.log 2 (x + 2) :=
  Nat.le_log_of_pow_le (by norm_num) (by omega)
theorem level_sum (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico (2 ^ a) (2 ^ b), (1 / 2 : ℝ) ^ (Nat.log 2 i) = (b - a : ℕ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by norm_num) hab)
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ b)), ih]
    have : ∑ i ∈ Finset.Ico (2 ^ b) (2 ^ (b + 1)), (1 / 2 : ℝ) ^ (Nat.log 2 i) = 1 := by
      rw [Finset.sum_congr rfl (g := fun _ => (1/2:ℝ)^b)]
      · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have : 2 ^ (b+1) - 2 ^ b = 2 ^ b := by rw [pow_succ]; omega
        rw [this]; push_cast; rw [one_div_pow]; field_simp
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Nat.log_eq_of_pow_le_of_lt_pow hi.1 hi.2]
    rw [this, Nat.succ_sub hab]; push_cast; ring
def Lf (n : ℕ) : ℕ := Nat.log 2 n
def hbf (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n + 2)
def lo (k : ℕ) : ℕ := 2 ^ (2 ^ k - 2)
def hi (k : ℕ) : ℕ := 2 ^ (2 ^ (k + 1) - 2)
theorem one_le_hbf (n : ℕ) : 1 ≤ hbf n := one_le_log_add_two _
theorem two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
theorem hbf_eq_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    hbf n = k ↔ lo k ≤ n ∧ n < hi k := by
  unfold hbf lo hi
  rw [Nat.log_eq_iff (Or.inl (by omega))]
  have h1 := two_le_two_pow hk
  have h2 := two_le_two_pow (k := k + 1) (by omega)
  have hn0 : n ≠ 0 := by omega
  constructor
  · rintro ⟨a, b⟩
    refine ⟨(Nat.le_log_iff_pow_le (by norm_num) hn0).1 (by omega),
      (Nat.log_lt_iff_lt_pow (by norm_num) hn0).1 (by omega)⟩
  · rintro ⟨a, b⟩
    have := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 a
    have := (Nat.log_lt_iff_lt_pow (by norm_num) hn0).2 b
    omega
theorem lo_le_hi (k : ℕ) : lo k ≤ hi k := by
  unfold lo hi
  apply Nat.pow_le_pow_right (by norm_num)
  have : 2 ^ k ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem one_le_lo (k : ℕ) : 1 ≤ lo k := Nat.one_le_two_pow
theorem block_weight {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Finset.Ico (lo k) (hi k), (1 / 2 : ℝ) ^ (Lf n + k + 1) = 1 / 2 := by
  have : ∀ n, (1 / 2 : ℝ) ^ (Lf n + k + 1) = (1/2)^(k+1) * (1/2) ^ (Nat.log 2 n) := by
    intro n; unfold Lf; rw [← pow_add]; ring_nf
  simp_rw [this]
  rw [← Finset.mul_sum]
  unfold lo hi
  have h1 := two_le_two_pow hk
  have h2 : 2 ^ k ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [level_sum _ _ (by omega)]
  have : 2 ^ (k + 1) - 2 - (2 ^ k - 2) = 2 ^ k := by rw [pow_succ] at h2 ⊢; omega
  rw [this]; push_cast
  rw [pow_succ, one_div_pow]; field_simp
def hP (i : ℕ+) : ℕ+ := Nat.succPNat (hbf i - 1)
def eP (i : ℕ+) : ℕ := Lf i + hbf i + 1
theorem hP_coe (i : ℕ+) : (hP i : ℕ) = hbf i := by
  unfold hP; rw [Nat.succPNat_coe]; have := one_le_hbf i; omega
theorem primrec_hbfP : Primrec (fun i : ℕ+ => hbf i) := by
  unfold hbf
  exact primrec_log2.comp (Primrec.nat_add.comp (primrec_log2.comp primrec_pval') (Primrec.const 2))
theorem computable_hP : Computable hP :=
  (primrec_succPNat'.comp (Primrec.nat_sub.comp primrec_hbfP (Primrec.const 1))).to_comp
theorem computable_eP : Computable eP := by
  unfold eP Lf
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_log2.comp primrec_pval') primrec_hbfP)
    (Primrec.const 1)).to_comp
def BP (k : ℕ) : Finset ℕ+ := (Finset.Ico (lo k) (hi k)).image Nat.toPNat'
theorem mem_BP {k : ℕ} {i : ℕ+} : i ∈ BP k ↔ lo k ≤ i ∧ (i : ℕ) < hi k := by
  unfold BP; rw [Finset.mem_image]; constructor
  · rintro ⟨n, hn, rfl⟩
    rw [Finset.mem_Ico] at hn
    have : 0 < n := lt_of_lt_of_le (one_le_lo k) hn.1
    rw [Nat.toPNat'_coe, if_pos this]; exact hn
  · rintro h; exact ⟨i, Finset.mem_Ico.2 h, by simp⟩
theorem mem_BP_iff_hP {k : ℕ+} {i : ℕ+} : i ∈ BP k ↔ hP i = k := by
  rw [mem_BP, ← PNat.coe_inj, hP_coe, hbf_eq_iff i.pos k.pos]
theorem sum_BP (k : ℕ) (f : ℕ → ℝ) : ∑ i ∈ BP k, f i = ∑ n ∈ Finset.Ico (lo k) (hi k), f n := by
  unfold BP
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl; intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Nat.toPNat'_coe, if_pos (lt_of_lt_of_le (one_le_lo k) hn.1)]
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
    have h : ((Nat.toPNat' x : ℕ+) : ℕ) = ((Nat.toPNat' y : ℕ+) : ℕ) := by rw [hxy]
    rw [Nat.toPNat'_coe, Nat.toPNat'_coe, if_pos (lt_of_lt_of_le (one_le_lo k) hx.1),
      if_pos (lt_of_lt_of_le (one_le_lo k) hy.1)] at h
    exact h
theorem weight_BP (k : ℕ+) : ∑ i ∈ BP k, (1 / 2 : ℝ) ^ (eP i) = 1 / 2 := by
  rw [Finset.sum_congr rfl (g := fun i : ℕ+ => (1 / 2 : ℝ) ^ (Lf i + k + 1))]
  · rw [sum_BP k (fun n => (1 / 2 : ℝ) ^ (Lf n + k + 1))]; exact block_weight k.pos
  · intro i hi
    have := mem_BP_iff_hP.1 hi
    unfold eP; rw [← hP_coe, this]
theorem fib_hP (k : ℕ+) (s : Finset ℕ+) :
    ∑ i ∈ s.filter (fun i => hP i = k), (1 / 2 : ℝ) ^ (eP i) ≤ 1 := by
  calc _ ≤ ∑ i ∈ BP k, (1 / 2 : ℝ) ^ (eP i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; rw [Finset.mem_filter] at hi; exact mem_BP_iff_hP.2 hi.2
        · intros; positivity
    _ ≤ 1 := by rw [weight_BP]; norm_num
def pvalEmb : ℕ+ ↪ ℕ := ⟨PNat.val, PNat.coe_injective⟩
theorem lemma18_log' (m : UniversalSemimeasure) (U : OptimalPrefixDecoder) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
      c * tail m (t : ℝ) ≤ mass m {ω : ℕ+ | (((Nat.log 2 (ω : ℕ) + t : ℕ)) : ℕ∞) < Kobj U ω} := by
  classical
  obtain ⟨a, ha, hdom⟩ := transfer m hP eP computable_hP computable_eP fib_hP
  refine ⟨a / 4, by positivity, fun t => ?_⟩
  set A := {ω : ℕ+ | (((Nat.log 2 (ω : ℕ) + t : ℕ)) : ℕ∞) < Kobj U ω} with hA
  have good : ∀ k : ℕ+, t < (k : ℕ) →
      1 / 4 ≤ ∑ i ∈ (BP k).filter (· ∈ A), (1 / 2 : ℝ) ^ (eP i) := by
    intro k hk
    have htot := weight_BP k
    rw [← Finset.sum_filter_add_sum_filter_not (BP k) (· ∈ A)] at htot
    have bad : ∑ i ∈ (BP k).filter (fun i => ¬ i ∈ A), (1 / 2 : ℝ) ^ (eP i) ≤ 1 / 4 := by
      have hK : ∀ i ∈ (BP k).filter (fun i => ¬ i ∈ A), Kobj U i ≠ ⊤ ∧
          (Kobj U i).toNat + 2 ≤ eP i := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have h1 : Kobj U i ≤ ((Nat.log 2 (i : ℕ) + t : ℕ) : ℕ∞) := not_lt.1 hi.2
        have hne : Kobj U i ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
        refine ⟨hne, ?_⟩
        have h2 : (Kobj U i).toNat ≤ Nat.log 2 (i : ℕ) + t := by
          rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact h1
        have h3 := mem_BP_iff_hP.1 hi.1
        unfold eP Lf; rw [← hP_coe, h3]; omega
      calc _ ≤ ∑ i ∈ (BP k).filter (fun i => ¬ i ∈ A),
            (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ ((Kobj U i).toNat) := by
            apply Finset.sum_le_sum; intro i hi
            have := (hK i hi).2
            calc (1 / 2 : ℝ) ^ (eP i) ≤ (1 / 2 : ℝ) ^ ((Kobj U i).toNat + 2) :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) this
              _ = _ := by rw [pow_add]; ring
        _ = (1 / 4 : ℝ) * ∑ x ∈ ((BP k).filter (fun i => ¬ i ∈ A)).map pvalEmb,
              (1 / 2 : ℝ) ^ ((U.K x noCond).toNat) := by
            rw [Finset.mul_sum, Finset.sum_map]; rfl
        _ ≤ (1 / 4 : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply kraft_K
            intro x hx
            rw [Finset.mem_map] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            exact (hK i hi).1
        _ = 1 / 4 := by ring
    linarith
  have key : tail m (t : ℝ) ≤ (4 / a) * mass m A := by
    rw [tail_eq_mass]
    apply mass_le_of_sum_le
    intro s hs
    have hdisj : (s : Set ℕ+).PairwiseDisjoint (fun k => (BP k).filter (· ∈ A)) := by
      intro k _ k' _ hkk'
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi hi'
      rw [Finset.mem_filter] at hi hi'
      exact hkk' ((mem_BP_iff_hP.1 hi.1).symm.trans (mem_BP_iff_hP.1 hi'.1))
    calc ∑ k ∈ s, m.w k
        ≤ ∑ k ∈ s, 4 * (m.w k * ∑ i ∈ (BP k).filter (· ∈ A), (1 / 2 : ℝ) ^ (eP i)) := by
          apply Finset.sum_le_sum; intro k hk
          have := good k (hs k hk); have := w_nonneg m k; nlinarith
      _ = 4 * ∑ k ∈ s, ∑ i ∈ (BP k).filter (· ∈ A), m.w (hP i) * (1 / 2 : ℝ) ^ (eP i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i hi
          rw [Finset.mem_filter] at hi; rw [mem_BP_iff_hP.1 hi.1]
      _ ≤ 4 * ∑ k ∈ s, ∑ i ∈ (BP k).filter (· ∈ A), m.w i / a := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro k _; apply Finset.sum_le_sum; intro i _
          rw [le_div_iff₀ ha, mul_comm]; exact hdom i
      _ = (4 / a) * ∑ i ∈ s.biUnion (fun k => (BP k).filter (· ∈ A)), m.w i := by
          rw [Finset.sum_biUnion hdisj]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ (4 / a) * mass m A := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_mass
          intro i hi
          rw [Finset.mem_biUnion] at hi
          obtain ⟨k, _, hk⟩ := hi
          exact (Finset.mem_filter.1 hk).2
  calc a / 4 * tail m (t : ℝ) ≤ a / 4 * ((4 / a) * mass m A) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = mass m A := by field_simp
def g3 (C α : ℕ) : ℕ := α + 2 ^ (2 ^ α + 1) + C
def H3 (C j : ℕ) : ℕ := g3 C j + j + 1
theorem g3_mono (C : ℕ) : Monotone (g3 C) := by
  intro a b hab
  unfold g3
  have h1 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have : 2 ^ (2 ^ a + 1) ≤ 2 ^ (2 ^ b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega
theorem H3_strictMono (C : ℕ) : StrictMono (H3 C) := by
  intro a b hab; unfold H3; have := g3_mono C hab.le; omega
def F3 (C i : ℕ) : ℕ := Nat.findGreatest (fun j => H3 C j ≤ i) i
def h3 (C : ℕ) (i : ℕ+) : ℕ+ := Nat.succPNat (F3 C i)
def e3 (C : ℕ) (i : ℕ+) : ℕ := if (i : ℕ) = H3 C (F3 C i) then 2 else (i : ℕ) + 2
theorem primrec_H3 (C : ℕ) : Primrec (H3 C) := by
  unfold H3 g3
  have hp := primrec_pow'
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    Primrec.id (hp.comp (Primrec.const 2) (Primrec.nat_add.comp (hp.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)))) (Primrec.const C)) Primrec.id) (Primrec.const 1)
theorem primrec_F3 (C : ℕ) : Primrec (fun i : ℕ+ => F3 C i) := by
  unfold F3
  exact Primrec.nat_findGreatest primrec_pval'
    (Primrec.nat_le.comp ((primrec_H3 C).comp Primrec.snd) (primrec_pval'.comp Primrec.fst))
theorem computable_h3 (C : ℕ) : Computable (h3 C) :=
  (primrec_succPNat'.comp (primrec_F3 C)).to_comp
theorem computable_e3 (C : ℕ) : Computable (e3 C) := by
  unfold e3
  exact (Primrec.ite (Primrec.eq.comp primrec_pval' ((primrec_H3 C).comp (primrec_F3 C)))
    (Primrec.const 2) (Primrec.nat_add.comp primrec_pval' (Primrec.const 2))).to_comp
theorem F3_H3 (C j : ℕ) : F3 C (H3 C j) = j := by
  unfold F3
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by unfold H3; omega, fun _ => le_rfl, fun n hn _ hle => ?_⟩
  exact absurd hle (not_le.2 (H3_strictMono C hn))
theorem fib_h3 (C : ℕ) (k : ℕ+) (s : Finset ℕ+) :
    ∑ i ∈ s.filter (fun i => h3 C i = k), (1 / 2 : ℝ) ^ (e3 C i) ≤ 1 := by
  classical
  set s' := s.filter (fun i => h3 C i = k)
  have hle : ∀ i ∈ s', (1 / 2 : ℝ) ^ (e3 C i) ≤
      (if (i : ℕ) = H3 C ((k : ℕ) - 1) then 1 / 4 else 0) + (1 / 2 : ℝ) ^ ((i : ℕ) + 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hk : (k : ℕ) - 1 = F3 C i := by
      rw [← hi.2]; unfold h3; rw [Nat.succPNat_coe]; omega
    rw [hk]; unfold e3
    split_ifs <;> norm_num
  calc _ ≤ ∑ i ∈ s', ((if (i : ℕ) = H3 C ((k : ℕ) - 1) then 1 / 4 else 0) +
        (1 / 2 : ℝ) ^ ((i : ℕ) + 2)) := Finset.sum_le_sum hle
    _ = ∑ i ∈ s', (if (i : ℕ) = H3 C ((k : ℕ) - 1) then (1 / 4 : ℝ) else 0) +
        ∑ x ∈ s'.map pvalEmb, (1 / 2 : ℝ) ^ (x + 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_map]; rfl
    _ ≤ 1 / 4 + 1 / 2 := by
        apply add_le_add
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have : (s'.filter (fun i : ℕ+ => (i : ℕ) = H3 C ((k : ℕ) - 1))).card ≤ 1 := by
            apply Finset.card_le_one.2
            intro a ha b hb
            rw [Finset.mem_filter] at ha hb
            exact PNat.coe_injective (ha.2.trans hb.2.symm)
          have : ((s'.filter (fun i : ℕ+ => (i : ℕ) = H3 C ((k : ℕ) - 1))).card : ℝ) ≤ 1 := by
            exact_mod_cast this
          nlinarith
        · have hsum : Summable (fun x : ℕ => (1 / 2 : ℝ) ^ (x + 2)) := by
            simp_rw [pow_add]; exact summable_geometric_two.mul_right _
          calc _ ≤ ∑' x : ℕ, (1 / 2 : ℝ) ^ (x + 2) :=
                Summable.sum_le_tsum _ (fun _ _ => by positivity) hsum
            _ = 1 / 2 := by
                simp_rw [pow_add]; rw [tsum_mul_right, tsum_geometric_two]; norm_num
    _ ≤ 1 := by norm_num
theorem lemma3_dexp' (m : UniversalSemimeasure) (C : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℕ,
      c * tail m (α : ℝ) ≤ tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ) := by
  classical
  obtain ⟨a, ha, hdom⟩ := transfer m (h3 C) (e3 C) (computable_h3 C) (computable_e3 C) (fib_h3 C)
  refine ⟨a / 4, by positivity, fun α => ?_⟩
  let ip : ℕ+ → ℕ+ := fun k => ⟨H3 C ((k : ℕ) - 1), by unfold H3; omega⟩
  have hip : ∀ k : ℕ+, m.w k ≤ (4 / a) * m.w (ip k) := by
    intro k
    have hh : h3 C (ip k) = k := by
      apply PNat.eq; unfold h3; rw [Nat.succPNat_coe]
      show F3 C (H3 C ((k : ℕ) - 1)) + 1 = k
      rw [F3_H3]; have := k.pos; omega
    have he : e3 C (ip k) = 2 := by
      unfold e3; rw [if_pos]; show H3 C ((k : ℕ) - 1) = H3 C (F3 C (H3 C ((k : ℕ) - 1)))
      rw [F3_H3]
    have := hdom (ip k)
    rw [hh, he] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
  have key : tail m (α : ℝ) ≤ (4 / a) * tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ) := by
    rw [tail_eq_mass, tail_eq_mass]
    apply mass_le_of_sum_le
    intro s hs
    calc ∑ k ∈ s, m.w k ≤ ∑ k ∈ s, (4 / a) * m.w (ip k) := Finset.sum_le_sum fun k _ => hip k
      _ = (4 / a) * ∑ i ∈ s.image ip, m.w i := by
          rw [Finset.mul_sum, Finset.sum_image]
          intro x _ y _ hxy
          have h1 : H3 C ((x : ℕ) - 1) = H3 C ((y : ℕ) - 1) := congrArg PNat.val hxy
          have h2 := (H3_strictMono C).injective h1
          have := x.pos; have := y.pos
          exact PNat.eq (by omega)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_mass
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨k, hk, rfl⟩ := hi
          have hk' : α < (k : ℕ) := hs k hk
          show α + 2 ^ (2 ^ α + 1) + C < H3 C ((k : ℕ) - 1)
          have := g3_mono C (show α ≤ (k : ℕ) - 1 by omega)
          unfold H3; unfold g3 at this ⊢; omega
  calc a / 4 * tail m (α : ℝ) ≤ a / 4 * ((4 / a) * tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp
end Kern
theorem lemma18_log (m : UniversalSemimeasure) (U : OptimalPrefixDecoder) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
      c * tail m (t : ℝ) ≤ mass m {ω : ℕ+ | (((Nat.log 2 (ω : ℕ) + t : ℕ)) : ℕ∞) < Kobj U ω} :=
  Kern.lemma18_log' m U
theorem lemma3_dexp (m : UniversalSemimeasure) (C : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℕ,
      c * tail m (α : ℝ) ≤ tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ) :=
  Kern.lemma3_dexp' m C
end UNAux
end UniversalNonstochastic.Main
open scoped ENNReal
namespace UniversalNonstochastic.Main
namespace UNAux
def dec1 : Decoder := sdDec (fun _ _ => 0) (fun d _ _ => Encodable.encode ([d + 1] : List ℕ))
def dec2 : Decoder := sdDec (fun d y => Nat.log 2 (lenOf y) - d) (fun _ r _ => bval r + 1)
noncomputable def dec3 (U : OptimalPrefixDecoder) : Decoder :=
  compDec U (fun z => Nat.log 2 (lenOf z) + 1)
    (fun z r => (Encodable.decode z : Option (List ℕ)).bind fun l => l[bval r]?)
end UNAux
end UniversalNonstochastic.Main
namespace UniversalNonstochastic.Main
namespace UNAux
theorem dec1_partrec : Partrec dec1 :=
  sdDec_partrec _ _ ((Computable.const 0 : Computable fun _ : ℕ × ℕ => (0 : ℕ)).to₂)
    (Primrec.encode.comp (Primrec.list_cons.comp (Primrec.succ.comp Primrec.fst)
      (Primrec.const ([] : List ℕ)))).to_comp
theorem dec2_partrec : Partrec dec2 :=
  sdDec_partrec _ _
    (Primrec.nat_sub.comp (primrec_log2.comp (primrec_lenOf.comp Primrec.snd)) Primrec.fst).to_comp.to₂
    (Primrec.succ.comp (primrec_bval.comp (Primrec.fst.comp Primrec.snd))).to_comp
theorem dec3_partrec (U : OptimalPrefixDecoder) : Partrec (dec3 U) :=
  compDec_partrec _ _ _ (Primrec.succ.comp (primrec_log2.comp primrec_lenOf)).to_comp
    (Primrec.option_bind (Primrec.decode.comp Primrec.fst)
      (Primrec.list_getElem?.comp Primrec.snd (primrec_bval.comp (Primrec.snd.comp Primrec.fst))).to₂).to_comp
theorem log2_bound (n : ℕ) : 4 * Nat.log 2 n ≤ n + 4 := by
  have key : ∀ j : ℕ, 4 * j ≤ 2 ^ j + 4 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rcases Nat.lt_or_ge j 2 with hj | hj
      · interval_cases j <;> norm_num
      · have : 4 ≤ 2 ^ j := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        rw [pow_succ]; omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := key (Nat.log 2 n)
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
    omega
theorem toEReal_le_nat {K : ℕ∞} {n : ℕ} (hK : K ≤ n) : toEReal K ≤ ((n : ℝ) : EReal) := by
  unfold toEReal
  have : ((K : ℝ≥0∞)) ≤ (n : ℝ≥0∞) := by
    have := ENat.toENNReal_le.mpr hK
    simpa using this
  calc ((K : ℝ≥0∞) : EReal) ≤ ((n : ℝ≥0∞) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr this
    _ = ((n : ℝ) : EReal) := by norm_cast
theorem ereal_step {x β : ℝ} {K : ℕ∞} {n : ℕ}
    (h : ((x : ℝ) : EReal) - ((β : ℝ) : EReal) ≤ toEReal K) (hK : K ≤ n) : x - β ≤ n := by
  have h2 := h.trans (toEReal_le_nat hK)
  rw [← EReal.coe_sub] at h2
  exact_mod_cast h2
theorem Kset_singleton_le (U : OptimalPrefixDecoder) :
    ∃ c : ℕ, ∀ ω : ℕ+, Kset U {ω} ≤ ((2 * Nat.log 2 (ω : ℕ) + 3 + c : ℕ) : ℕ∞) := by
  obtain ⟨c, hc⟩ := U.optimal dec1 dec1_partrec (sdDec_prefixFree _ _)
  refine ⟨c, fun ω => ?_⟩
  have hd : (ω : ℕ) - 1 < 2 ^ (Nat.log 2 (ω : ℕ) + 1) := by
    have : (ω : ℕ) < 2 ^ (Nat.log 2 (ω : ℕ) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  obtain ⟨db, hdb, hval⟩ := exists_bits _ _ hd
  set s := Nat.log 2 (ω : ℕ) + 1 with hs
  have hmem := sdDec_mem (fun _ _ => 0) (fun d _ _ => Encodable.encode ([d + 1] : List ℕ)) s db []
    noCond hdb rfl
  have hω : bval db + 1 = (ω : ℕ) := by rw [hval]; have := ω.pos; omega
  rw [hω] at hmem
  have h1 := descLen_le_length hmem
  have h2 := hc (Encodable.encode ([(ω : ℕ)] : List ℕ)) noCond
  unfold Kset OptimalPrefixDecoder.K
  rw [setCode_singleton]
  refine h2.trans ?_
  have hlen : (List.replicate s true ++ false :: (db ++ [])).length = 2 * Nat.log 2 (ω : ℕ) + 3 := by
    simp [hdb, hs]; ring
  rw [hlen] at h1
  calc descLen dec1 (Encodable.encode [(ω : ℕ)]) noCond + (c : ℕ∞)
      ≤ ((2 * Nat.log 2 (ω : ℕ) + 3 : ℕ) : ℕ∞) + c := by gcongr; exact h1
    _ ≤ _ := by norm_cast
theorem nonst_upper (U : OptimalPrefixDecoder) :
    ∃ α0 : ℕ, ∀ α : ℕ, α0 ≤ α → ∀ β : ℝ, 0 ≤ β →
      nonstochastic U α (β : EReal) ⊆ {n : ℕ+ | α < (n : ℕ)} := by
  obtain ⟨c, hc⟩ := Kset_singleton_le U
  refine ⟨10 + 2 * c, fun α hα β hβ ω hω => ?_⟩
  simp only [Set.mem_ofPred_eq]
  by_contra hle
  push Not at hle
  apply hω
  refine ⟨{ω}, Finset.mem_singleton_self ω, ?_, ?_⟩
  · refine (hc ω).trans ?_
    have h1 : Nat.log 2 (ω : ℕ) ≤ Nat.log 2 α := Nat.log_mono_right hle
    have h2 := log2_bound α
    norm_cast
    omega
  · have h0 : (0 : EReal) ≤ toEReal (KobjGivenSet U ω {ω}) := by
      unfold toEReal; exact EReal.coe_ennreal_nonneg _
    refine le_trans ?_ h0
    simp only [Finset.card_singleton, Nat.cast_one, Real.logb_one]
    rw [← EReal.coe_sub]
    exact_mod_cast (by linarith : (0 : ℝ) - β ≤ 0)
theorem K_le_set (U : OptimalPrefixDecoder) :
    ∃ c : ℕ, ∀ (Ω : Finset ℕ+) (ω : ℕ+) (α : ℕ), ω ∈ Ω → Kset U Ω ≤ (α : ℕ∞) →
      Kobj U ω ≤ ((α + Nat.log 2 Ω.card + 1 + c : ℕ) : ℕ∞) := by
  obtain ⟨c, hc⟩ := U.optimal (dec3 U) (dec3_partrec U) (compDec_prefixFree _ _ _)
  refine ⟨c, fun Ω ω α hω hK => ?_⟩
  obtain ⟨q, hq, hql⟩ := exists_of_descLen_le (D := U.dec) hK
  obtain ⟨i, hi, hiω⟩ := exists_idx Ω ω hω
  have hN : i < 2 ^ (Nat.log 2 Ω.card + 1) :=
    lt_of_lt_of_le hi (Nat.lt_pow_succ_log_self (by norm_num) _).le
  obtain ⟨r, hr, hrv⟩ := exists_bits _ _ hN
  have hmem : (ω : ℕ) ∈ dec3 U (q ++ r, noCond) := by
    refine compDec_mem U _ _ hq r ?_ ?_ noCond
    · rw [hr, setCode_eq, ← setCode_eq, lenOf_setCode]
    · rw [setCode_eq, Encodable.encodek]; simp [hrv, hiω]
  have h1 := descLen_le_length hmem
  have h2 := hc (ω : ℕ) noCond
  unfold Kobj OptimalPrefixDecoder.K objCode
  refine h2.trans ?_
  have hlen : (q ++ r).length ≤ α + Nat.log 2 Ω.card + 1 := by
    simp only [List.length_append, hr]; omega
  calc descLen (dec3 U) (ω : ℕ) noCond + (c : ℕ∞)
      ≤ ((α + Nat.log 2 Ω.card + 1 : ℕ) : ℕ∞) + c := by
        gcongr; exact h1.trans (by exact_mod_cast hlen)
    _ ≤ _ := by norm_cast
theorem K_given_set_le (U : OptimalPrefixDecoder) :
    ∃ c : ℕ, ∀ (Ω : Finset ℕ+) (ω : ℕ+), Nat.log 2 (ω : ℕ) + 1 ≤ Nat.log 2 Ω.card →
      KobjGivenSet U ω Ω ≤
        ((2 * Nat.log 2 (Nat.log 2 Ω.card - (Nat.log 2 (ω : ℕ) + 1)) + 3 +
          (Nat.log 2 (ω : ℕ) + 1) + c : ℕ) : ℕ∞) := by
  obtain ⟨c, hc⟩ := U.optimal dec2 dec2_partrec (sdDec_prefixFree _ _)
  refine ⟨c, fun Ω ω hle => ?_⟩
  have hω' : (ω : ℕ) - 1 < 2 ^ (Nat.log 2 (ω : ℕ) + 1) := by
    have : (ω : ℕ) < 2 ^ (Nat.log 2 (ω : ℕ) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  set L := Nat.log 2 Ω.card with hL
  set ℓ := Nat.log 2 (ω : ℕ) + 1 with hℓ
  set d := L - ℓ with hd
  have hdb' : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨db, hdb, hdv⟩ := exists_bits _ _ hdb'
  obtain ⟨r, hr, hrv⟩ := exists_bits _ _ hω'
  have hmem := sdDec_mem (fun d y => Nat.log 2 (lenOf y) - d) (fun _ r _ => bval r + 1)
    (Nat.log 2 d + 1) db r (setCode Ω) hdb (by rw [hr, hdv, lenOf_setCode]; omega)
  have hω1 : bval r + 1 = (ω : ℕ) := by rw [hrv]; have := ω.pos; omega
  simp only [hω1] at hmem
  have h1 := descLen_le_length hmem
  have h2 := hc (ω : ℕ) (setCode Ω)
  unfold KobjGivenSet OptimalPrefixDecoder.K objCode
  refine h2.trans ?_
  have hlen : (List.replicate (Nat.log 2 d + 1) true ++ false :: (db ++ r)).length
      = 2 * Nat.log 2 d + 3 + ℓ := by
    simp [hdb, hr]; ring
  rw [hlen] at h1
  calc descLen dec2 (ω : ℕ) (setCode Ω) + (c : ℕ∞)
      ≤ ((2 * Nat.log 2 d + 3 + ℓ : ℕ) : ℕ∞) + c := by gcongr; exact h1
    _ ≤ _ := by norm_cast
theorem lower_incl (U : OptimalPrefixDecoder) :
    ∃ C : ℕ, ∀ (α : ℕ) (β : ℝ), 0 ≤ β →
      {ω : ℕ+ | ((Nat.log 2 (ω : ℕ) + (α + ⌈2 * β⌉₊ + C) : ℕ) : ℕ∞) < Kobj U ω} ⊆
        nonstochastic U α (β : EReal) := by
  obtain ⟨c3, hc3⟩ := K_le_set U
  obtain ⟨c2, hc2⟩ := K_given_set_le U
  refine ⟨12 + 2 * c2 + c3, fun α β hβ ω hω hst => ?_⟩
  simp only [Set.mem_ofPred_eq] at hω
  obtain ⟨Ω, hωΩ, hK, hb⟩ := hst
  set N := Ω.card with hN
  set L := Nat.log 2 N with hL
  set ℓ := Nat.log 2 (ω : ℕ) + 1 with hℓ
  have hNpos : 0 < N := Finset.card_pos.mpr ⟨ω, hωΩ⟩
  have hlogb : (L : ℝ) ≤ Real.logb 2 N := by
    have := Real.natLog_le_logb N 2
    exact_mod_cast this
  have hkey : L ≤ ℓ + ⌈2 * β⌉₊ + 10 + 2 * c2 := by
    rcases Nat.lt_or_ge L ℓ with hlt | hge
    · omega
    · have hKc := hc2 Ω ω hge
      have hr := ereal_step hb hKc
      set d := L - ℓ with hd
      have hdcast : (d : ℝ) = L - ℓ := by rw [hd, Nat.cast_sub hge]
      have hlb := log2_bound d
      have hlbR : (4 : ℝ) * (Nat.log 2 d : ℝ) ≤ d + 4 := by exact_mod_cast hlb
      have hceil : 2 * β ≤ (⌈2 * β⌉₊ : ℝ) := Nat.le_ceil _
      have hℓR : (ℓ : ℝ) = (Nat.log 2 (ω : ℕ) : ℝ) + 1 := by rw [hℓ]; push_cast; ring
      have : (d : ℝ) ≤ ⌈2 * β⌉₊ + 10 + 2 * c2 := by
        push_cast at hr
        linarith
      have : d ≤ ⌈2 * β⌉₊ + 10 + 2 * c2 := by exact_mod_cast this
      omega
  have hKω := hc3 Ω ω α hωΩ hK
  have hlt := lt_of_lt_of_le hω hKω
  have : Nat.log 2 (ω : ℕ) + (α + ⌈2 * β⌉₊ + (12 + 2 * c2 + c3)) <
      α + L + 1 + c3 := by exact_mod_cast hlt
  omega
theorem main_thm (m : UniversalSemimeasure) (U : OptimalPrefixDecoder) :
    ∃ c : ℝ, 1 < c ∧ ∀ (α : ℕ) (β : ℝ), 0 ≤ β → β ≤ (2 : ℝ) ^ (2 ^ α) →
      tail m (α : ℝ) / c ≤ mass m (nonstochastic U α β) ∧
        mass m (nonstochastic U α β) ≤ c * tail m (α : ℝ) := by
  obtain ⟨α0, hα0⟩ := nonst_upper U
  obtain ⟨C, hC⟩ := lower_incl U
  obtain ⟨c4, hc4, h18⟩ := lemma18_log m U
  obtain ⟨cg, hcg, h3⟩ := lemma3_dexp m C
  have hτ0 : 0 < tail m (α0 : ℝ) := tail_pos m _
  set cup := max 1 (1 / tail m (α0 : ℝ)) with hcup
  set clo := 1 / (c4 * cg) with hclo
  have hclopos : 0 < clo := by positivity
  refine ⟨max 2 (max cup clo), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun α β hβ hβ2 => ?_⟩
  set c := max 2 (max cup clo) with hc
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hτα : 0 < tail m (α : ℝ) := tail_pos m _
  constructor
  · 
    have hceil : ⌈2 * β⌉₊ ≤ 2 ^ (2 ^ α + 1) := by
      apply Nat.ceil_le.mpr
      have : (2 : ℝ) ^ (2 ^ α + 1) = 2 * (2 : ℝ) ^ (2 ^ α) := by rw [pow_succ]; ring
      push_cast; rw [this]; linarith
    have hsub := hC α β hβ
    have h1 := mass_mono m hsub
    have h2 := h18 (α + ⌈2 * β⌉₊ + C)
    have h3' := h3 α
    have hmono : tail m ((α + 2 ^ (2 ^ α + 1) + C : ℕ) : ℝ) ≤ tail m ((α + ⌈2 * β⌉₊ + C : ℕ) : ℝ) := by
      apply tail_antitone m
      exact_mod_cast (by omega : α + ⌈2 * β⌉₊ + C ≤ α + 2 ^ (2 ^ α + 1) + C)
    have hset : {ω : ℕ+ | ((Nat.log 2 (ω : ℕ) + (α + ⌈2 * β⌉₊ + C) : ℕ) : ℕ∞) < Kobj U ω} =
        {ω : ℕ+ | (((Nat.log 2 (ω : ℕ) + (α + ⌈2 * β⌉₊ + C) : ℕ)) : ℕ∞) < Kobj U ω} := rfl
    have hchain : c4 * cg * tail m (α : ℝ) ≤ mass m (nonstochastic U α β) := by
      calc c4 * cg * tail m (α : ℝ) = c4 * (cg * tail m (α : ℝ)) := by ring
        _ ≤ c4 * tail m ((α + ⌈2 * β⌉₊ + C : ℕ) : ℝ) := by
          gcongr; exact h3'.trans hmono
        _ ≤ _ := h2
        _ ≤ _ := h1
    have hcclo : clo ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
    calc tail m (α : ℝ) / c ≤ tail m (α : ℝ) / clo := by
          gcongr
      _ = c4 * cg * tail m (α : ℝ) := by rw [hclo]; field_simp
      _ ≤ _ := hchain
  · 
    have hccup : cup ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
    rcases Nat.lt_or_ge α α0 with hlt | hge
    · have hle1 := mass_le_one m (nonstochastic U α β)
      have hτ : tail m (α0 : ℝ) ≤ tail m (α : ℝ) := tail_antitone m (by exact_mod_cast hlt.le)
      have : 1 ≤ cup * tail m (α : ℝ) := by
        have h1 : 1 / tail m (α0 : ℝ) ≤ cup := le_max_right _ _
        calc (1 : ℝ) = 1 / tail m (α0 : ℝ) * tail m (α0 : ℝ) := by field_simp
          _ ≤ cup * tail m (α : ℝ) := by
            apply mul_le_mul h1 hτ hτ0.le (le_trans zero_le_one (le_max_left _ _))
      calc mass m (nonstochastic U α β) ≤ 1 := hle1
        _ ≤ cup * tail m (α : ℝ) := this
        _ ≤ c * tail m (α : ℝ) := by gcongr
    · have hsub := hα0 α hge β hβ
      have h1 := mass_mono m hsub
      rw [← tail_eq_mass] at h1
      calc mass m (nonstochastic U α β) ≤ tail m (α : ℝ) := h1
        _ ≤ c * tail m (α : ℝ) := by
          have : 1 ≤ c := le_trans (by norm_num) (le_max_left _ _)
          nlinarith
end UNAux
end UniversalNonstochastic.Main
open UniversalNonstochastic.Main in
theorem solution (m : UniversalSemimeasure) (U : OptimalPrefixDecoder) :
    ∃ c : ℝ, 1 < c ∧ ∀ (α : ℕ) (β : ℝ), 0 ≤ β → β ≤ (2 : ℝ) ^ (2 ^ α) →
      tail m (α : ℝ) / c ≤ mass m (nonstochastic U α β) ∧
        mass m (nonstochastic U α β) ≤ c * tail m (α : ℝ) :=
  UniversalNonstochastic.Main.UNAux.main_thm m U
