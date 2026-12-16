-- Prove2me | solution 1 for XYSort.sample_to_buckets
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:02:20.560494+00:00
-- url     : https://prove2.me/submissions/990d9d33-94fe-4d67-bc83-10b1b26b3384

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_35.hex_60.Thm_XYSort_Cross_mixed_reduction

-- Solutions.Pivots
section
namespace XYSort
open Finset Module
variable {m q : ℕ}
namespace PivotBasis
variable {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)} {α : Fin m → Fin m → ℚ}
/-- Select as many columns as pivot rows and invert this square submatrix.
All the earlier row expansions still hold after the column restriction. -/
theorem square_columns (h : PivotBasis g good P α) :
    ∃ C : Finset (Fin q), C.card = P.card ∧
      ∃ T : (P → ℚ) ≃ₗ[ℚ] (C → ℚ),
        (∀ (v : P → ℚ) (j : P), ∑ i : C, g j i * T v i = v j) ∧
        (∀ (v : P → ℚ) (t : Fin m), t ∈ good →
          ∑ i : C, g t i * T v i = ∑ j : P, α t j * v j) := by
  classical
  let col (i : Fin q) (j : P) := g j i
  obtain ⟨S,_,_,hspan,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ col) (Set.empty_subset Set.univ)
  let C := S.toFinset
  have hc : (↑C : Set (Fin q)) = S := Set.coe_toFinset S
  have hi : LinearIndependent ℚ (fun i : C => col i) := by
    change LinearIndepOn ℚ col ↑C
    rwa [hc]
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range fun i : C => col i) := by
    have hS : Set.range (fun i : C => col i) = col '' S := by
      rw [← hc]
      exact (Set.image_eq_range col ↑C).symm
    rw [hS]
    intro v _
    obtain ⟨u,hu⟩ := h.realize (fun j => if hj : j ∈ P then v ⟨j,hj⟩ else 0)
    have eq : ∑ i, u i • col i = v := by
      ext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col]
      simp_rw [mul_comm (u _)]
      rw [hu _ j.property,dif_pos j.property]
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hspan ⟨i,Set.mem_univ _,rfl⟩)
  let b := Basis.mk hi hs
  have he (v : P → ℚ) (j : P) : ∑ i : C, g j i * b.equivFun v i = v j := by
    simpa [b,Basis.mk_apply,Finset.sum_apply,col,mul_comm] using congrFun (b.sum_equivFun v) j
  refine ⟨C,?_,b.equivFun,he,?_⟩
  · simpa [Module.finrank_pi] using (Module.finrank_eq_card_basis b).symm
  intro v t ht
  have eq (i : C) : g t i = ∑ j : P, α t j * g j i := by
    rw [sum_coe_sort P (fun j => α t j * g j i)]
    simpa [Finset.sum_apply] using congrFun (h.expansion _ ht).symm i
  simp_rw [eq, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,he v j]

end PivotBasis
end XYSort
end

-- Solutions.OrderCount
section
namespace XYSort
open Finset
variable {n : ℕ}
def IsSumRank (r : Cell n → ℕ) : Prop :=
  Function.Injective r ∧ (∀ p, r p < n^2) ∧
    ∃ A B : Fin n → ℤ, ∀ p q : Cell n, r p < r q ↔
      val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

private noncomputable def rankPerm {r : Cell n → ℕ} (hr : IsSumRank r) :
    Cell n ≃ Fin (n^2) :=
  Equiv.ofBijective (fun p => ⟨r p, hr.2.1 p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hr.1 (congrArg Fin.val h), by simp [Cell, Fintype.card_prod, pow_two]⟩)

private theorem prec_card {r : Cell n → ℕ} (hr : IsSumRank r) (p : Cell n) :
    (univ.filter fun q => r q < r p).card = r p := by
  conv_rhs => rw [← card_range (r p)]
  refine card_bij (fun q _ => r q) (fun q h => mem_range.mpr (mem_filter.mp h).2)
    (fun _ _ _ _ h => hr.1 h) ?_
  intro k hk
  obtain ⟨q,hq⟩ := (rankPerm hr).surjective ⟨k,(mem_range.mp hk).trans (hr.2.1 p)⟩
  have e : r q = k := congrArg Fin.val hq
  exact ⟨q, mem_filter.mpr ⟨mem_univ _, e.trans_lt (mem_range.mp hk)⟩, e⟩

private def moments (r : Cell n → ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => ∑ j, r (i,j), fun j => ∑ i, r (i,j))

private theorem dot_sum (r : Cell n → ℕ) (A B : Fin n → ℤ) :
    ∑ p, val A B p * (r p : ℤ) =
      (∑ i, A i * ((moments r).1 i : ℤ)) + ∑ j, B j * ((moments r).2 j : ℤ) := by
  simp only [moments, Fintype.sum_prod_type, val, add_mul, sum_add_distrib, Nat.cast_sum, mul_sum]
  rw [sum_comm (f := fun i j => B j * (r (i,j) : ℤ))]

private theorem tied_inversion {r s : Cell n → ℕ} (hr : IsSumRank r) (hs : IsSumRank s)
    (heq : moments r = moments s) (p q : Cell n) (hp : r p < r q) (hq : s q < s p) :
    p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  obtain ⟨A,B,hord⟩ := hr.2.2
  let σ : Equiv.Perm (Cell n) := (rankPerm hs).trans (rankPerm hr).symm
  have hσ (x : Cell n) : r (σ x) = s x :=
    congrArg Fin.val ((rankPerm hr).apply_symm_apply (rankPerm hs x))
  have mono : Monovary (val A B) (fun x => (r x : ℤ)) := by
    intro i j h
    have h' : r i < r j := by dsimp at h; exact_mod_cast h
    rcases (hord i j).mp h' with hlt | ⟨he,_⟩
    · exact hlt.le
    · exact he.le
  have mono' := (mono.sum_mul_comp_perm_eq_sum_mul_iff (σ := σ)).mp (by
    simp only [hσ]
    rw [dot_sum, dot_sum, heq])
  have hba : val A B q ≤ val A B p := mono' (i := q) (j := p) (by
    simp only [Function.comp_apply,hσ]
    exact_mod_cast hq)
  exact ((hord p q).mp hp).resolve_left (not_lt.mpr hba) |>.2

private theorem moments_inj {r s : Cell n → ℕ} (hr : IsSumRank r) (hs : IsSumRank s)
    (heq : moments r = moments s) : r = s := by
  funext p
  rw [← prec_card hr p, ← prec_card hs p]
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and]
  have h₁ := tied_inversion hr hs heq q p
  have h₂ := tied_inversion hs hr heq.symm p q
  have h₃ := tied_inversion hr hs heq p q
  have h₄ := tied_inversion hs hr heq.symm q p
  by_cases h : p = q
  · simp [h]
  have hn : r p ≠ r q := hr.1.ne h
  have hn' : s p ≠ s q := hs.1.ne h
  omega

private theorem line_sum_lt {r : Cell n → ℕ} (hr : IsSumRank r) (f : Fin n → Cell n) :
    ∑ i, r (f i) < n^3 + 1 := by
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _ : Fin n, n^2 := sum_le_sum fun i _ => (hr.2.1 _).le
    _ = n^3 := by simp; ring

theorem order_count (F : Finset (Cell n → ℕ)) (hF : ∀ r ∈ F, IsSumRank r) :
    F.card ≤ (n^3+1)^(2*n) := by
  let encode : F → (Fin n → Fin (n^3+1)) × (Fin n → Fin (n^3+1)) := fun r =>
    (fun i => ⟨(moments r.val).1 i, line_sum_lt (hF r.val r.property) (fun j => (i,j))⟩,
     fun j => ⟨(moments r.val).2 j, line_sum_lt (hF r.val r.property) (fun i => (i,j))⟩)
  have inj : Function.Injective encode := by
    intro r s e
    apply Subtype.ext
    apply moments_inj (hF r.val r.property) (hF s.val s.property)
    exact Prod.ext (funext fun i => congrArg Fin.val (congrFun (congrArg Prod.fst e) i))
      (funext fun j => congrArg Fin.val (congrFun (congrArg Prod.snd e) j))
  simpa [Fintype.card_prod,Fintype.card_fun,two_mul,pow_add] using
    Fintype.card_le_of_injective encode inj

end XYSort
end

-- Solutions.AllRanks
section
namespace XYSort
open Finset
noncomputable def allRanks (n : ℕ) : Finset (Cell n → ℕ) := by
  classical
  exact (univ.image fun r : Cell n → Fin (n^2) => fun p => (r p).val).filter IsSumRank

variable {n : ℕ}
@[simp] theorem mem_allRanks {r : Cell n → ℕ} : r ∈ allRanks n ↔ IsSumRank r := by
  classical
  unfold allRanks
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨mem_image.mpr ⟨fun p => ⟨r p,h.2.1 p⟩,mem_univ _,rfl⟩,h⟩⟩

theorem allRanks_card (n : ℕ) : (allRanks n).card ≤ (n^3+1)^(2*n) :=
  order_count _ (fun _ h => mem_allRanks.mp h)

private theorem mem_predecessors (A B : Fin n → ℤ) (p q : Cell n) :
    p ∈ predecessors A B q ↔ before A B p q := by
  classical
  simp [predecessors]

private theorem before_total (A B : Fin n → ℤ) (p q : Cell n) (h : p ≠ q) :
    before A B p q ∨ before A B q p := by
  have hh : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! he
    exact h (Prod.ext he.1 he.2)
  unfold before
  omega

private theorem sumRank_lt (A B : Fin n → ℤ) (p q : Cell n) (h : before A B p q) :
    sumRank A B p < sumRank A B q := by
  apply card_lt_card
  constructor
  · intro x hx
    rw [mem_predecessors] at hx ⊢
    unfold before at *
    omega
  · intro hsub
    have hself := (mem_predecessors A B p p).mp (hsub ((mem_predecessors A B p q).mpr h))
    unfold before at hself
    omega

theorem sumRank_lt_iff (A B : Fin n → ℤ) (p q : Cell n) :
    sumRank A B p < sumRank A B q ↔ val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  refine ⟨fun h => ?_,sumRank_lt A B p q⟩
  have hne : p ≠ q := ne_of_apply_ne (sumRank A B) h.ne
  exact (before_total A B p q hne).resolve_right fun h' => h.asymm (sumRank_lt A B q p h')

theorem sumRank_mem (A B : Fin n → ℤ) : sumRank A B ∈ allRanks n := by
  apply mem_allRanks.mpr
  refine ⟨?_,?_,A,B,sumRank_lt_iff A B⟩
  · intro p q he
    by_contra hne
    rcases before_total A B p q hne with h | h
    · exact (sumRank_lt A B p q h).ne he
    · exact (sumRank_lt A B q p h).ne he.symm
  · intro p
    have h : predecessors A B p ⊂ univ := by
      refine ⟨subset_univ _,fun hs => ?_⟩
      have hself := (mem_predecessors A B p p).mp (hs (mem_univ p))
      unfold before at hself
      omega
    simpa [sumRank,Cell,Fintype.card_prod,pow_two] using card_lt_card h

end XYSort
end

-- Solutions.Sample
section
namespace XYSort
open Finset
variable {V : Type} {d : ℕ} [NeZero d]
private theorem distSum {ι : Type} (s : Finset ι) (k : ℕ) (g : ι → ℕ) :
    k * ∑ i ∈ s, g i = ∑ i ∈ s, k * g i := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using (sum_nsmul s k g).symm

private def wt (M : Finset (V × V)) (x : V → Fin d) := 2 ^ (M.card - retained M x)

variable [Fintype V] [DecidableEq V]
omit [NeZero d] in
private theorem exchange (e : V × V) (he : e.1 ≠ e.2) (g : (V → Fin d) → ℕ) :
    d^2 * (∑ x, g x) = ∑ x : V → Fin d, ∑ y : Fin d × Fin d,
      g (Function.update (Function.update x e.1 y.1) e.2 y.2) := by
  let swap : ((V → Fin d) × (Fin d × Fin d)) → ((V → Fin d) × (Fin d × Fin d)) :=
    fun z => (Function.update (Function.update z.1 e.1 z.2.1) e.2 z.2.2, z.1 e.1, z.1 e.2)
  have inv : ∀ z, swap (swap z) = z := by
    rintro ⟨x,a,b⟩
    simp only [swap, Function.update_self, Function.update_of_ne he]
    rw [Function.update_comm he.symm]; simp
  have eq : (∑ z : (V → Fin d) × (Fin d × Fin d), g z.1) =
      ∑ z : (V → Fin d) × (Fin d × Fin d), g (swap z).1 := by
    exact sum_bij' (fun z _ => swap z) (fun z _ => swap z)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun z _ => inv z) (fun z _ => inv z)
      (fun z _ => by rw [inv])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  simpa only [swap, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id,
    ← sq, distSum] using eq

private theorem moment (M : Finset (V × V)) (hM : IsMatching M) :
    (d^2)^M.card * (∑ x : V → Fin d, wt M x) =
    (2*d^2 - 1)^M.card * d^Fintype.card V := by
  induction M using Finset.induction_on with
  | empty => simp [wt]
  | @insert e M he ih =>
    have hne := hM.1 e (mem_insert_self _ _)
    have hm : IsMatching M := ⟨fun f hf => hM.1 f (mem_insert_of_mem hf),
      fun f hf g hg => hM.2 f (mem_insert_of_mem hf) g (mem_insert_of_mem hg)⟩
    have step : d^2 * (∑ x : V → Fin d, wt (insert e M) x) =
        (2*d^2 - 1) * (∑ x : V → Fin d, wt M x) := by
      rw [exchange e hne, distSum]
      apply sum_congr rfl
      intro x _
      let f := fun y : Fin d × Fin d => Function.update (Function.update x e.1 y.1) e.2 y.2
      have unchanged (y : Fin d × Fin d) : retained M (f y) = retained M x := by
        unfold retained
        congr 1
        apply filter_congr
        intro z hz
        obtain ⟨h1,h2,h3,h4⟩ := hM.2 z (mem_insert_of_mem hz) e (mem_insert_self _ _)
          (by rintro rfl; contradiction)
        simp [f, h1, h2, h3, h4]
      have one (y : Fin d × Fin d) :
          wt (insert e M) (f y) + (if y = (0,0) then wt M x else 0) = 2 * wt M x := by
        have h := unchanged y
        have hl : retained M x ≤ M.card := card_filter_le _ _
        have ce : f y e.1 = y.1 := by simp [f, hne]
        have ce' : f y e.2 = y.2 := by simp [f]
        unfold wt
        rw [card_insert_of_notMem he]
        unfold retained at h ⊢
        rw [filter_insert, ce, ce']; simp only [Prod.ext_iff]
        split
        · rw [card_insert_of_notMem (fun hh => he (mem_filter.mp hh).1), h,
            Nat.add_sub_add_right, two_mul]
        · unfold retained at hl; rw [h, Nat.add_comm M.card, Nat.add_sub_assoc hl, pow_add, pow_one, add_zero]
      have hs := sum_congr (s₁ := univ) rfl (fun y _ => one y)
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hs
      have hd : 0 < d := NeZero.pos d
      apply Nat.add_right_cancel (m := wt M x)
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ 2*d^2 by exact Nat.succ_le_of_lt (by positivity))]
      exact hs.trans (by ring)
    rw [card_insert_of_notMem he, pow_succ, Nat.mul_assoc, step,
      Nat.mul_left_comm, ih hm, pow_succ _ M.card]; ring

private theorem tail (M : Finset (V × V)) (hM : IsMatching M) (k : ℕ) :
    (2*d^2)^M.card * (univ.filter (fun x : V → Fin d => retained M x < k)).card ≤
    2^k * (2*d^2 - 1)^M.card * d^Fintype.card V := by
  let B := univ.filter (fun x : V → Fin d => retained M x < k)
  have h : 2^M.card * B.card ≤ 2^k * ∑ x : V → Fin d, wt M x := by
    calc
      _ = ∑ _x ∈ B, 2^M.card := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ B, 2^k * wt M x := by
        apply sum_le_sum
        intro x hx
        have := (mem_filter.mp hx).2
        unfold wt
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by
        rw [← distSum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
  calc
    _ = (d^2)^M.card * (2^M.card * B.card) := by rw [mul_pow]; ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left ((d^2)^M.card) h).trans
      rw [Nat.mul_left_comm, moment M hM, Nat.mul_assoc]

private def layer (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] (s : ℕ) :=
  univ.filter (fun x : V → Fin d => sampleSize x = s)

private lemma change (x : V → Fin d) (v : V) (h : x v ≠ 0) :
    sampleSize (Function.update x v 0) = sampleSize x + 1 := by
  unfold sampleSize
  have he : univ.filter (fun i => Function.update x v 0 i = 0) =
      insert v (univ.filter (fun i => x i = 0)) := by
    ext i
    by_cases hi : i = v <;> simp [hi]
  rw [he, card_insert_of_notMem (by simp [h])]

private theorem recurrence (s : ℕ) :
    (layer V d s).card * (Fintype.card V - s) =
    (layer V d (s+1)).card * ((s+1)*(d-1)) := by
  let L := fun x : V → Fin d => univ.filter (fun v => x v ≠ 0)
  let R := fun x : V → Fin d =>
    (univ.filter (fun v => x v = 0)) ×ˢ ((univ : Finset (Fin d)).erase 0)
  have eq : ((layer V d s).sigma L).card = ((layer V d (s+1)).sigma R).card := by
    refine card_bij' (fun z _ => ⟨Function.update z.1 z.2 0, z.2, z.1 z.2⟩)
      (fun z _ => ⟨Function.update z.1 z.2.1 z.2.2, z.2.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨x,v⟩ hx
      simp [layer,L] at hx
      simp [layer,R,change x v hx.2,hx.1,hx.2]
    · rintro ⟨x,v,a⟩ hx
      simp [layer,R] at hx
      have h := change (Function.update x v a) v (by simp [hx.2.2])
      rw [Function.update_idem, ← hx.2.1, Function.update_eq_self, hx.1] at h
      simp [layer,L,hx.2.2, (Nat.succ.inj h).symm]
    · rintro ⟨x,v⟩ hx
      simp
    · rintro ⟨x,v,a⟩ hx
      simp [layer,R] at hx
      simp [← hx.2.1]
  rw [card_sigma, card_sigma] at eq
  refine Eq.trans (sum_const_nat (s := layer V d s) (f := fun x => (L x).card) ?_).symm
    (eq.trans (sum_const_nat ?_))
  · intro x hx
    have h := card_filter_add_card_filter_not (s := univ) (fun v => x v = 0)
    change sampleSize x + (L x).card = _ at h
    rw [(mem_filter.mp hx).2, card_univ] at h
    omega
  · intro x hx
    unfold R
    rw [card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact congrArg (· * (d-1)) (mem_filter.mp hx).2

private theorem peak (hd : 2 ≤ d) (j : ℕ) :
    (layer V d j).card ≤ (layer V d ((Fintype.card V + 1)/d)).card := by
  let m := (Fintype.card V + 1)/d
  have step (s : ℕ) : s < m → (layer V d s).card ≤ (layer V d (s+1)).card := by
    intro h
    have he := (Nat.le_div_iff_mul_le (NeZero.pos d)).mp (show s+1 ≤ m from h)
    have hl : (s+1)*(d-1) ≤ Fintype.card V - s := by rw [Nat.mul_sub, Nat.mul_one]; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (s+1)*(d-1) by exact Nat.mul_pos (by omega) (by omega))
    rw [← recurrence]
    exact Nat.mul_le_mul_left _ hl
  have down (s : ℕ) : m ≤ s → (layer V d (s+1)).card ≤ (layer V d s).card := by
    intro h
    have he := (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mp (show m < s+1 by omega)
    have hl : Fintype.card V - s ≤ (s+1)*(d-1) := by rw [Nat.mul_sub, Nat.mul_one]; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (s+1)*(d-1) by exact Nat.mul_pos (by omega) (by omega))
    rw [← recurrence]
    exact Nat.mul_le_mul_left _ hl
  rcases le_total j m with hj|hj
  · induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (step i hi).trans ih
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi).trans ih

private theorem mode (hd : 2 ≤ d) :
    d^Fintype.card V ≤ (Fintype.card V+1) * (layer V d ((Fintype.card V+1)/d)).card := by
  have h : Set.MapsTo (sampleSize (V := V) (d := d)) ↑(univ : Finset (V → Fin d))
      ↑(range (Fintype.card V+1)) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have he := card_eq_sum_card_fiberwise h
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at he
  rw [he]
  apply (sum_le_sum (fun j (_ : j ∈ range (Fintype.card V+1)) => peak (V := V) hd j)).trans
  simp

theorem sample {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (m k : ℕ) (F : Finset (Finset (V × V))) (hF : ∀ M ∈ F, IsMatching M ∧ M.card = m) :
    let s := (Fintype.card V + 1) / d
    let Ω := Finset.univ.filter (fun x : V → Fin d => sampleSize x = s)
    0 < Ω.card ∧
    (2*d^2)^m * (failures d s k F).card ≤
      F.card * 2^k * (2*d^2 - 1)^m * (Fintype.card V + 1) * Ω.card := by
  classical
  intro s Ω
  have hm : d^Fintype.card V ≤ (Fintype.card V+1)*Ω.card := mode hd
  constructor
  · by_contra! he
    rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at hm
    exact (Nat.not_le_of_gt (Nat.pow_pos (NeZero.pos d))) hm
  let B := fun M : Finset (V × V) => univ.filter (fun x : V → Fin d => retained M x < k)
  have sub : failures d s k F ⊆ F.biUnion B := by
    intro x hx
    obtain ⟨M,hM,hxM⟩ := (mem_filter.mp hx).2.2
    exact mem_biUnion.mpr ⟨M,hM,mem_filter.mpr ⟨mem_univ _, hxM⟩⟩
  calc
    _ ≤ (2*d^2)^m * (∑ M ∈ F, (B M).card) :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ M ∈ F, (2*d^2)^m * (B M).card := distSum _ _ _
    _ ≤ ∑ _M ∈ F, 2^k * (2*d^2 - 1)^m * ((Fintype.card V+1)*Ω.card) := by
      apply sum_le_sum
      intro M hM
      rw [← (hF M hM).2]
      exact (tail M (hF M hM).1 k).trans (Nat.mul_le_mul_left _ hm)
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl)]; ring

end XYSort
end

-- Solutions.OrderSample
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
def InvSet (a r : V → ℕ) (M : Finset (V × V)) : Prop :=
  ∀ p ∈ M, a p.1 < a p.2 ∧ r p.2 < r p.1

theorem order_witness (a r : V → ℕ) (hr : Function.Injective r) (m : ℕ)
    (far : ¬ CloseOrder a r (2*m)) :
    ∃ M : Finset (V × V), IsMatching M ∧ M.card = m ∧ InvSet a r M := by
  classical
  let C := (univ : Finset (V × V)).powerset.filter fun M => IsMatching M ∧ InvSet a r M
  have hc : ∅ ∈ C := by simp [C, IsMatching, InvSet]
  obtain ⟨M,hM,hmax⟩ := C.exists_max_image Finset.card ⟨_,hc⟩
  obtain ⟨ham,hi⟩ := (mem_filter.mp hM).2
  have hm : m ≤ M.card := by
    by_contra! lt
    let D := M.image Prod.fst ∪ M.image Prod.snd
    apply far
    refine ⟨D,(card_union_le _ _).trans ?_,?_⟩
    · exact (Nat.add_le_add card_image_le card_image_le).trans (by omega)
    intro x hx y hy ha
    by_contra! h
    have xy : x ≠ y := fun e => (ne_of_lt ha) (congrArg a e)
    have ry : r y < r x := lt_of_le_of_ne h (fun e => xy (hr e.symm))
    have fresh (p : V × V) (hp : p ∈ M) :
        x ≠ p.1 ∧ x ≠ p.2 ∧ y ≠ p.1 ∧ y ≠ p.2 := by
      have l : p.1 ∈ D := mem_union_left _ (mem_image_of_mem Prod.fst hp)
      have u : p.2 ∈ D := mem_union_right _ (mem_image_of_mem Prod.snd hp)
      exact ⟨fun e => hx (e.symm ▸ l),fun e => hx (e.symm ▸ u),
             fun e => hy (e.symm ▸ l),fun e => hy (e.symm ▸ u)⟩
    have more : insert (x,y) M ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),⟨?_,?_⟩,?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl|hp
        · exact xy
        · exact ham.1 p hp
      · intro p hp q hq hn
        rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
        · exact (hn rfl).elim
        · exact fresh q hq
        · obtain ⟨b,c,d,e⟩ := fresh p hp
          exact ⟨b.symm,d.symm,c.symm,e.symm⟩
        · exact ham.2 p hp q hq hn
      · intro p hp
        rcases mem_insert.mp hp with rfl|hp
        · exact ⟨ha,ry⟩
        · exact hi p hp
    have hn : (x,y) ∉ M := fun h => (fresh (x,y) h).1 rfl
    have := hmax _ more
    rw [card_insert_of_notMem hn] at this
    omega
  obtain ⟨S,sub,eq⟩ := exists_subset_card_eq hm
  exact ⟨S,⟨fun p hp => ham.1 p (sub hp),fun p hp q hq => ham.2 p (sub hp) q (sub hq)⟩,
    eq,fun p hp => hi p (sub hp)⟩

theorem sample_orders {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (a : V → ℕ) (F : Finset (V → ℕ)) (hf : ∀ r ∈ F, Function.Injective r)
    (m k : ℕ) :
    let s := (Fintype.card V + 1) / d
    let Ω := univ.filter (fun x : V → Fin d => sampleSize x = s)
    0 < Ω.card ∧ ∃ B ⊆ Ω,
      (2*d^2)^m * B.card ≤ F.card * 2^k * (2*d^2 - 1)^m * (Fintype.card V+1) * Ω.card ∧
      ∀ x ∈ Ω, x ∉ B → ∀ r ∈ F, ¬ CloseOrder a r (2*m) →
        ∃ M, IsMatching M ∧ InvSet a r M ∧ k ≤ retained M x := by
  classical
  intro s Ω
  let G := F.filter fun r => ¬ CloseOrder a r (2*m)
  have wit (r : V → ℕ) (h : r ∈ G) := order_witness a r
    (hf r (mem_filter.mp h).1) m (mem_filter.mp h).2
  choose! pick hp using wit
  let C := G.image pick
  have hC : ∀ M ∈ C, IsMatching M ∧ M.card = m := by
    intro M hM
    obtain ⟨r,h,rfl⟩ := mem_image.mp hM
    exact ⟨(hp r h).1,(hp r h).2.1⟩
  obtain ⟨pos,bnd⟩ := sample hd m k C hC
  have c : C.card ≤ F.card := card_image_le.trans (filter_subset _ _ |> card_le_card)
  refine ⟨pos, failures d s k C, ?_,bnd.trans (by gcongr),?_⟩
  · exact fun x h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  intro x hx hgood r hr hfar
  have hg : r ∈ G := mem_filter.mpr ⟨hr,hfar⟩
  refine ⟨pick r,(hp r hg).1,(hp r hg).2.2,?_⟩
  by_contra! h
  apply hgood
  simp only [failures, mem_filter, mem_univ, true_and]
  exact ⟨(mem_filter.mp hx).2, pick r, mem_image_of_mem pick hg,h⟩

end XYSort
end

-- Solutions.Inversion
section
open Finset
private lemma inv_subsum {α β : Type} [Fintype β] (s : Finset α) (g : α → β)
    (hg : Set.InjOn g (↑s : Set α)) (f : β → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f (g i) ≤ ∑ j, f j := by
  classical
  rw [← sum_image hg]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

theorem XYSort.inversion_weight {n : ℕ} (r : Fin n → ℕ)
    (M : Finset (Fin n × Fin n))
    (hinv : ∀ p ∈ M, p.1 < p.2 ∧ r p.2 < r p.1)
    (hl : Set.InjOn Prod.fst (↑M : Set (Fin n × Fin n)))
    (hr : Set.InjOn Prod.snd (↑M : Set (Fin n × Fin n))) :
    (M.card : ℝ) ≤ 2 * ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ r j < r i then (((j.val - i.val : ℕ) : ℝ))⁻¹ else 0 := by
  let w (i j : Fin n) : ℝ := if i < j ∧ r j < r i then (((j.val - i.val : ℕ) : ℝ))⁻¹ else 0
  have hw (i j : Fin n) : 0 ≤ w i j := by
    unfold w
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  have hpair (i j : Fin n) (hij : i < j) (hrij : r j < r i) :
      1 ≤ (∑ k, w i k) + ∑ k, w k j := by
    let d := j.val - i.val
    have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by unfold d; omega)
    let f (t : Fin d) : Fin n := ⟨i.val + t.val + 1, by unfold d at t; omega⟩
    have hf : Function.Injective f := by
      intro t u h
      have he := congrArg Fin.val h
      dsimp [f] at he
      omega
    calc
      1 = ∑ _ : Fin d, (d : ℝ)⁻¹ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd.ne']
      _ ≤ ∑ t : Fin d, (w i (f t) + w (f t) j) := by
        apply sum_le_sum
        intro t _
        have ht : i < f t := by change i.val < i.val + t.val + 1; omega
        have ht' : f t ≤ j := by change i.val + t.val + 1 ≤ j.val; unfold d at t; omega
        by_cases h : r (f t) < r i
        · refine le_add_of_le_of_nonneg ?_ (hw _ _)
          rw [show w i (f t) = _ from if_pos (And.intro ht h)]
          exact (inv_le_inv₀ hd (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by unfold d; omega))
        · have htj : f t < j := lt_of_le_of_ne ht' (fun e => h (e.symm ▸ hrij))
          refine le_add_of_nonneg_of_le (hw _ _) ?_
          rw [show w (f t) j = _ from if_pos (And.intro htj (show r j < r (f t) by omega))]
          exact (inv_le_inv₀ hd (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by unfold d; omega))
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (inv_subsum univ f hf.injOn (w i) (hw i))
          (inv_subsum univ f hf.injOn (fun k => w k j) (fun k => hw k j))
  change (M.card : ℝ) ≤ 2 * ∑ i, ∑ j, w i j
  calc
    _ = ∑ _ ∈ M, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ M, ((∑ k, w p.1 k) + ∑ k, w k p.2) :=
      sum_le_sum (fun p hp => hpair _ _ (hinv p hp).1 (hinv p hp).2)
    _ ≤ (∑ i, ∑ j, w i j) + ∑ j, ∑ i, w i j := by
      rw [sum_add_distrib]
      exact add_le_add (inv_subsum M Prod.fst hl (fun i => ∑ j, w i j)
        (fun i => sum_nonneg (fun j _ => hw i j)))
        (inv_subsum M Prod.snd hr (fun j => ∑ i, w i j)
        (fun j => sum_nonneg (fun i _ => hw i j)))
    _ = _ := by rw [two_mul, sum_comm (f := fun j i => w i j)]

end

-- Solutions.DyadicQuery
section
namespace XYSort
open Finset
variable {s b : ℕ}
private def destIdx (i : Fin s) (q : Query b) : Fin s :=
  ⟨destination i q % s, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def hits (b : ℕ) (r : Fin s → ℕ) (i : Fin s) :=
  univ.filter (fun q : Query b => violation r i q)

private theorem count_dest (hs : s ≤ 2^b) (r : Fin s → ℕ) (i j : Fin s)
    (hij : i < j) (hr : r j < r i) :
    2^b ≤ 2 * (j.val - i.val) * ((hits b r i).filter (fun q => destIdx i q = j)).card := by
  let d := j.val - i.val
  let l := Nat.clog 2 d
  have hd : 0 < d := by unfold d; omega
  have hl : l ≤ b := Nat.clog_le_of_le_pow (by unfold d; omega)
  have lo : d ≤ 2^l := Nat.le_pow_clog (by decide) _
  have hi : 2^l ≤ 2*d := by
    by_cases hz : l = 0
    · rw [hz, pow_zero]; omega
    have hl' : 2^(l-1) < d := Nat.pow_lt_of_lt_clog (by change l-1 < l; omega)
    calc
      _ = 2^(l-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by omega
  have hpow : 2^l * 2^(b-l) = 2^b := by rw [← pow_add]; congr 1; omega
  have hlt : d-1 < 2^l := by omega
  let f : Fin (2^(b-l)) → Query b := fun t =>
    (⟨l, by omega⟩, ⟨d-1 + 2^l * t.val, by
      have ht := Nat.mul_le_mul_left (2^l) t.isLt
      rw [Nat.mul_succ,hpow] at ht
      omega⟩)
  have hcard : 2^(b-l) ≤ ((hits b r i).filter (fun q => destIdx i q = j)).card := by
    rw [← Fintype.card_fin (2^(b-l)), ← card_univ]
    apply card_le_card_of_injOn f
    · intro t _
      have he : destination i (f t) = j.val := by
        simp only [destination,f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
        unfold d; omega
      apply mem_filter.mpr
      constructor
      · apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        simp [violation,he,j.isLt,hr]
      · apply Fin.ext
        simp [destIdx,he,Nat.mod_eq_of_lt j.isLt]
    · intro t _ u _ h
      have eq := congrArg (fun q : Query b => q.2.val) h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^l) (Nat.add_left_cancel eq))
  exact hpow.ge.trans (Nat.mul_le_mul hi hcard)

theorem query_lower (hs : s ≤ 2^b) (r : Fin s → ℕ) (M : Finset (Fin s × Fin s))
    (hinv : ∀ p ∈ M, p.1 < p.2 ∧ r p.2 < r p.1)
    (hl : Set.InjOn Prod.fst (↑M : Set (Fin s × Fin s)))
    (hr : Set.InjOn Prod.snd (↑M : Set (Fin s × Fin s))) :
    (M.card : ℝ) / (4*((b:ℝ)+1)) ≤ ∑ i, ((Finset.univ.filter (fun q : Query b =>
      violation r i q)).card : ℝ) / (Fintype.card (Query b) : ℝ) := by
  apply (div_le_iff₀ (by positivity)).mpr
  apply (inversion_weight r M hinv hl hr).trans
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  change _ ≤ ((hits b r i).card : ℝ) / _ * _
  have hcard := card_eq_sum_card_fiberwise (s := hits b r i) (t := univ) (f := destIdx i)
    (fun _ _ => mem_univ _)
  rw [hcard,Nat.cast_sum,div_eq_mul_inv,sum_mul,sum_mul,mul_sum]
  apply sum_le_sum
  intro j _
  simp only [Query,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat]
  split
  · rename_i h
    have hd : (0:ℝ) < ((j.val-i.val : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h.1
    have hc : (2:ℝ)^b ≤ 2 * ((j.val-i.val : ℕ):ℝ) *
        (((hits b r i).filter (fun q => destIdx i q = j)).card : ℝ) := by
      exact_mod_cast count_dest hs r i j h.1 h.2
    field_simp
    linarith only [hc]
  · rw [mul_zero]; positivity

end XYSort
end

-- Solutions.ComparisonTail
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem divsum {α : Type} (s : Finset α) (f : α → ℝ) (y : ℝ) : (∑ a ∈ s, f a) / y = ∑ a ∈ s, f a / y := by simp_rw [div_eq_mul_inv, sum_mul]

private theorem single_moment (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp (-(if p w then 1 else 0 : ℝ))) ≤
    Real.exp (-(((univ.filter p).card : ℝ) / Fintype.card Ω) / 2) * Fintype.card Ω := by
  have h1 : Real.exp (-1) ≤ (1:ℝ)/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 1]
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 - (if p w then 1 else 0 : ℝ) / 2) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (-(((univ.filter p).card : ℝ) / Fintype.card Ω) / 2 + 1) * Fintype.card Ω := by
      rw [sum_sub_distrib, ← divsum, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem comparison_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) :
    ((univ.filter (fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card ≤ k)).card : ℝ) ≤
      Real.exp ((k:ℝ) - μ/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => S x ≤ k)
  let f := fun i w => Real.exp (-(if bad i w then 1 else 0 : ℝ))
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp (-(S x : ℝ)) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp (-(S x : ℝ))) ≤
      Real.exp (-(μ / 2)) * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (-(q i) / 2) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_moment (bad i)
      _ = Real.exp (-(∑ i, q i) / 2) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, ← divsum, sum_neg_distrib,
          prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Real.exp_le_exp.mpr
        change μ ≤ ∑ i, q i at hμ
        linarith
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp k * Real.exp (-(S x : ℝ)) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x : Fin s → Ω, Real.exp k * Real.exp (-(S x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

theorem comparison_union {α : Type} [DecidableEq Ω]
    (F : Finset α) (bad : α → Fin s → Ω → Prop)
    [∀ a i, DecidablePred (bad a i)] (k : ℕ) (μ : ℝ)
    (hμ : ∀ a ∈ F, μ ≤ ∑ i, ((univ.filter (bad a i)).card : ℝ) / Fintype.card Ω) :
    ((F.biUnion (fun a => univ.filter (fun x : Fin s → Ω =>
      (univ.filter (fun i => bad a i (x i))).card ≤ k))).card : ℝ) ≤
      (F.card : ℝ) * Real.exp ((k:ℝ) - μ/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let B := fun a => univ.filter (fun x : Fin s → Ω =>
    (univ.filter (fun i => bad a i (x i))).card ≤ k)
  calc
    ((F.biUnion B).card : ℝ) ≤ ((∑ a ∈ F, (B a).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _a ∈ F, Real.exp ((k:ℝ) - μ/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a ha => comparison_tail (bad a) k μ (hμ a ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end XYSort
end

-- Solutions.Transfer
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {d s b : ℕ} [NeZero d]
theorem sample_transfer (x : V → Fin d) (a r : V → ℕ) (e : Fin s → V)
    (he : StrictMono (a ∘ e)) (hx : ∀ v, x v = 0 ↔ ∃ i, e i = v)
    (M : Finset (V × V)) (hm : IsMatching M) (hi : InvSet a r M) :
    ∃ P : Finset (Fin s × Fin s), retained M x ≤ P.card ∧
      (∀ p ∈ P, p.1 < p.2 ∧ (r ∘ e) p.2 < (r ∘ e) p.1) ∧
      Set.InjOn Prod.fst (↑P : Set (Fin s × Fin s)) ∧
      Set.InjOn Prod.snd (↑P : Set (Fin s × Fin s)) := by
  let f : Fin s × Fin s → V × V := fun p => (e p.1,e p.2)
  let P := univ.filter fun p => f p ∈ M
  have inj : Function.Injective e := Function.Injective.of_comp he.injective
  have fi : Function.Injective f := fun p q h =>
    Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))
  have mem (p) (h : p ∈ P) : f p ∈ M := (mem_filter.mp h).2
  refine ⟨P,?_,?_,?_,?_⟩
  · apply le_trans _ (card_image_le (f := f) (s := P))
    apply card_le_card
    intro p hp
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hp
    obtain ⟨i,ei⟩ := (hx _).mp h1
    obtain ⟨j,ej⟩ := (hx _).mp h2
    have eq : f (i,j) = p := Prod.ext ei ej
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hp⟩,eq⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := hi _ (mem p hp)
    exact ⟨he.lt_iff_lt.mp h1,h2⟩
  · intro p hp q hq h
    by_contra ne
    exact (hm.2 _ (mem p hp) _ (mem q hq) (fun h => ne (fi h))).1 (congrArg e h)
  · intro p hp q hq h
    by_contra ne
    exact (hm.2 _ (mem p hp) _ (mem q hq) (fun h => ne (fi h))).2.2.2 (congrArg e h)

noncomputable def undetected (a : V → ℕ) (F : Finset (V → ℕ)) (m h b : ℕ)
    (e : Fin s → V) : Finset (Fin s → Query b) := by
  classical
  exact (F.filter fun r => ¬ CloseOrder a r (2*m)).biUnion fun r =>
    univ.filter fun y : Fin s → Query b => misses r e y ≤ h

omit [Fintype V] [DecidableEq V] in
theorem mem_undetected (a : V → ℕ) (F : Finset (V → ℕ)) (m h b : ℕ)
    (e : Fin s → V) (y : Fin s → Query b) :
    y ∈ undetected a F m h b e ↔
    ∃ r ∈ F, ¬ CloseOrder a r (2*m) ∧ misses r e y ≤ h := by
  classical
  simp [undetected,and_assoc]

theorem undetected_bound (hs : s ≤ 2^b) (a : V → ℕ) (F : Finset (V → ℕ))
    (m k h : ℕ) (x : V → Fin d) (e : Fin s → V)
    (he : StrictMono (a ∘ e)) (hx : ∀ v, x v = 0 ↔ ∃ i, e i = v)
    (good : ∀ r ∈ F, ¬ CloseOrder a r (2*m) →
        ∃ M, IsMatching M ∧ InvSet a r M ∧ k ≤ retained M x) :
    ((undetected a F m h b e).card : ℝ) ≤
      (F.card : ℝ) * Real.exp ((h:ℝ) - ((k:ℝ)/(4*((b:ℝ)+1)))/2) *
        (Fintype.card (Fin s → Query b) : ℝ) := by
  classical
  let G := F.filter fun r => ¬ CloseOrder a r (2*m)
  let bad := fun (r : V → ℕ) (i : Fin s) (q : Query b) => violation (r ∘ e) i q = true
  have : NeZero (2^b : ℕ) := ⟨by positivity⟩
  have hb : ∀ r ∈ G, (k:ℝ)/(4*((b:ℝ)+1)) ≤
      ∑ i, ((univ.filter (bad r i)).card : ℝ) / Fintype.card (Query b) := by
    intro r hr
    obtain ⟨hr,hfar⟩ := mem_filter.mp hr
    obtain ⟨M,hm,hi,hk⟩ := good r hr hfar
    obtain ⟨P,hc,hp,hl,hu⟩ := sample_transfer x a r e he hx M hm hi
    apply le_trans _ (query_lower hs (r ∘ e) P hp hl hu)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hk.trans hc)) (by positivity)
  have hu := comparison_union G bad h ((k:ℝ)/(4*((b:ℝ)+1))) hb
  apply hu.trans
  have gc : G.card ≤ F.card := card_filter_le _ _
  gcongr

end XYSort
end

-- Solutions.SampleEnum
section
namespace XYSort
open Finset
theorem sample_enum {V : Type} [Fintype V] {d s : ℕ} [NeZero d] (a : V → ℕ)
    (ha : Function.Injective a) (x : V → Fin d) (hx : sampleSize x = s) :
    ∃ e : Fin s → V, StrictMono (a ∘ e) ∧ ∀ v, x v = 0 ↔ ∃ i, e i = v := by
  let S := univ.filter (fun v => x v = 0)
  let R := S.image a
  have hc : R.card = s := (card_image_of_injective S ha).trans hx
  have pre (i : Fin s) : ∃ v ∈ S, a v = R.orderEmbOfFin hc i :=
    mem_image.mp (R.orderEmbOfFin_mem hc i)
  choose e he heq using pre
  refine ⟨e, ?_, ?_⟩
  · intro i j hij
    simp only [Function.comp_apply, heq]
    exact (R.orderEmbOfFin hc).strictMono hij
  · intro v
    constructor
    · intro hv
      have hin : a v ∈ Set.range (R.orderEmbOfFin hc) := by
        rw [range_orderEmbOfFin]
        exact mem_image_of_mem a (mem_filter.mpr ⟨mem_univ v,hv⟩)
      obtain ⟨i, hi⟩ := hin
      exact ⟨i, ha ((heq i).trans hi)⟩
    · rintro ⟨i,rfl⟩
      exact (mem_filter.mp (he i)).2

end XYSort
end

-- Solutions.ComparisonStage
section
namespace XYSort
open Finset
noncomputable def failedQueries {n s : ℕ} (a : Cell n → ℕ) (m h b : ℕ)
    (e : Fin s → Cell n) :=
  undetected a (allRanks n) m h b e

theorem detects {n s b : ℕ} {a : Cell n → ℕ} {m h : ℕ}
    {e : Fin s → Cell n} {y : Fin s → Query b}
    (good : y ∉ failedQueries a m h b e) (A B : Fin n → ℤ)
    (few : misses (sumRank A B) e y ≤ h) :
    CloseOrder a (sumRank A B) (2*m) := by
  by_contra bad
  exact good ((mem_undetected _ _ _ _ _ _ _).mpr
    ⟨_,sumRank_mem A B,bad,few⟩)

theorem comparison_stage {n d b : ℕ} [NeZero d] (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hs : (n^2+1)/d ≤ 2^b) (a : Cell n → ℕ) (ha : Function.Injective a)
    (m k h : ℕ) :
    let Ω := samples n d
    let s := (n^2+1)/d
    let F := (n^3+1)^(2*n)
    Ω.Nonempty ∧ ∃ E : (Cell n → Fin d) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (a ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ B ⊆ Ω,
      (2*d^2)^m * B.card ≤ F * 2^k * (2*d^2 - 1)^m * (n^2+1) * Ω.card ∧
      ∀ x ∈ Ω, x ∉ B →
        ((failedQueries a m h b (E x)).card : ℝ) ≤
        (F:ℝ)*Real.exp ((h:ℝ) - ((k:ℝ)/(4*((b:ℝ)+1)))/2) *
          (Fintype.card (Fin s → Query b) : ℝ) := by
  classical
  intro Ω s F
  have hc : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,pow_two]
  have h0 := sample_orders hd a (allRanks n) (fun _ h => (mem_allRanks.mp h).1) m k
  rw [hc] at h0
  obtain ⟨pos,B,sub,prob,good⟩ := h0
  have : Nonempty (Cell n) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  have enum (x : Cell n → Fin d) (hx : x ∈ Ω) :=
    sample_enum (s := s) a ha x (mem_filter.mp hx).2
  choose! E he using enum
  have H : (allRanks n).card ≤ F := allRanks_card n
  refine ⟨card_pos.mp pos,E,he,B,sub,prob.trans (by gcongr; exact fun _ h => h),?_⟩
  intro x hx hb
  apply (undetected_bound hs a (allRanks n) m k h x (E x)
    (he x hx).1 (he x hx).2 (good x hx hb)).trans
  gcongr

end XYSort
end

-- Solutions.Joint
section
namespace XYSort
open Finset
theorem sample_exp_bound {d m F k N b u : ℕ} (hd : 2 ≤ d)
    (hsamp : (2*d^2)^m * b ≤ F * 2^k * (2*d^2 - 1)^m * (N+1) * u) :
    (b : ℝ) ≤ (F : ℝ) * (N+1) * Real.exp ((k:ℝ)*Real.log 2 - m/(2*(d:ℝ)^2)) * u := by
  have hh : 1 ≤ 2*d^2 := by
    have : 0 < d := by omega
    exact Nat.succ_le_of_lt (by positivity)
  let a : ℝ := 2*(d:ℝ)^2
  have ha : 1 ≤ a := by unfold a; exact_mod_cast hh
  have hp : 0 < a := by linarith
  have hw : (a-1)^m ≤ Real.exp (-(m:ℝ) / a) * a^m := by
    rw [show -(m:ℝ) / a = (m:ℝ) * (-1/a) by ring, Real.exp_nat_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    calc
      _ = (-1/a + 1) * a := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp.le
  have cast := (Nat.cast_le (α := ℝ)).mpr hsamp
  push_cast [Nat.cast_sub hh] at cast
  change a^m * (b:ℝ) ≤ (F:ℝ) * 2^k * (a-1)^m * (N+1) * u at cast
  apply (mul_le_mul_iff_of_pos_left (pow_pos hp m)).mp
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2), ← neg_div]
  calc
    _ ≤ _ := cast
    _ ≤ (F:ℝ) * 2^k * (Real.exp (-(m:ℝ) / a) * a^m) * (N+1) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)) (by positivity)
    _ = _ := by unfold a; ring

theorem joint {X Y : Type} [DecidableEq Y] [Fintype Y] [Nonempty Y]
    (Ω B : Finset X) (hΩ : Ω.Nonempty) (hB : B ⊆ Ω)
    (d m F k N : ℕ) (hd : 2 ≤ d)
    (hsamp : (2*d^2)^m * B.card ≤ F * 2^k * (2*d^2 - 1)^m * (N+1) * Ω.card)
    (Bad : X → Finset Y) (h μ : ℝ)
    (hbad : ∀ x ∈ Ω, x ∉ B → ((Bad x).card : ℝ) ≤ (F:ℝ)*Real.exp (h-μ/2)*Fintype.card Y) :
    (((Ω ×ˢ univ).filter (fun p : X × Y => p.2 ∈ Bad p.1)).card : ℝ) /
      ((Ω.card : ℝ) * Fintype.card Y) ≤
      (F:ℝ) * (N+1) * Real.exp ((k:ℝ)*Real.log 2 - m/(2*(d:ℝ)^2)) +
      F * Real.exp (h-μ/2) := by
  classical
  have hx : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hΩ)
  have hy : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ (mul_pos hx hy)).mpr
  have hev : Ω.filter (fun x => x ∈ B) = B := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hB h,h⟩⟩
  have hf : ∀ x : X, univ.filter (fun y => y ∈ Bad x) = Bad x := by
    intro x; ext y; simp
  have hb := sample_exp_bound hd hsamp
  calc
    _ = ∑ x ∈ Ω, ((Bad x).card : ℝ) := by
      rw [← sum_boole, sum_product]
      simp_rw [sum_boole, hf]
    _ ≤ ∑ x ∈ Ω, ((if x ∈ B then (Fintype.card Y : ℝ) else 0) +
        (F:ℝ)*Real.exp (h-μ/2)*Fintype.card Y) := by
      apply sum_le_sum
      intro x hΩx
      split
      · exact le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
      · rename_i hn
        rw [zero_add]
        exact hbad x hΩx hn
    _ = (B.card : ℝ) * Fintype.card Y + Ω.card * ((F:ℝ)*Real.exp (h-μ/2)*Fintype.card Y) := by
      rw [sum_add_distrib, ← sum_filter, hev, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right hb hy.le
      linarith only [h']

end XYSort
end

-- Solutions.FailureBound
section
namespace XYSort
theorem failure_bound {n d b m k h : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (h1 : 24*(n:ℝ)*Real.log n ≤ (m:ℝ)/(2*(d:ℝ)^2) - (k:ℝ)*Real.log 2)
    (h2 : 24*(n:ℝ)*Real.log n ≤ (k:ℝ)/(8*((b:ℝ)+1)) - h) :
    (((n^3+1)^(2*n) : ℕ):ℝ)*((n:ℝ)^2+1)*Real.exp ((k:ℝ)*Real.log 2 - (m:ℝ)/(2*(d:ℝ)^2)) +
    (((n^3+1)^(2*n) : ℕ):ℝ)*Real.exp ((h:ℝ) - ((k:ℝ)/(4*((b:ℝ)+1)))/2) ≤ 1/(n:ℝ)^9 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hpow : Real.exp (-(24*(n:ℝ)*Real.log n)) = ((n:ℝ)^(24*n))⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    rw [← Real.exp_log (pow_pos hp (24*n)),Real.log_pow]
    simp
  have ha : Real.exp ((k:ℝ)*Real.log 2 - (m:ℝ)/(2*(d:ℝ)^2)) ≤ ((n:ℝ)^(24*n))⁻¹ := by
    rw [← hpow,Real.exp_le_exp]; linarith
  have hb : Real.exp ((h:ℝ) - ((k:ℝ)/(4*((b:ℝ)+1)))/2) ≤ ((n:ℝ)^(24*n))⁻¹ := by
    rw [← hpow,Real.exp_le_exp,show ((k:ℝ)/(4*((b:ℝ)+1)))/2 = (k:ℝ)/(8*((b:ℝ)+1)) by field_simp; ring]
    linarith
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity)))
  push_cast
  have hsq : (2:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have hcu : (n:ℝ)^2 + 2 ≤ (n:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (n:ℝ))]
  have hfour : (n:ℝ)^3 + 1 ≤ (n:ℝ)^4 := by
    nlinarith [mul_le_mul_of_nonneg_left hn' (pow_nonneg hp.le 3)]
  have hle : ((n:ℝ)^3 + 1)^(2*n) * ((n:ℝ)^2+2) * (n:ℝ)^9 ≤ (n:ℝ)^(24*n) := calc
    _ ≤ ((n:ℝ)^4)^(2*n) * (n:ℝ)^3 * (n:ℝ)^9 :=
       mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hfour _) hcu
         (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega)
  field_simp
  linarith only [hle]

end XYSort
end

-- Solutions.OrderGuarantee
section
namespace XYSort
open Finset
theorem order_guarantee {n d b m k h : ℕ} [NeZero d] (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hs : (n^2+1)/d ≤ 2^b) (a : Cell n → ℕ) (ha : Function.Injective a)
    (h1 : 24*(n:ℝ)*Real.log n ≤ (m:ℝ)/(2*(d:ℝ)^2) - (k:ℝ)*Real.log 2)
    (h2 : 24*(n:ℝ)*Real.log n ≤ (k:ℝ)/(8*((b:ℝ)+1)) - h) :
    let Ω := samples n d
    let s := (n^2+1)/d
    Ω.Nonempty ∧ ∃ E : (Cell n → Fin d) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (a ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin d) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤ 1/(n:ℝ)^9 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad → ∀ A B : Fin n → ℤ,
        misses (sumRank A B) (E x) y ≤ h → CloseOrder a (sumRank A B) (2*m) := by
  intro Ω s
  obtain ⟨pos,E,enum,B,sub,prob,hb⟩ := comparison_stage hn hd hs a ha m k h
  let Bad := fun x => failedQueries a m h b (E x)
  have : NeZero (2^b : ℕ) := ⟨by positivity⟩
  have lim := joint Ω B pos sub d m ((n^3+1)^(2*n)) k (n^2) hd prob Bad h
    ((k:ℝ)/(4*((b:ℝ)+1))) hb
  rw [Nat.cast_pow (α := ℝ) n 2] at lim
  refine ⟨pos,E,enum,_,lim.trans (failure_bound hn hd h1 h2),?_⟩
  intro x hx y hy A C
  apply detects
  intro hit
  exact hy (mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,hit⟩)

end XYSort
end

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

theorem room {n h b p : ℕ} (hp : 0 < p) (hn : 2 ≤ n)
    (he : 1 ≤ ell n) (hb : b ≤ 2*ell n)
    (large : (10000 * (ell n)^38)^p ≤ n)
    (few : h^p * n ≤ (n^2)^p) :
    2 * (4 * (8 * (b+1) * (24*n*ell n+h)) * (Lpar n ^ 4)^2) ≤ n^2 / (Lpar n)^10 := by
  have ep : 0 < ell n := he
  have np : 0 < n := by omega
  have H : 10000 * (ell n)^38 ≤ n :=
    (show 10000 * (ell n)^38 ≤ (10000 * (ell n)^38)^p by
      simpa using Nat.pow_le_pow_right (show 0 < 10000 * (ell n)^38 by positivity) hp).trans large
  have hh : h * (10000 * (ell n)^38) ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left hp.ne').mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ large).trans few
  have hsmall : h * (10000 * (ell n)^37) ≤ n^2 :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ep (by decide)))) hh
  have hn2 := Nat.mul_le_mul_left n H
  apply (Nat.le_div_iff_mul_le (by unfold Lpar; positivity)).mpr
  have h3 : b+1 ≤ 3*ell n := by omega
  unfold Lpar
  calc
    _ ≤ 2 * (4 * (8 * (3*ell n) * (24*n*ell n+h)) * (((ell n)^2) ^ 4)^2) * ((ell n)^2)^10 := by
      gcongr
    _ = 4608*n*(ell n)^38 + 192*h*(ell n)^37 := by ring
    _ ≤ _ := by nlinarith only [hn2,hsmall,Nat.zero_le (n*(ell n)^38),Nat.zero_le (h*(ell n)^37)]

end XYSort
end

-- Solutions.BinCuts
section
namespace XYSort
open Finset
theorem mem_allowedCuts {N c : ℕ} {W : ℕ → ℕ} :
    c ∈ allowedCuts N W ↔ c + 1 < N ∧ binScan W (c+1) = 0 ∧ binReverse N W (c+1) = 0 := by
  simp only [allowedCuts, forbiddenCuts, mem_sdiff, mem_range, mem_filter]
  omega

end XYSort
end

-- Solutions.BlockFeasible
section
namespace XYSort
open Finset
open scoped Classical
namespace Blocks
variable {P G : Type} [Fintype P] [Fintype G]
variable {C : Finset ℕ} {W : ℕ → ℕ} {μ : ℕ → ℝ}
variable {n ℓ b : ℕ} {g : ℝ}
theorem sum_binWeight {ι : Type} (S : Finset ι) (p w : ι → ℕ) (B : Finset ℕ) :
    ∑ i ∈ B, binWeight S p w i = ∑ j ∈ S with p j ∈ B, w j := by
  simp only [binWeight, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]

end Blocks
end XYSort
end

-- Solutions.BlockSystem
section
namespace XYSort.Blocks
open Finset
variable {G : Type} [Fintype G] {M q N n H k a : ℕ}
    {good P : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
/-- The original form is unchanged by the relabelling of coordinates. -/
theorem eval_reindex {m : Fin N → ℕ} (e : Listed m ≃ G) (x : G → ℝ) (c : G → ℤ) :
    Forest.eval (x ∘ e) (c ∘ e) = Forest.eval x c :=
  e.sum_comp (fun i => (c i : ℝ) * x i)

theorem mass_reindex {m : Fin N → ℕ} (e : Listed m ≃ G) (c : G → ℤ) :
    Forest.mass (c ∘ e) = Forest.mass c :=
  e.sum_comp (fun i => (c i).natAbs)

namespace Plan
end Plan
end XYSort.Blocks
end

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
/-- Shift in bits, with r the bit bounds and V the pivot weights of blocks. -/
def shift (ℓ : ℕ) (r V : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => shift ℓ r V i + r i + V i + V (i+1) + 100 * ℓ

variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
theorem shift_step :
    shift ℓ r V (i+1) = shift ℓ r V i + r i + V i + V (i+1) + 100 * ℓ := rfl

/-- Each interior weight is paid twice. -/
theorem shift_prefix (ℓ : ℕ) (r V : ℕ → ℕ) (i : ℕ) :
    shift ℓ r V i + V 0 = (∑ k ∈ range i, r k) + (∑ k ∈ range i, V k) +
      (∑ k ∈ range (i+1), V k) + i * (100 * ℓ) := by
  induction i with
  | zero => simp [shift]
  | succ i ih =>
    rw [shift_step, sum_range_succ r, sum_range_succ V (i+1),
      sum_range_succ V i, Nat.succ_mul i (100 * ℓ)]
    rw [sum_range_succ V i] at ih
    omega

/-- A single bound on all shifts, including the length of the shifted value. -/
theorem shift_bound (ℓ : ℕ) (r V : ℕ → ℕ) (hi : i < N) :
    shift ℓ r V i + r i ≤ (∑ k ∈ range N, r k) + 2 * (∑ k ∈ range N, V k) +
      N * (100 * ℓ) := by
  have a : (∑ k ∈ range (i+1), r k) ≤ ∑ k ∈ range N, r k :=
    sum_le_sum_of_subset (range_mono hi)
  rw [sum_range_succ] at a
  have b : (∑ k ∈ range (i+1), V k) ≤ ∑ k ∈ range N, V k :=
    sum_le_sum_of_subset (range_mono hi)
  have c : (∑ k ∈ range i, V k) ≤ ∑ k ∈ range N, V k :=
    sum_le_sum_of_subset (range_mono hi.le)
  have d := Nat.mul_le_mul_right (100 * ℓ) hi.le
  have e := shift_prefix ℓ r V i
  omega

theorem shift_gap (ℓ : ℕ) (r V : ℕ → ℕ) (hij : i < j) :
    shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k) + 100 * ℓ ≤ shift ℓ r V j := by
  induction j,hij using Nat.le_induction with
  | base =>
    rw [shift_step, sum_Icc_succ_top (by omega), Icc_self, sum_singleton]
    omega
  | succ j hj ih =>
    rw [shift_step, sum_Icc_succ_top (by omega)]
    omega

theorem blockNo_le (C : Finset ℕ) (a : ℕ) : blockNo C a ≤ C.card := card_filter_le _ _

theorem blockNo_mono (C : Finset ℕ) : Monotone (blockNo C) := by
  intro a b hab
  exact card_le_card (monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab)

theorem blockNo_eq {a : ℕ} (hab : a ≤ b) :
    blockNo C a = blockNo C b ↔ localBin C b a := by
  have sub : C.filter (· < a) ⊆ C.filter (· < b) :=
    monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab
  constructor
  · intro h
    refine ⟨hab,?_⟩
    rintro ⟨c,hc,ha,hb⟩
    have he := eq_of_subset_of_card_le sub (le_of_eq h.symm)
    have hm : c ∈ C.filter (· < b) := mem_filter.mpr ⟨hc,hb⟩
    rw [← he] at hm
    exact (mem_filter.mp hm).2.not_ge ha
  · rintro ⟨_,hn⟩
    unfold blockNo
    apply le_antisymm (card_le_card sub)
    apply card_le_card
    intro c hc
    obtain ⟨hc,hb⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc,lt_of_not_ge (fun ha => hn ⟨c,hc,ha,hb⟩)⟩

/-- Aggregate the bin weights into consecutive block weights. -/
def blockWeight (N : ℕ) (C : Finset ℕ) (W : ℕ → ℕ) : ℕ → ℕ :=
  binWeight (range N) (blockNo C) W

theorem sum_blockWeight (N : ℕ) (C : Finset ℕ) (W : ℕ → ℕ) :
    ∑ k ∈ range (C.card + 1), blockWeight N C W k = ∑ i ∈ range N, W i := by
  rw [blockWeight, sum_binWeight, filter_true_of_mem]
  exact fun i _ => mem_range.mpr (Nat.lt_succ_of_le (blockNo_le C i))

theorem blockWeight_interval {a : ℕ} (C : Finset ℕ) (W : ℕ → ℕ) (hb : b < N) :
    ∑ i ∈ Icc a b, W i ≤ ∑ k ∈ Icc (blockNo C a) (blockNo C b), blockWeight N C W k := by
  rw [blockWeight, sum_binWeight]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨ha,h⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (h.trans_lt hb),
    mem_Icc.mpr ⟨blockNo_mono C ha,blockNo_mono C h⟩⟩

/-- Every shifted value fits the same total bit budget. -/
theorem block_shift_bound (ℓ N : ℕ) (C : Finset ℕ) (r W : ℕ → ℕ) (a : ℕ) :
    shift ℓ r (blockWeight N C W) (blockNo C a) + r (blockNo C a) ≤
      (∑ k ∈ range (C.card+1), r k) + 2 * (∑ i ∈ range N, W i) +
        (C.card+1) * (100 * ℓ) := by
  have h := shift_bound ℓ r (blockWeight N C W) (Nat.lt_succ_of_le (blockNo_le C a))
  rwa [sum_blockWeight] at h

/-- Shifted contribution from any earlier block. The spare 100ℓ bits
absorb the polynomial coefficient and the number of summands. -/
theorem earlier_shift {α x : ℝ} (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hij : i < j)
    (hα : |α| ≤ (n:ℝ)^4 * 2^(∑ k ∈ Icc i j, V k))
    (hx : |x| ≤ 2^(r i)) :
    |α * ((2:ℝ)^(shift ℓ r V i) * x)| ≤ 2^(shift ℓ r V j) / (n:ℝ)^50 := by
  have hnr : (n:ℝ) ≤ 2^ℓ := by exact_mod_cast hℓ
  have hgap := shift_gap ℓ r V hij
  rw [le_div_iff₀ (by positivity), abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(shift ℓ r V i))]
  calc
    _ ≤ ((n:ℝ)^4 * 2^(∑ k ∈ Icc i j, V k)) * (2^(shift ℓ r V i) * 2^(r i)) *
        (n:ℝ)^50 := by gcongr
    _ = (2:ℝ)^(shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k)) * (n:ℝ)^54 := by
      rw [pow_add,pow_add]; ring
    _ ≤ (2:ℝ)^(shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k)) * ((2:ℝ)^ℓ)^54 := by gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Shift prescribed for a bin, shared by all bins of its block. -/
def binShift (ℓ N : ℕ) (C : Finset ℕ) (r W : ℕ → ℕ) (a : ℕ) : ℕ :=
  shift ℓ r (blockWeight N C W) (blockNo C a)

variable {P G : Type} [Fintype P] [Fintype G]
/-- A family of terms (pivots or gaps) after shifting is bounded below by
its local sum times the block scale, less a term for each variable. -/
theorem shift_family
    (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hb : b < N)
    (p : P → ℕ) (α v : P → ℝ)
    (hp : ∀ k, α k ≠ 0 → p k ≤ b)
    (hα : ∀ k, α k ≠ 0 → |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (p k) b, W i))
    (hv : ∀ k, α k ≠ 0 → |v k| ≤ 2^(r (blockNo C (p k)))) :
    let f := binShift ℓ N C r W
    (2:ℝ)^(f b) * (∑ k with localBin C b (p k), α k * v k) -
        Fintype.card P * (2^(f b) / (n:ℝ)^50) ≤
      ∑ k, α k * (2^(f (p k)) * v k) := by
  intro f
  let E : ℝ := 2^(f b) / (n:ℝ)^50
  have hE : 0 ≤ E := by unfold E; positivity
  rw [sum_filter,mul_sum,← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  by_cases h : α k = 0
  · simp [h, show (0:ℝ) ≤ 2^(f b) / (n:ℝ)^50 from hE]
  have hl := hp k h
  split_ifs with hs
  · have eq : f (p k) = f b := by
      dsimp [f, binShift]
      rw [(blockNo_eq hl).mpr hs]
    rw [eq, mul_left_comm]
    exact sub_le_self _ hE
  · rw [mul_zero, zero_sub]
    have hij : blockNo C (p k) < blockNo C b :=
      lt_of_le_of_ne (blockNo_mono C hl) (fun he => hs ((blockNo_eq hl).mp he))
    have hα' : |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (blockNo C (p k)) (blockNo C b),
        blockWeight N C W i) :=
      (hα k h).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (blockWeight_interval C W hb)) (by positivity))
    exact (abs_le.mp (earlier_shift hn hℓ hij hα' (hv k h))).1

/-- Combining the blocks, Section 5.6. For a local row with margin one,
reinserting all earlier pivot and gap terms preserves strict positivity.
The same shift function is used for every row and both families. -/
theorem shifted_row
    (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hb : b < N)
    (hcount : Fintype.card P + Fintype.card G < n^50)
    (p : P → ℕ) (s : G → ℕ) (α : P → ℝ) (c : G → ℤ) (v : P → ℝ) (D : G → ℝ)
    (hp : ∀ k, α k ≠ 0 → p k ≤ b)
    (hα : ∀ k, α k ≠ 0 → |α k| ≤ 2^(∑ i ∈ Icc (p k) b, W i))
    (hc : Forest.mass c ≤ n^4)
    (hs : ∀ k, c k ≠ 0 → s k ≤ b)
    (hv : ∀ k, α k ≠ 0 → |v k| ≤ 2^(r (blockNo C (p k))))
    (hD : ∀ k, c k ≠ 0 → |D k| ≤ 2^(r (blockNo C (s k))))
    (hlocal : 1 ≤ blockForm C b p s α c v D) :
    let f := binShift ℓ N C r W
    0 < (∑ k, α k * (2^(f (p k)) * v k)) + ∑ k, (c k : ℝ) * (2^(f (s k)) * D k) := by
  intro f
  have ha : ∀ k, α k ≠ 0 → |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (p k) b, W i) := by
    intro k hk
    have hpw : (1:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast Nat.one_le_pow 4 n hn
    exact (hα k hk).trans (le_mul_of_one_le_left (by positivity) hpw)
  have hg : ∀ k, (c k : ℝ) ≠ 0 → |(c k : ℝ)| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (s k) b, W i) := by
    intro k _
    have hm : (c k).natAbs ≤ n^4 :=
      (single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans hc
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact le_trans (by exact_mod_cast hm : ((c k).natAbs:ℝ) ≤ (n:ℝ)^4)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have A := shift_family hn hℓ hb p α v hp ha hv
  have B := shift_family (C := C) (r := r) hn hℓ hb s (fun k => c k) D
    (fun k h => hs k (by exact_mod_cast h)) hg (fun k h => hD k (by exact_mod_cast h))
  have small : ((Fintype.card P:ℝ) + Fintype.card G) * (2^(f b) / (n:ℝ)^50) < 2^(f b) := by
    have hnr : (Fintype.card P:ℝ) + Fintype.card G < (n:ℝ)^50 := by exact_mod_cast hcount
    exact (mul_lt_mul_of_pos_right hnr (by positivity : 0 < (2:ℝ)^(f b) / (n:ℝ)^50)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  unfold blockForm at hlocal
  have large := mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ (2:ℝ)^(f b))
  dsimp only [f] at small large ⊢
  linarith only [A,B,small,large]

end XYSort.Blocks
end

-- Solutions.BlockMatrix
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {G : Type} {M n H k a b q : ℕ}
namespace Plan
variable (A : Plan M G)
def coordBlock (H : ℕ) : A.Coord → ℕ
  | .inl j => blockNo (A.cuts H) (A.bin j)
  | .inr x => blockNo (A.cuts H) x.1.val

theorem coordBlock_eq {x : A.Coord} (hx : x ∈ A.cols H a b) : A.coordBlock H x = b := by
  rcases mem_union.mp hx with hj₀ | hi₀
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hj₀
    exact (mem_filter.mp hj).2
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hi₀
  obtain ⟨r,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

theorem pivot_mem {t : Fin M} (ht : blockNo (A.cuts H) (A.bin t) = b)
    (j : A.P) (hj : j ∈ A.pivotTerms H t) : Sum.inl j ∈ A.cols H a b := by
  have local' := (mem_filter.mp hj).2
  refine mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
  exact ((blockNo_eq local'.1).mpr local').trans ht

theorem gap_mem {t : Fin M} (ht : blockNo (A.cuts H) (A.bin t) = b)
    (i : Listed A.m) (hi : i ∈ A.gapTerms H t) (r : ℕ) (hr : r ∈ range a) :
    A.chosen i r ∈ A.cols H a b := by
  have local' := (mem_filter.mp hi).2
  refine mem_union_right _ (mem_biUnion.mpr ⟨i.1,mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_biUnion.mpr ⟨r,hr,?_⟩⟩)
  · exact ((blockNo_eq local'.1).mpr local').trans ht
  · exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i.2))

theorem coeff_sum (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b) (f : A.Coord → ℝ) :
    ∑ x ∈ A.cols H a b, (A.coeff H a c t x : ℝ) * f x =
      A.form H a c t (fun j => f (.inl j)) (fun i r j => f (A.repCol i r j)) := by
  simp only [coeff,Rat.cast_add,Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_intCast,
    add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  unfold form blockForm
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl ?_
    intro j hj
    rw [sum_ite_eq,if_pos (A.pivot_mem ht j hj)]
  · rw [sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    rw [sum_comm,represented,mul_sum]
    refine sum_congr rfl ?_
    intro r hr
    rw [sum_ite_eq,if_pos (A.gap_mem ht i hi r hr)]
    rfl

theorem eval_of_coord (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b)
    (x : Fin (A.cols H a b).card → ℝ) (f : A.Coord → ℝ)
    (hf : ∀ j : A.cols H a b, f j = x (A.index H a b j)) :
    ∑ j, (A.matrix H a b c t j : ℝ) * x j =
      A.form H a c t (fun j => f (.inl j)) (fun i r j => f (A.repCol i r j)) := by
  rw [← A.coeff_sum c ht,← sum_coe_sort (A.cols H a b),← (A.index H a b).sum_comp]
  apply sum_congr rfl
  intro j _
  rw [matrix,Equiv.symm_apply_apply,hf]

end Plan
namespace Valid
end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
end XYSort.Blocks.Plan
end

-- Solutions.RoundBudget
section
namespace XYSort
theorem clog_four (n : ℕ) : Nat.clog 2 (4*n) ≤ ell n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  omega

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
theorem lightR_range {n : ℕ} (hn : 0 < n) : n ≤ (lightR n)^2 ∧
    (lightR n - 1)^2 < n ∧ (lightR n)^2 ≤ 4*n := by
  have hu := Nat.lt_succ_sqrt' (n-1)
  rw [Nat.succ_eq_add_one] at hu
  have hl := Nat.sqrt_le' (n-1)
  unfold lightR
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · nlinarith [Nat.sub_add_cancel hn, Nat.zero_le ((n-1).sqrt),
      Nat.mul_self_le_mul_self (show (n-1).sqrt ≤ (n-1).sqrt + 1 by omega)]

end XYSort
end

-- Solutions.LightRoot
section
namespace XYSort
theorem rootCeil_bounds {n p : ℕ} (hn : 16 ≤ n) (hp : 8 ≤ p) :
    0 < rootCeil n p ∧ n ≤ (rootCeil n p)^p ∧
    (rootCeil n p - 1)^p < n ∧ (rootCeil n p)^4 ≤ n := by
  have hs : n ≤ (rootCeil n p)^p := by
    have h : n ≤ (rootCeil n p)^(p-1+1) := Nat.find_spec (root_ex n (p-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h
  have hr : 0 < rootCeil n p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (show p ≠ 0 by omega)] at hs
    omega
  have hl : (rootCeil n p - 1)^p < n := by
    have h := Nat.find_min (root_ex n (p-1)) (show rootCeil n p - 1 < rootCeil n p by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact lt_of_not_ge h
  refine ⟨hr,hs,hl,?_⟩
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 4).trans hn
  · have e : 2 ≤ rootCeil n p - 1 := by omega
    calc
      _ ≤ (2*(rootCeil n p - 1))^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
      _ = (rootCeil n p - 1)^8 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans hl.le

end XYSort
end

-- Solutions.Indegree
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem single_upper_moment (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp ((if p w then 1 else 0 : ℝ)/2)) ≤
    Real.exp (((univ.filter p).card : ℝ) / Fintype.card Ω) * Fintype.card Ω := by
  have h1 : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg] at h
    have h' : 1/2 ≤ (Real.exp (1/2))⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num : (0:ℝ) < 1/2) (Real.exp_pos _)] at h'
    simpa using h'
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 + (if p w then 1 else 0 : ℝ)) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (((univ.filter p).card : ℝ) / Fintype.card Ω + 1) * Fintype.card Ω := by
      rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem comparison_upper_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : (∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) ≤ μ) :
    ((univ.filter (fun x : Fin s → Ω => k ≤ (univ.filter (fun i => bad i (x i))).card)).card : ℝ) ≤
      Real.exp (μ - (k:ℝ)/2) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => k ≤ S x)
  let f := fun i w => Real.exp ((if bad i w then 1 else 0 : ℝ)/2)
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp ((S x : ℝ)/2) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum]
    simp_rw [div_eq_mul_inv, ← sum_mul, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp ((S x : ℝ)/2)) ≤
      Real.exp μ * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (q i) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_upper_moment (bad i)
      _ = Real.exp (∑ i, q i) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hμ) (Nat.cast_nonneg _)
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp (-(k:ℝ)/2) * Real.exp ((S x : ℝ)/2) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h : (k:ℝ) ≤ S x := Nat.cast_le.mpr (mem_filter.mp hx).2
      linarith
    _ ≤ ∑ x : Fin s → Ω, Real.exp (-(k:ℝ)/2) * Real.exp ((S x : ℝ)/2) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [sub_eq_add_neg, add_comm μ, ← mul_sum, Real.exp_add, mul_assoc, neg_div]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

theorem indegree_mean (b : ℕ) (j : Fin s) :
    (∑ i : Fin s, ((univ.filter (fun q : Query b => destination i q = j.val)).card : ℝ) /
      Fintype.card (Query b)) ≤ 1 := by
  have h (q : Query b) : (univ.filter (fun i : Fin s => destination i q = j.val)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hk).2
    unfold destination at h1 h2
    exact Fin.ext (by omega)
  have hq : 0 < (Fintype.card (Query b) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp_rw [div_eq_mul_inv, ← sum_mul, ← sum_boole]
  rw [sum_comm]
  simp_rw [sum_boole]
  rw [← div_eq_mul_inv, div_le_iff₀ hq]
  simpa using sum_le_sum (s := univ) (fun q _ => Nat.cast_le.mpr (h q) :
    ∀ q : Query b, q ∈ univ → ((univ.filter (fun i : Fin s => destination i q = j.val)).card : ℝ) ≤ (↑(1:ℕ):ℝ))

theorem indegree_tail (s b k : ℕ) :
    ((univ.biUnion (fun j : Fin s => univ.filter (fun x : Fin s → Query b =>
      k ≤ (univ.filter (fun i => destination i (x i) = j.val)).card))).card : ℝ) ≤
      (s : ℝ) * Real.exp (1 - (k:ℝ)/2) * (Fintype.card (Fin s → Query b) : ℝ) := by
  let B := fun j : Fin s => univ.filter (fun x : Fin s → Query b =>
    k ≤ (univ.filter (fun i => destination i (x i) = j.val)).card)
  calc
    ((univ.biUnion B).card : ℝ) ≤ ((∑ j, (B j).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _j : Fin s, Real.exp (1 - (k:ℝ)/2) * (Fintype.card (Fin s → Query b) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun j _ =>
        comparison_upper_tail (fun i q => destination i q = j.val) k 1 (indegree_mean b j)
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_assoc]

end XYSort
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

theorem enough_tests (n d b h : ℕ) (hd : 2 ≤ d) (hl : Real.log n ≤ (ell n : ℝ)) :
    let k := 8 * (b+1) * (24*n*ell n+h)
    let m : ℕ := 4*k*d^2
    24*(n:ℝ)*Real.log n ≤ (m:ℝ)/(2*(d:ℝ)^2) - (k:ℝ)*Real.log 2 ∧
    24*(n:ℝ)*Real.log n ≤ (k:ℝ)/(8*((b:ℝ)+1)) - h := by
  intro k m
  have H := mul_le_mul_of_nonneg_left hl (show 0 ≤ 24*(n:ℝ) by positivity)
  have dp : 0 < d := by omega
  constructor
  · have hk : 24*n*ell n ≤ k := by
      exact le_trans (Nat.le_add_right _ h) (Nat.le_mul_of_pos_left _ (by positivity))
    have hr : 24*(n:ℝ)*ell n ≤ (k:ℝ) := by exact_mod_cast hk
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have hm : (m:ℝ)/(2*(d:ℝ)^2) = 2*k := by unfold m; push_cast; field_simp; ring
    rw [hm]
    linarith only [H,hr,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) k) h2]
  · have hk : (k:ℝ)/(8*((b:ℝ)+1)) = 24*n*(ell n:ℝ) + h := by
      unfold k
      push_cast
      field_simp
    rw [hk]
    linarith

/-- Claim 3.2, with any fixed inverse-polynomial saving in the number of
violated comparisons. Taking p = 2000 covers the stated choice of δ. -/
theorem claim32 (p : ℕ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ (a : Cell n → ℕ), Function.Injective a →
      ∀ h : ℕ, h^p * n ≤ (n^2)^p →
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (a ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤ 1/(n:ℝ)^9 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad → ∀ A B : Fin n → ℤ,
        misses (sumRank A B) (E x) y ≤ h →
          CloseOrder a (sumRank A B) (n^2 / (Lpar n)^10) := by
  filter_upwards [eventually_ge_atTop 2, eventually_polylog (10000^p) (38*p)
    (by positivity)] with n hn hlarge
  obtain ⟨he,hd,hb,hl⟩ := parameter_bounds hn
  have hnz : NeZero (sampleDenom n) := ⟨by omega⟩
  refine ⟨hnz,?_⟩
  intro Ω s b
  constructor
  · have hc : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,pow_two]
    have h0 := (sample (V := Cell n) hd 0 0 ∅ (by simp)).1
    rw [hc] at h0
    exact card_pos.mp h0
  intro a ha h few
  have large : (10000*(ell n)^38)^p ≤ n := by rw [mul_pow, ← pow_mul]; exact hlarge
  have hroom := room hp hn (show 1 ≤ ell n by omega) hb large few
  obtain ⟨h1,h2⟩ := enough_tests n (sampleDenom n) b h hd hl
  have hs : (n^2+1)/sampleDenom n ≤ 2^b := Nat.le_pow_clog (by decide) _
  obtain ⟨_,E,enum,bad,prob,good⟩ := order_guarantee hn hd hs a ha h1 h2
  refine ⟨E,enum,bad,prob,?_⟩
  intro x hx y hy A B hit
  obtain ⟨D,size,ok⟩ := good x hx y hy A B hit
  exact ⟨D,size.trans hroom,ok⟩

end XYSort
end

-- Solutions.RealOrder
section
namespace XYSort
open Finset Filter
variable {n : ℕ}
theorem trueRank_lt_iff (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ X p.1 + Y p.2 < X q.1 + Y q.2 ∨
    (X p.1 + Y p.2 = X q.1 + Y q.2 ∧
      (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  simp only [trueRank_order,key,Prod.Lex.toLex_lt_toLex]

/-- For p=2000 the miss condition is the note's N/sqrt(H) threshold.
All comparisons use the same tape for all choices of the integer lists. -/
theorem real_order_guarantee (p : ℕ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ X Y : Fin n → ℝ,
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤ 1/(n:ℝ)^9 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad → ∀ A B : Fin n → ℤ,
        (misses (sumRank A B) (E x) y)^p * n ≤ (n^2)^p →
          CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10) := by
  filter_upwards [claim32 p hp, eventually_ge_atTop 2] with n H hn
  obtain ⟨inst,pos,guarantee⟩ := H
  refine ⟨inst,pos,?_⟩
  intro X Y
  let P := fun h : ℕ => h^p * n ≤ (n^2)^p
  let h := Nat.findGreatest P (n^2)
  have hspec : P h := Nat.findGreatest_spec (Nat.zero_le _) (by simp [P,zero_pow hp.ne'])
  obtain ⟨E,enum,bad,prob,good⟩ := guarantee _ (trueRank_inj X Y) h hspec
  refine ⟨E,enum,bad,prob,?_⟩
  intro x hx y hy A B few
  apply good x hx y hy A B
  refine Nat.le_findGreatest (P := P) (m := misses (sumRank A B) (E x) y) ?_ few
  exact (Nat.pow_le_pow_iff_left hp.ne').mp
    ((Nat.le_mul_of_pos_right _ (show 0 < n by omega)).trans few)

end XYSort
end

-- Solutions.Coloring
section
namespace XYSort
open Finset
variable {s b : ℕ}
@[simp] theorem mem_queryEdges (x : Fin s → Query b) (p : Fin s × Fin s) :
    p ∈ queryEdges x ↔ destination p.1 (x p.1) = p.2.val := by simp [queryEdges]

theorem queryEdges_order (x : Fin s → Query b) (p : Fin s × Fin s) (hp : p ∈ queryEdges x) :
    p.1 < p.2 := by
  have h := (mem_queryEdges x p).mp hp
  unfold destination at h
  omega

/-- Greedily color from high to low. A source needs to avoid only the colors
of the larger indices in its forbidden set. -/
private theorem greedy_reverse (N : Fin s → Finset (Fin s)) (k : ℕ) (hk : ∀ i, (N i).card ≤ k) :
    ∃ c : Fin s → Fin (k+1), ∀ i j, i < j → j ∈ N i → c i ≠ c j := by
  have partialColor (S : Finset (Fin s)) :
      ∃ c : Fin s → Fin (k+1), ∀ i ∈ S, ∀ j ∈ S, i < j → j ∈ N i → c i ≠ c j := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨a,ha,hmin⟩ := S.exists_min_image id hS
        obtain ⟨c,hc⟩ := ih (S.erase a) (erase_ssubset ha)
        have small : ((N a).image c).card < (univ : Finset (Fin (k+1))).card := by
          rw [card_univ,Fintype.card_fin]
          exact Nat.lt_succ_of_le (card_image_le.trans (hk a))
        obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card small
        refine ⟨fun i => if i = a then t else c i, ?_⟩
        intro i hi j hj hij hN
        have hle : a ≤ i := hmin i hi
        have hja : j ≠ a := (hle.trans_lt hij).ne'
        dsimp only
        rw [if_neg hja]
        by_cases hia : i = a
        · subst i
          rw [if_pos rfl]
          exact fun e => ht (e.symm ▸ mem_image_of_mem c hN)
        · rw [if_neg hia]
          exact hc i (mem_erase.mpr ⟨hia,hi⟩) j (mem_erase.mpr ⟨hja,hj⟩) hij hN
      · refine ⟨fun _ => 0, fun i hi => ?_⟩
        exact (hS ⟨i,hi⟩).elim
  obtain ⟨c,hc⟩ := partialColor univ
  exact ⟨c,fun i j => hc i (mem_univ _) j (mem_univ _)⟩

/-- An edge conflicts with at most k larger sources: at most k−1 others pointing
to the same target, plus its target's own outgoing edge. -/
theorem query_coloring (x : Fin s → Query b) (k : ℕ)
    (hk : ∀ j : Fin s, (univ.filter (fun i => destination i (x i) = j.val)).card ≤ k) :
    ∃ c : Fin s → Fin (k+1), ∀ t, IsMatching ((queryEdges x).filter (fun e => c e.1 = t)) := by
  let d (i : Fin s) := destination i (x i)
  let fiber (j : Fin s) := univ.filter (fun i => d i = j.val)
  let N (i : Fin s) :=
    if h : d i < s then insert (⟨d i,h⟩ : Fin s) ((fiber ⟨d i,h⟩).erase i) else ∅
  have small (i : Fin s) : (N i).card ≤ k := by
    unfold N
    split
    next h =>
      let j : Fin s := ⟨d i,h⟩
      have m : i ∈ fiber j := mem_filter.mpr ⟨mem_univ _,rfl⟩
      apply (card_insert_le _ _).trans
      change ((fiber j).erase i).card + 1 ≤ k
      have hpos := card_pos.mpr ⟨i,m⟩
      have hle : (fiber j).card ≤ k := hk j
      rw [card_erase_of_mem m]
      omega
    next => simp
  obtain ⟨c,hc⟩ := greedy_reverse N k small
  have sep (p q : Fin s × Fin s) (hp : p ∈ queryEdges x) (hq : q ∈ queryEdges x)
      (hlt : p.1 < q.1) (he : c p.1 = c q.1) :
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    have hpd : d p.1 = p.2.val := (mem_queryEdges x p).mp hp
    have hqd : d q.1 = q.2.val := (mem_queryEdges x q).mp hq
    have ht : d p.1 < s := hpd.symm ▸ p.2.isLt
    have hN : q.1 ∉ N p.1 := fun h => hc _ _ hlt h he
    unfold N at hN
    rw [dif_pos ht] at hN
    refine ⟨hlt.ne,(hlt.trans (queryEdges_order x q hq)).ne,?_,?_⟩
    · intro h
      apply hN
      exact mem_insert.mpr (Or.inl (Fin.ext (by simpa [hpd] using congrArg Fin.val h.symm)))
    · intro h
      apply hN
      refine mem_insert.mpr (Or.inr (mem_erase.mpr ⟨hlt.ne',mem_filter.mpr ⟨mem_univ _,?_⟩⟩))
      exact hqd.trans ((congrArg Fin.val h.symm).trans hpd.symm)
  refine ⟨c,fun t => ⟨fun p hp => (queryEdges_order x p (mem_filter.mp hp).1).ne,?_⟩⟩
  intro p hp q hq hne
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · exact sep p q hp hq h (hp'.trans hq'.symm)
  · have hpd : d p.1 = p.2.val := (mem_queryEdges x p).mp hp
    have hqd : d q.1 = q.2.val := (mem_queryEdges x q).mp hq
    exact (hne (Prod.ext h (Fin.ext (hpd.symm.trans ((congrArg d h).trans hqd))))).elim
  · obtain ⟨a,b,c,d⟩ := sep q p hq hp h (hq'.trans hp'.symm)
    exact ⟨a.symm,c.symm,b.symm,d.symm⟩

theorem IsMatching.map_endpoints {α β : Type} [DecidableEq β] {M : Finset (α × α)}
    (hM : IsMatching M) (e : α → β) (he : Function.Injective e) :
    IsMatching (M.image (Prod.map e e)) := by
  constructor
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact he.ne (hM.1 u hu)
  · intro p hp q hq h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    obtain ⟨a,b,c,d⟩ := hM.2 u hu v hv (fun eq => h (congrArg _ eq))
    exact ⟨he.ne a,he.ne b,he.ne c,he.ne d⟩

theorem queryEdges_inj (x : Fin s → Query b) :
    Set.InjOn Prod.fst (↑(queryEdges x) : Set (Fin s × Fin s)) := by
  intro p hp q hq eq
  have h := (mem_queryEdges x p).mp hp
  rw [show p.1 = q.1 from eq] at h
  exact Prod.ext eq (Fin.ext (h.symm.trans ((mem_queryEdges x q).mp hq)))

theorem queryEdges_size (x : Fin s → Query b) : (queryEdges x).card ≤ s := by
  rw [← card_image_iff.mpr (queryEdges_inj x)]
  simpa using card_le_univ ((queryEdges x).image Prod.fst)

theorem misses_eq_count {V : Type} (r : V → ℕ) (e : Fin s → V) (x : Fin s → Query b) :
    misses r e x = ((queryEdges x).filter fun p => r (e p.2) < r (e p.1)).card := by
  let P := (queryEdges x).filter fun p => r (e p.2) < r (e p.1)
  have eq : univ.filter (fun i => violation (r ∘ e) i (x i)) = P.image Prod.fst := by
    ext i
    constructor
    · intro h
      have hv := (mem_filter.mp h).2
      unfold violation at hv
      split at hv
      next lt =>
        let j : Fin s := ⟨destination i (x i),lt⟩
        exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨(mem_queryEdges _ _).mpr rfl, of_decide_eq_true hv⟩,rfl⟩
      next => simp at hv
    · intro h
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp h
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have h3 : destination u (x u) = v.val := (mem_queryEdges _ _).mp h1
      exact mem_filter.mpr ⟨mem_univ _, by simpa [violation,h3] using h2⟩
  unfold misses
  rw [eq]
  exact card_image_iff.mpr ((queryEdges_inj x).mono (show (↑P : Set (Fin s × Fin s)) ⊆
    ↑(queryEdges x) from fun _ h => (mem_filter.mp h).1))

theorem query_coloring_whp {n : ℕ} (hn : 2 ≤ n) (hs : s ≤ n^2) (b : ℕ) :
    ∃ B : Finset (Fin s → Query b),
      (B.card : ℝ) ≤ (1 / (n:ℝ)^10) * (Fintype.card (Fin s → Query b) : ℝ) ∧
      ∀ x ∉ B, ∃ c : Fin s → Fin (28 * ell n + 1),
        ∀ t, IsMatching ((queryEdges x).filter fun e => c e.1 = t) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨he,_,_,hl⟩ := parameter_bounds hn
  have he' : (2:ℝ) ≤ ell n := by exact_mod_cast he
  have hpow : Real.exp (1 - ((28 * ell n : ℕ):ℝ)/2) ≤ 1/(n:ℝ)^12 := by
    rw [one_div, ← Real.exp_log (pow_pos hp 12), ← Real.exp_neg, Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hh : (s:ℝ) * Real.exp (1 - ((28 * ell n : ℕ):ℝ)/2) ≤ 1/(n:ℝ)^10 := by
    have hs' : (s:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hs
    calc
      _ ≤ (n:ℝ)^2 * (1/(n:ℝ)^12) :=
        mul_le_mul hs' hpow (Real.exp_pos _).le (sq_nonneg _)
      _ = _ := by field_simp
  refine ⟨_,(indegree_tail s b (28 * ell n)).trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)),?_⟩
  intro x hx
  apply query_coloring
  intro j
  by_contra! he
  exact hx (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,he.le⟩⟩)

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem partition_queries (a : Cell n → ℕ) (E : Fin s → Cell n)
    (hE : StrictMono (a ∘ E)) (y : Fin s → Query b) (c : Fin s → Fin q)
    (hc : ∀ t, IsMatching ((queryEdges y).filter (fun e => c e.1 = t))) :
    ∃ M : Fin q → Finset (Cell n × Cell n), QueryPartition a E y M := by
  let f := Prod.map E E
  let M (t : Fin q) := ((queryEdges y).filter fun e => c e.1 = t).image f
  have he : Function.Injective E := Function.Injective.of_comp hE.injective
  have hf : Function.Injective f := by
    intro u v eq
    exact Prod.ext (he (congrArg Prod.fst eq)) (he (congrArg Prod.snd eq))
  have hd : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint M := by
    intro t _ u _ ne
    apply disjoint_left.mpr
    intro e ht hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨j,hj,eq⟩ := mem_image.mp hu
    obtain rfl := hf eq
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have cover : univ.biUnion M = (queryEdges y).image f := by
    ext e
    constructor
    · intro h
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact mem_image_of_mem f (mem_filter.mp hi).1
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨c i.1,mem_univ _,mem_image_of_mem f (mem_filter.mpr ⟨hi,rfl⟩)⟩
  refine ⟨M, fun t => (hc t).map_endpoints E he, hd, cover, ?_, ?_, ?_⟩
  · intro t e h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hE (queryEdges_order y i (mem_filter.mp hi).1)
  · rw [← card_biUnion hd,cover,card_image_of_injective _ hf]
    exact queryEdges_size y
  · intro r
    let P (e : Cell n × Cell n) := r e.2 < r e.1
    have hdP : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
        (fun t => (M t).filter P) := by
      intro i hi j hj h
      exact (hd hi hj h).mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_biUnion hdP, ← filter_biUnion, cover, filter_image, card_image_of_injective _ hf]
    exact misses_eq_count r E y

private theorem joint_coloring_bound {X Y : Type} [DecidableEq X] [DecidableEq Y]
    [Fintype Y] [Nonempty Y] (Ω : Finset X) (bad : Finset (X × Y)) (B : Finset Y)
    {u v : ℝ} (pos : Ω.Nonempty)
    (p : (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card Y) ≤ u)
    (r : (B.card : ℝ) ≤ v * (Fintype.card Y : ℝ)) :
    ((bad ∪ (Ω ×ˢ B)).card : ℝ) / ((Ω.card : ℝ) * Fintype.card Y) ≤ u + v := by
  have hx : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr pos)
  have hy : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ (mul_pos hx hy)).mpr
  rw [add_mul]
  have h := (Nat.cast_le (α := ℝ)).mpr (card_union_le bad (Ω ×ˢ B))
  rw [card_product,Nat.cast_add,Nat.cast_mul] at h
  apply h.trans
  refine add_le_add ((div_le_iff₀ (mul_pos hx hy)).mp p) ?_
  rw [mul_left_comm v]
  exact mul_le_mul_of_nonneg_left r hx.le

theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

/-- The end of §3.2. All inequalities face the true order. Except with the
stated joint probability, they split into O(log n) matchings and every
integer model with few inverted comparisons induces an approximately
correct order. -/
theorem colored_stage (p : ℕ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ X Y : Fin n → ℝ,
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤
        1/(n:ℝ)^9 + 1/(n:ℝ)^10 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad →
        ∃ M : Fin (28 * ell n + 1) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) (E x) y M ∧ ∀ A B : Fin n → ℤ,
          (∑ t, ((M t).filter fun e => sumRank A B e.2 < sumRank A B e.1).card)^p * n ≤ (n^2)^p →
          CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10) := by
  classical
  filter_upwards [real_order_guarantee p hp,eventually_ge_atTop 2] with n H hn
  obtain ⟨inst,pos,guarantee⟩ := H
  refine ⟨inst,pos,?_⟩
  intro X Y
  obtain ⟨E,enum,bad,prob,good⟩ := guarantee X Y
  obtain ⟨B,r,colors⟩ := query_coloring_whp hn (sampleLength_le hn) (scales n)
  refine ⟨E,enum,_,joint_coloring_bound _ bad B pos prob r,?_⟩
  intro x hx y hy
  have hb : y ∉ B := fun h => hy (mem_union.mpr (Or.inr (mem_product.mpr ⟨hx,h⟩)))
  obtain ⟨c,hc⟩ := colors y hb
  obtain ⟨M,hM⟩ := partition_queries _ _ (enum x hx).1 y c hc
  refine ⟨M,hM,?_⟩
  intro A D few
  apply good x hx y (fun h => hy (mem_union.mpr (Or.inl h))) A D
  rwa [hM.count]

end XYSort
end

-- Solutions.LossBudget
section
namespace XYSort
open Filter Finset
private theorem errors_square {p v N H D n : ℕ} (hp : 0 < p) (hH : 0 < H)
    (h₁ : v * H ≤ D * N) (h₂ : D^(2*p) ≤ n) (h₃ : n ≤ H^p) :
    v^(2*p) * n ≤ N^(2*p) := by
  have small : D^2 ≤ H := by
    apply (Nat.pow_le_pow_iff_left hp.ne').mp
    rw [← pow_mul]
    exact h₂.trans h₃
  have sq : v^2 * H ≤ N^2 := by
    apply Nat.le_of_mul_le_mul_right _ hH
    calc
      _ = (v * H)^2 := by ring
      _ ≤ (D*N)^2 := Nat.pow_le_pow_left h₁ _
      _ = N^2 * D^2 := by ring
      _ ≤ N^2 * H := Nat.mul_le_mul_left _ small
  rw [pow_mul,pow_mul]
  apply (Nat.mul_le_mul_left _ h₃).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left sq _

theorem losses_small : ∀ᶠ n : ℕ in atTop,
    ∀ M v : ℕ, M ≤ n^2 → v ≤ lossLimit n M → v^2000 * n ≤ (n^2)^2000 := by
  let p : ℕ := 1000
  let D : ℕ := 7200
  filter_upwards [eventually_ge_atTop 16,
    eventually_polylog (D^(2*p)) (3*(2*p)) (by unfold D; positivity)] with n hn hsmall
  intro M v hm hv
  have ep : 1 ≤ ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  obtain ⟨hh,hnH,_,_⟩ := rootCeil_bounds (p := p) hn (by decide)
  have he : (D * (ell n)^3)^(2*p) ≤ n := by rw [mul_pow,← pow_mul]; exact hsmall
  refine errors_square (p := p) (H := Hpar n) (by decide) hh ?_ he hnH
  apply (Nat.mul_le_mul_right _ hv).trans
  unfold lossLimit groupLoss
  rw [add_mul,add_mul,mul_assoc 2]
  apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self _ _)).trans
  have q : matchingCount n ≤ 29 * ell n := by unfold matchingCount; omega
  have le : ell n ≤ (ell n)^3 := by simpa using Nat.pow_le_pow_right ep (by decide : 1 ≤ 3)
  calc
    _ ≤ 2 * (120 * (29*ell n) * (ell n)^2 * n^2) + n^2*(100*(ell n)^3) +
        n^2 * (ell n)^3 := by
      gcongr
      exact hm.trans (Nat.le_mul_of_pos_right _ (by omega))
    _ = 7061 * (ell n)^3 * n^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 7061 ≤ D))

/-- Interface from the error budget of Sections 4–5 to the simultaneous
comparison guarantee of Section 3. The integer lists may depend on both tapes. -/
theorem model_order :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ X Y : Fin n → ℝ,
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤
        1/(n:ℝ)^9 + 1/(n:ℝ)^10 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad →
        ∃ M : Fin (matchingCount n) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) (E x) y M ∧ ∀ A B : Fin n → ℤ,
          (∑ t, ((M t).filter fun e => sumRank A B e.2 < sumRank A B e.1).card) ≤
            lossLimit n (∑ t, (M t).card) →
          CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10) := by
  filter_upwards [colored_stage 2000 (by decide),losses_small,eventually_ge_atTop 2] with n h small hn
  obtain ⟨inst,pos,h⟩ := h
  refine ⟨inst,pos,?_⟩
  intro X Y
  obtain ⟨E,enum,bad,prob,good⟩ := h X Y
  refine ⟨E,enum,bad,prob,?_⟩
  intro x hx y hy
  obtain ⟨M,partition,ok⟩ := good x hx y hy
  exact ⟨M,partition,fun A B few => ok A B (small _ _ (partition.size.trans (sampleLength_le hn)) few)⟩

end XYSort
end

-- Solutions.LightSystems
section
namespace XYSort
open Filter Finset Signed Blocks
theorem digit_params {n : ℕ} (hn : 16 ≤ n) :
    0 < Hpar n ∧ n^5 ≤ (2^digitDepth n)^digitRounds ∧ 2^digitDepth n ≤ 2*(Hpar n)^2 := by
  obtain ⟨hH,hpow,_,_⟩ := rootCeil_bounds (p := 1000) hn (by decide)
  have hk : (Hpar n)^2 ≤ 2^digitDepth n := Nat.le_pow_clog (by decide) _
  refine ⟨hH,?_,?_⟩
  · calc
      _ ≤ ((Hpar n)^1000)^5 := Nat.pow_le_pow_left hpow _
      _ = ((Hpar n)^2)^digitRounds := by rw [← pow_mul,← pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hk _
  · have H : 0 < Hpar n := hH
    by_cases h : 1 < (Hpar n)^2
    · have e : 0 < digitDepth n := Nat.clog_pos (by decide) h
      have p := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      change 2 ^ (digitDepth n).pred < _ at p
      rw [← Nat.succ_pred_eq_of_pos e,pow_succ]
      omega
    · have e : (Hpar n)^2 = 1 := le_antisymm (by omega) (Nat.one_le_pow 2 _ H)
      simp [digitDepth,e]

end XYSort
end

-- Solutions.ModelLists
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ}
/-- The offset works also for an empty list. -/
def offset (A : Fin n → ℤ) : ℤ := ↑(univ.sup fun j => (A j).natAbs)

theorem translated (A : Fin n → ℤ) (j : Fin n) : 0 ≤ A j + offset A := by
  have h := le_sup (f := fun k => (A k).natAbs) (mem_univ j)
  unfold offset
  omega

/-- The paper uses indices starting from one, so the combined perturbation
ranges from 1 through n². -/
def lexCode (p : Cell n) : ℕ := p.1.val * n + p.2.val + 1

theorem lexCode_bound (p : Cell n) : lexCode p ≤ n^2 := by
  have h := Nat.mul_le_mul_right n (show p.1.val+1 ≤ n from p.1.isLt)
  rw [Nat.succ_mul] at h
  rw [pow_two]
  unfold lexCode
  omega

theorem lexCode_lt (p q : Cell n) (h : p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) :
    lexCode p < lexCode q := by
  unfold lexCode
  rcases h with ht | ⟨he,ht⟩
  · have hh := Nat.mul_le_mul_right n (show p.1.val + 1 ≤ q.1.val from ht)
    rw [Nat.succ_mul] at hh
    omega
  · rw [he]; omega

def modelA (A : Fin n → ℤ) (j : Fin n) : ℤ :=
  (A j + offset A) * ((n:ℤ)^2+1) + (j.val:ℤ)*n

def modelB (B : Fin n → ℤ) (j : Fin n) : ℤ :=
  (B j + offset B) * ((n:ℤ)^2+1) + j.val + 1

theorem model_val (A B : Fin n → ℤ) (p : Cell n) :
    val (modelA A) (modelB B) p =
      (val A B p + offset A + offset B) * ((n:ℤ)^2+1) + (lexCode p:ℤ) := by
  simp [val,modelA,modelB,lexCode]
  ring

theorem model_nonneg (A B : Fin n → ℤ) (j : Fin n) :
    0 ≤ modelA A j ∧ 0 ≤ modelB B j := by
  have ha := translated A j
  have hb := translated B j
  unfold modelA modelB
  constructor <;> positivity

/-- The new sums have exactly the old lexicographically tie-broken order. -/
theorem model_strict (A B : Fin n → ℤ) (p q : Cell n)
    (h : sumRank A B p < sumRank A B q) :
    val (modelA A) (modelB B) p < val (modelA A) (modelB B) q := by
  rw [model_val,model_val]
  rcases (sumRank_lt_iff A B p q).mp h with h | ⟨he,ht⟩
  · have scaled := mul_le_mul_of_nonneg_right (show val A B p + 1 ≤ val A B q by omega)
      (show (0:ℤ) ≤ (n:ℤ)^2+1 by positivity)
    have cap : (lexCode p:ℤ) ≤ (n:ℤ)^2 := by exact_mod_cast lexCode_bound p
    linarith only [scaled,cap,Int.natCast_nonneg (lexCode q)]
  · rw [he]
    exact add_lt_add_right (Int.ofNat_lt.mpr (lexCode_lt p q ht)) _

theorem model_injective (A B : Fin n → ℤ) : Function.Injective (val (modelA A) (modelB B)) := by
  intro p q he
  rcases lt_trichotomy (sumRank A B p) (sumRank A B q) with h|h|h
  · exact ((model_strict A B p q h).ne he).elim
  · exact (mem_allRanks.mp (sumRank_mem A B)).1 h
  · exact ((model_strict A B q p h).ne he.symm).elim

end XYSort.Signed
end

-- Solutions.SharpTail
section
namespace XYSort
open Finset
variable {s : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
private theorem single_moment_xySharpTail (p : Ω → Prop) [DecidablePred p] :
    (∑ w, Real.exp (-(if p w then 1 else 0 : ℝ))) ≤
    Real.exp (-(((univ.filter p).card : ℝ) / Fintype.card Ω) * (5/8)) * Fintype.card Ω := by
  have h1 : Real.exp (-1) ≤ (3:ℝ)/8 := by
    have he : (8:ℝ)/3 ≤ Real.exp 1 := by
      have h := pow_le_pow_left₀ (show 0 ≤ (1:ℝ)/32 + 1 by norm_num)
        (Real.add_one_le_exp ((1:ℝ)/32)) 32
      rw [← Real.exp_nat_mul, show (↑(32:ℕ) : ℝ) * (1/32) = 1 by norm_num] at h
      exact le_trans (by norm_num) h
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ w, (1 - (if p w then 1 else 0 : ℝ) * (5/8)) := by
      apply sum_le_sum
      intro w _
      split
      · linarith
      · simp
    _ = (-(((univ.filter p).card : ℝ) / Fintype.card Ω) * (5/8) + 1) * Fintype.card Ω := by
      rw [sum_sub_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hc.le

theorem sharp_tail (bad : Fin s → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (k : ℕ) (μ : ℝ)
    (hμ : μ ≤ ∑ i, ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω) :
    ((univ.filter (fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card ≤ k)).card : ℝ) ≤
      Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let S := fun x : Fin s → Ω => (univ.filter (fun i => bad i (x i))).card
  let B := univ.filter (fun x : Fin s → Ω => S x ≤ k)
  let f := fun i w => Real.exp (-(if bad i w then 1 else 0 : ℝ))
  let q := fun i => ((univ.filter (bad i)).card : ℝ) / Fintype.card Ω
  have point (x : Fin s → Ω) : Real.exp (-(S x : ℝ)) = ∏ i, f i (x i) := by
    unfold S f
    rw [← Real.exp_sum, sum_neg_distrib, sum_boole]
  have lim : (∑ x : Fin s → Ω, Real.exp (-(S x : ℝ))) ≤
      Real.exp (-(μ * (5/8))) * (Fintype.card (Fin s → Ω) : ℝ) := by
    simp_rw [point]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Ω) f]
    calc
      _ ≤ ∏ i, (Real.exp (-(q i) * (5/8)) * Fintype.card Ω) := by
        refine prod_le_prod (fun i _ => sum_nonneg fun w _ => (Real.exp_pos _).le) ?_
        exact fun i _ => single_moment_xySharpTail (bad i)
      _ = Real.exp (-(∑ i, q i) * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
        rw [prod_mul_distrib, ← Real.exp_sum, ← sum_mul, sum_neg_distrib,
          prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Real.exp_le_exp.mpr
        change μ ≤ ∑ i, q i at hμ
        linarith
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ B, Real.exp k * Real.exp (-(S x : ℝ)) := by
      apply sum_le_sum
      intro x hx
      rw [← Real.exp_add, Real.one_le_exp_iff]
      exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x : Fin s → Ω, Real.exp k * Real.exp (-(S x : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left lim (Real.exp_pos _).le

theorem sharp_union {α : Type} [DecidableEq Ω]
    (F : Finset α) (bad : α → Fin s → Ω → Prop)
    [∀ a i, DecidablePred (bad a i)] (k : ℕ) (μ : ℝ)
    (hμ : ∀ a ∈ F, μ ≤ ∑ i, ((univ.filter (bad a i)).card : ℝ) / Fintype.card Ω) :
    ((F.biUnion (fun a => univ.filter (fun x : Fin s → Ω =>
      (univ.filter (fun i => bad a i (x i))).card ≤ k))).card : ℝ) ≤
      (F.card : ℝ) * Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
  let B := fun a => univ.filter (fun x : Fin s → Ω =>
    (univ.filter (fun i => bad a i (x i))).card ≤ k)
  calc
    ((F.biUnion B).card : ℝ) ≤ ((∑ a ∈ F, (B a).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _a ∈ F, Real.exp ((k:ℝ) - μ * (5/8)) * (Fintype.card (Fin s → Ω) : ℝ) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun a ha => sharp_tail (bad a) k μ (hμ a ha)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end XYSort
end

-- Solutions.Subsample
section
namespace XYSort
open Finset Filter
theorem pattern_decay {n q c m : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hm : m+1 ≤ n^c) (hl : 8*(2*c+10) ≤ ell n) :
    (((m+1)^(q+1) : ℕ) : ℝ) * Real.exp (-((q:ℝ) * (ell n:ℝ)^2 / 8)) ≤
      1 / (n:ℝ)^10 := by
  have np : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  have hlog := (parameter_bounds hn).2.2.2
  have he : (8:ℝ)*(2*(c:ℝ)+10) ≤ ell n := by exact_mod_cast hl
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr : (c:ℝ)*(q+1)+10 ≤ q*(2*(c:ℝ)+10) := by nlinarith
  have hprod : ((c:ℝ)*(q+1)+10) * Real.log n ≤ q*(ell n:ℝ)^2 / 8 := by
    calc
      _ ≤ (q*(2*(c:ℝ)+10)) * (ell n:ℝ) := by
        exact mul_le_mul hr hlog (Real.log_natCast_nonneg _) (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (q:ℝ)*ell n by positivity)]
  calc
    _ ≤ (((n^c)^(q+1) : ℕ) : ℝ) * Real.exp (-((q:ℝ) * (ell n:ℝ)^2 / 8)) := by
      gcongr
    _ = Real.exp (((c:ℝ)*(q+1)) * Real.log n - (q:ℝ)*(ell n:ℝ)^2/8) := by
      rw [← pow_mul, Nat.cast_pow, ← Real.exp_log (pow_pos hp (c*(q+1))),
        Real.log_pow, ← Real.exp_add]
      push_cast
      ring_nf
    _ ≤ Real.exp (-(10 * Real.log n)) := by
      rw [Real.exp_le_exp]
      linarith
    _ = _ := by
      rw [Real.exp_neg, show (10:ℝ) = ↑(10:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hp,
        one_div]

theorem subsample {n q m c H s : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hm : m+1 ≤ n^c) (hl : 8*(2*c+10) ≤ ell n)
    (hm' : 0 < m) (hH : 0 < H) (hs : q*H*(ell n)^2 ≤ s)
    (F : Finset (Finset (Fin m))) (hF : F.card ≤ (m+1)^(q+1)) :
    ∃ B : Finset (Fin s → Fin m),
      (B.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
      ∀ x ∉ B, ∀ D ∈ F, 2*H*sampleErrors D x ≤ s → H*D.card ≤ m := by
  have : NeZero m := ⟨hm'.ne'⟩
  let G := F.filter fun D => m < H*D.card
  let bad := fun (D : Finset (Fin m)) (_ : Fin s) (j : Fin m) => j ∈ D
  have hp : (0:ℝ) < H := by positivity
  have mp : (0:ℝ) < m := by positivity
  have high : ∀ D ∈ G, (s:ℝ)/H ≤
      ∑ i, ((univ.filter (bad D i)).card : ℝ) / Fintype.card (Fin m) := by
    intro D hD
    have h : (m:ℝ) ≤ H*(D.card:ℝ) := by exact_mod_cast (mem_filter.mp hD).2.le
    have eq (i : Fin s) : univ.filter (bad D i) = D := by ext; simp [bad]
    simp_rw [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ hp mp]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s)]
  have prob := sharp_union G bad (s/(2*H)) ((s:ℝ)/H) high
  have expb : ((s/(2*H) : ℕ):ℝ) - (s:ℝ)/H*(5/8) ≤ -((q:ℝ)*(ell n:ℝ)^2/8) := by
    have h1 : ((s/(2*H) : ℕ):ℝ)*(2*H) ≤ (s:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self s (2*H)
    have h2 : (q:ℝ)*H*(ell n:ℝ)^2 ≤ (s:ℝ) := by exact_mod_cast hs
    field_simp
    linarith only [h1,h2]
  have pos : 0 < (Fintype.card (Fin s → Fin m):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have gc : G.card ≤ (m+1)^(q+1) := (card_filter_le _ _).trans hF
  have pr := (div_le_iff₀ pos).mpr prob
  refine ⟨_,pr.trans (le_trans ?_ (pattern_decay hn hq hm hl)),?_⟩
  · exact mul_le_mul (Nat.cast_le.mpr gc) (Real.exp_le_exp.mpr expb)
      (Real.exp_pos _).le (by positivity)
  intro x hx D hD low
  by_contra! hn
  exact hx (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,hn⟩,mem_filter.mpr ⟨mem_univ x,
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2*H)).mpr
      ((Nat.mul_comm _ _).trans_le low)⟩⟩)

end XYSort
end

-- Solutions.SignCount
section
namespace XYSort
open Finset
variable {m q : ℕ}
noncomputable def patterns (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) : Finset (Finset (Fin m)) := by
  classical
  exact univ.filter (fun S => ∃ x, violations A b x = S)

theorem mem_patterns {A : Fin m → Fin q → ℝ} {b : Fin m → ℝ} {S : Finset (Fin m)} :
    S ∈ patterns A b ↔ ∃ x, violations A b x = S := by
  classical
  simp [patterns]

/-- If all violation patterns on S are realized, then the rows in S are independent.
For a putative dependence, choose two assignments that violate exactly its negative
and positive supports respectively. Their difference tests the dependence. -/
theorem shattered_independent (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ)
    (S : Finset (Fin m)) (h : (patterns A b).Shatters S) :
    LinearIndepOn ℝ A (↑S : Set (Fin m)) := by
  rw [linearIndepOn_finset_iff]
  intro c hc
  have realize (P : Fin m → Prop) [DecidablePred P] :
      ∃ x : Fin q → ℝ, ∀ i ∈ S, (∑ j, A i j * x j) < b i ↔ P i := by
    obtain ⟨U,hU,he⟩ := h (filter_subset P S)
    obtain ⟨x,rfl⟩ := mem_patterns.mp hU
    refine ⟨x,fun i hi => ?_⟩
    simpa [violations,hi] using (show i ∈ S ∩ violations A b x ↔ i ∈ S.filter P by rw [he])
  obtain ⟨x,hx⟩ := realize (fun i => c i < 0)
  obtain ⟨y,hy⟩ := realize (fun i => 0 < c i)
  let w (i : Fin m) := c i * ((∑ j, A i j * x j) - ∑ j, A i j * y j)
  have hpos (i : Fin m) (hi : i ∈ S) (hne : c i ≠ 0) : 0 < w i := by
    rcases lt_or_gt_of_ne hne with hneg|hpos
    · have ha := (hx i hi).mpr hneg
      have hb := le_of_not_gt (mt (hy i hi).mp (not_lt_of_ge hneg.le))
      exact mul_pos_of_neg_of_neg hneg (sub_neg.mpr (ha.trans_le hb))
    · have ha := (hy i hi).mpr hpos
      have hb := le_of_not_gt (mt (hx i hi).mp (not_lt_of_ge hpos.le))
      exact mul_pos hpos (sub_pos.mpr (ha.trans_le hb))
  have hd (u : Fin q → ℝ) : ∑ i ∈ S, c i * (∑ j, A i j * u j) = 0 := by
    have hj (j : Fin q) : ∑ i ∈ S, c i * A i j = 0 := by
      simpa [Finset.sum_apply,Pi.smul_apply] using congrFun hc j
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,hj,zero_mul]
    simp
  have hz : ∑ i ∈ S, w i = 0 := by
    simp only [w, mul_sub, sum_sub_distrib, hd,sub_self]
  intro i hi
  by_contra he
  apply (ne_of_gt (sum_pos' (f := w) (s := S) ?_ ⟨i,hi,hpos i hi he⟩)) hz
  intro j hj
  by_cases h0 : c j = 0
  · simp [w,h0]
  exact (hpos j hj h0).le

private theorem small_sets (m d : ℕ) : ∑ i ∈ Iic d, m.choose i ≤ (m+1)^d := by
  have he : Iic d = range (d+1) := by ext i; simp
  rw [he]
  clear he
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    calc
      _ ≤ (m+1)^d + m^(d+1) := Nat.add_le_add ih (Nat.choose_le_pow _ _)
      _ ≤ (m+1)^d + (m+1)^d*m :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) d)) _
      _ = _ := by ring

theorem sign_count_sharp (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) :
    (patterns A b).card ≤ (m+1)^q := by
  have hv : (patterns A b).vcDim ≤ q := by
    apply Finset.sup_le
    intro S hS
    have hi := shattered_independent A b S (mem_shatterer.mp hS)
    have hc := hi.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hc
  apply (card_le_card_shatterer _).trans
  apply (card_shatterer_le_sum_vcDim (𝒜 := patterns A b)).trans
  rw [Fintype.card_fin]
  exact (small_sets _ _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hv)

theorem sign_count (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ) :
    (patterns A b).card ≤ (m+1)^(q+1) :=
  (sign_count_sharp A b).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ _))

end XYSort
end

-- Solutions.Claim41
section
namespace XYSort
open Filter Finset
/-- Claim 4.1. H is the integer parameter rounded up in the paper. A polynomial
bound on the number of rows is uniform; the dimension and H can depend on n. -/
theorem claim41 (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m q H : ℕ, 0 < m → m ≤ n^c → 1 ≤ q → 0 < H →
    ∀ (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ),
    let s := q*H*(ell n)^2
    ∃ B : Finset (Fin s → Fin m),
      (B.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
      ∀ x ∉ B, ∀ z : Fin q → ℝ, 2*H*sampleErrors (violations A b z) x ≤ s →
        H*(violations A b z).card ≤ m := by
  let K := 8*(2*(c+1)+10)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2^K)] with n hn hk
  intro m q H hm hp hq hH A b s
  have hle : m+1 ≤ n^(c+1) := by
    rw [pow_succ]; nlinarith
  have hlarge : K ≤ ell n := by
    rw [← Nat.clog_pow 2 K (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  obtain ⟨B,prob,good⟩ := subsample hn hq hle hlarge hm hH le_rfl _ (sign_count A b)
  exact ⟨B,prob,fun x hx z => good x hx _ (mem_patterns.mpr ⟨z,rfl⟩)⟩

end XYSort
end

-- Solutions.BlockSamples
section
namespace XYSort
open Finset Filter
/-- Each block may use a different finite probability space. -/
theorem independent_union {ι : Type} [Fintype ι] (Ω : ι → Type)
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] [DecidableEq ι]
    (B : ∀ i, Finset (Ω i)) (ε : ℝ)
    (hp : ∀ i, ((B i).card : ℝ) / Fintype.card (Ω i) ≤ ε) :
    ∃ bad : Finset (∀ i, Ω i),
      (bad.card : ℝ) / Fintype.card (∀ i, Ω i) ≤ Fintype.card ι * ε ∧
      ∀ x ∉ bad, ∀ i, x i ∉ B i := by
  classical
  let T := ∀ i, Ω i
  let A := fun i => univ.filter (fun x : T => x i ∈ B i)
  have bound (i : ι) : ((A i).card : ℝ) ≤ ε * Fintype.card T := by
    let swap : T × Ω i → T × Ω i := fun z => (Function.update z.1 i z.2, z.1 i)
    have inv : ∀ z, swap (swap z) = z := by rintro ⟨x,u⟩; simp [swap]
    let f := fun z : T × Ω i => if z.1 i ∈ B i then (1:ℝ) else 0
    have eq : ∑ z, f z = ∑ z, f (swap z) :=
      sum_bij' (fun z _ => swap z) (fun z _ => swap z)
        (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
        (fun z _ => inv z) (fun z _ => inv z) (fun z _ => by rw [inv])
    have lhs : ∑ z, f z = (Fintype.card (Ω i):ℝ) * (A i).card := by
      rw [Fintype.sum_prod_type,sum_comm]
      simp [f,A]
    have rhs : (∑ z, f (swap z)) = (Fintype.card T:ℝ) * (B i).card := by
      rw [Fintype.sum_prod_type]
      simp [f,swap]
    have pos : (0:ℝ) < Fintype.card (Ω i) := Nat.cast_pos.mpr Fintype.card_pos
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [← lhs,eq,rhs]
    apply (mul_le_mul_of_nonneg_left ((div_le_iff₀ pos).mp (hp i)) (Nat.cast_nonneg _)).trans
    exact le_of_eq (by ring)
  refine ⟨univ.biUnion A,?_,?_⟩
  · apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    apply ((Nat.cast_le (α := ℝ)).mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun i _ => bound i)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
  · intro x hx i hi
    exact hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)

/-- Section 5.5, restricted to the blocks with at least one remaining
inequality. The dimensions, sample lengths and solution vectors vary by block. -/
theorem all_block_samples :
    ∀ᶠ n : ℕ in atTop, ∀ k H : ℕ, k ≤ n^2 → 0 < H →
      ∀ (m q : Fin k → ℕ), (∀ i, 0 < m i) → (∑ i, m i) ≤ n^2 →
      (∀ i, 1 ≤ q i) → ∀ (F : ∀ i, Fin (m i) → Fin (q i) → ℝ),
      let s := fun i => blockSampleCount n (q i) H
      let T := ∀ i, Fin (s i) → Fin (m i)
      ∃ bad : Finset T, (bad.card : ℝ) / Fintype.card T ≤ 1 / (n:ℝ)^8 ∧
        ∀ x ∉ bad, ∀ z : ∀ i, Fin (q i) → ℝ,
          (∀ i, 2 * H * sampleErrors (violations (F i) 1 (z i)) (x i) ≤ s i) →
          H * (∑ i, (violations (F i) 1 (z i)).card) ≤ ∑ i, m i := by
  filter_upwards [claim41 2,eventually_ge_atTop 2] with n h41 hn
  intro k H hk hH m q hm htotal hq F s T
  let _ : ∀ i, Nonempty (Fin (m i)) := fun i => ⟨⟨0,hm i⟩⟩
  have hle (i : Fin k) : m i ≤ n^2 :=
    (single_le_sum (f := m) (fun j _ => Nat.zero_le _) (mem_univ i)).trans htotal
  choose B hprob correct using fun i => h41 (m i) (q i) H (hm i) (hle i) (hq i) hH (F i) 1
  obtain ⟨bad,hbad,ok⟩ := independent_union (fun i => Fin (s i) → Fin (m i)) B (1/(n:ℝ)^10) (fun i => hprob i)
  refine ⟨bad,hbad.trans ?_,?_⟩
  · rw [Fintype.card_fin]
    have pos : 0 < (n:ℝ) := by positivity
    calc
      _ ≤ (n:ℝ)^2 * (1 / (n:ℝ)^10) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = _ := by field_simp
  intro x hx z few
  rw [mul_sum]
  exact sum_le_sum (fun i _ => correct i (x i) (ok x hx i) (z i) (few i))

end XYSort
end

-- Solutions.BlockReduction
section
namespace XYSort
open Finset Filter Signed Blocks
namespace Family
variable {M n : ℕ} (D : Family M)
end Family
variable {n M : ℕ} {P Q : Fin M → IndexPair n} {good : Finset (Fin M)}
  {U : Finset (Input n)} {G : Finset (Fin M)} {Φ : Input n → Coord n M → ℤ}
theorem cover_loss (S E L : Finset (Fin M)) (h : S ⊆ (univ \ good) ∪ L ∪ E) :
    S.card ≤ (M - good.card) + L.card + E.card := by
  have h1 := (card_le_card h).trans (card_union_le _ _)
  apply (h1.trans (Nat.add_le_add_right (card_union_le _ _) _)).trans
  simp only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,le_refl]

end XYSort
end

-- Solutions.Fiber
section
namespace XYSort
open Finset
private theorem card_exchange {X Y : Type} [Fintype X] [Fintype Y]
    (read : X → Y) (write : X → Y → X)
    (hr : ∀ x y, read (write x y) = y)
    (hw : ∀ x y, write (write x y) (read x) = x)
    (s t : Finset X) (u : X → Finset Y)
    (he : ∀ x y, write x y ∈ s ↔ x ∈ t ∧ y ∈ u x) :
    s.card * Fintype.card Y = ∑ x ∈ t, (u x).card := by
  classical
  have eq : (s ×ˢ (univ : Finset Y)).card = (t.sigma u).card := by
    refine card_bij' (fun v _ => ⟨write v.1 v.2, read v.1⟩)
      (fun v _ => (write v.1 v.2, read v.1)) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [mem_sigma, ← he, hw]
      exact (mem_product.mp h).1
    · rintro ⟨x,y⟩ h
      exact mem_product.mpr ⟨(he x y).mpr (mem_sigma.mp h), mem_univ _⟩
    · rintro ⟨x,y⟩ h
      simp [hw, hr]
    · rintro ⟨x,y⟩ h
      simp [hw, hr]
  simpa only [card_product, card_univ, card_sigma] using eq

private theorem card_exchange_le {X : Type} [Fintype X] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (read : X → Fin n) (write : X → Fin n → X)
    (hr : ∀ x y, read (write x y) = y)
    (hw : ∀ x y, write (write x y) (read x) = x)
    (s t : Finset X) (u : X → Finset (Fin n))
    (hu : ∀ x, k * (u x).card ≤ n)
    (he : ∀ x y, write x y ∈ s ↔ x ∈ t ∧ y ∈ u x) :
    k * s.card ≤ t.card := by
  have eq := card_exchange read write hr hw s t u he
  rw [Fintype.card_fin] at eq
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_assoc, eq]
  classical
  clear eq he
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.add_comm _ n]
    exact Nat.add_le_add (hu a) ih

variable {n r : ℕ}
theorem active_count (f : Cell n → Cell n) (p : Cell r) :
    n^2 * (univ.filter (fun x : Tup n r => entry x p ∈ active f)).card =
    Fintype.card (Tup n r) * (active f).card := by
  let s := univ.filter (fun x : Tup n r => entry x p ∈ active f)
  have eq := card_exchange (fun x : Tup n r => entry x p)
    (fun x y => (Function.update x.1 p.1 y.1, Function.update x.2 p.2 y.2))
    (by intros; simp [entry]) (by intros; simp [entry])
    s univ (fun _ => active f) (by intros; simp only [s, Finset.mem_filter]; simp [entry])
  rw [Nat.mul_comm]
  simpa [Cell, s, sq] using eq

theorem collision_count (hn : 0 < n) (f : Cell n → Cell n) (c : Cell n → ℕ)
    (hs : sparse f c r) (p q : Cell r) (hne : p ≠ q) :
    4 * r^2 * (univ.filter (fun x : Tup n r => entry x p ∈ active f ∧
      entry x q ∈ active f ∧ c (entry x q) = c (entry x p))).card ≤
    (univ.filter (fun x : Tup n r => entry x p ∈ active f)).card := by
  by_cases h : p.1 = q.1
  · have hd : p.2 ≠ q.2 := fun he => hne (Prod.ext h he)
    refine card_exchange_le hn _ (fun x : Tup n r => x.2 q.2)
      (fun x y => (x.1, Function.update x.2 q.2 y))
      (by intros; simp) (by intros; simp) _ _
      (fun x => univ.filter (fun j => (x.1 q.1,j) ∈ active f ∧
        c (x.1 q.1,j) = c (entry x p))) (fun x => (hs _ _).1) ?_
    intros
    simp only [Finset.mem_filter]; simp [entry, hd]
  · refine card_exchange_le hn _ (fun x : Tup n r => x.1 q.1)
      (fun x y => (Function.update x.1 q.1 y, x.2))
      (by intros; simp) (by intros; simp) _ _
      (fun x => univ.filter (fun j => (j,x.2 q.2) ∈ active f ∧
        c (j,x.2 q.2) = c (entry x p))) (fun x => (hs _ _).2) ?_
    intros
    simp only [Finset.mem_filter]; simp [entry, h]

end XYSort
end

-- Solutions.Scale
section
open Finset
namespace XYSort
variable {V : Type}
private lemma scale_cut [DecidableEq V] (a : V → ℤ) (k : ℕ) (S : Finset V)
    (h : k < S.card) :
    ∃ L : Finset V, ∃ m : ℤ, L ⊆ S ∧ L.card = k ∧
      (∀ x ∈ L, a x ≤ m) ∧ ∀ x ∈ S \ L, m ≤ a x := by
  induction k generalizing S with
  | zero =>
    obtain ⟨x, _, hx⟩ := S.exists_min_image a (card_pos.mp h)
    exact ⟨∅, a x, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨x, hx, hmin⟩ := S.exists_min_image a (card_pos.mp (by omega))
    obtain ⟨L, m, hL, hc, hl, hr⟩ := ih (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hsub := hL.trans (erase_subset x S)
    have hnot : x ∉ L := fun h' => notMem_erase x S (hL h')
    refine ⟨insert x L, max (a x) m, insert_subset hx hsub, by rw [card_insert_of_notMem hnot, hc], ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | h'
      · exact le_max_left _ _
      · exact (hl y h').trans (le_max_right _ _)
    · intro y hy
      simp only [mem_sdiff, mem_insert, not_or] at hy
      exact max_le (hmin y hy.1) (hr y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hy.2.1, hy.1⟩, hy.2.2⟩))

private lemma scale_charge (a : V → ℤ) (E : Finset (V × V))
    (hne : ∀ x y, (x,y) ∈ E → a x ≠ a y)
    (huniq : ∀ x y z, (x,y) ∈ E → (x,z) ∈ E →
      Nat.log 2 (a x - a y).natAbs = Nat.log 2 (a x - a z).natAbs → y = z)
    (S : Finset V) (m : ℤ) (C : Finset (V × V)) (hc : ∀ x y, (x,y) ∈ C →
      (x,y) ∈ E ∧ x ∈ S ∧ (a x - m).natAbs ≤ (a x - a y).natAbs ∧
      (a x - a y).natAbs ≤ (a x - m).natAbs * 2) : C.card ≤ S.card * 2 := by
  classical
  let code (p : V × V) := (p.1, Nat.log 2 (a p.1 - a p.2).natAbs - Nat.log 2 (a p.1 - m).natAbs)
  suffices C.card ≤ (S ×ˢ range 2).card by simpa using this
  apply card_le_card_of_injOn code
  · rintro ⟨x,y⟩ h
    obtain ⟨he,hs,_,hu⟩ := hc x y h
    have hne' := hne x y he
    have hu' := Nat.log_mono_right (b := 2) hu
    rw [Nat.log_mul_base (by decide) (by omega)] at hu'
    exact mem_product.mpr ⟨hs, mem_range.mpr (by dsimp [code]; omega)⟩
  · rintro ⟨x,y⟩ hy ⟨x',z⟩ hz h
    simp only [code, Prod.mk.injEq] at h
    obtain ⟨rfl, hh⟩ := h
    obtain ⟨hey,_,hly,_⟩ := hc x y hy
    obtain ⟨hez,_,hlz,_⟩ := hc x z hz
    have := Nat.log_mono_right (b := 2) hly
    have := Nat.log_mono_right (b := 2) hlz
    rw [huniq x y z hey hez (by omega)]

end XYSort
theorem XYSort.scale_bound {V : Type} [Fintype V] (a : V → ℤ) (E : Finset (V × V))
    (hsym : ∀ x y, (x,y) ∈ E → (y,x) ∈ E)
    (hne : ∀ x y, (x,y) ∈ E → a x ≠ a y)
    (huniq : ∀ x y z, (x,y) ∈ E → (x,z) ∈ E →
      Nat.log 2 (a x - a y).natAbs = Nat.log 2 (a x - a z).natAbs → y = z) :
    E.card ≤ 4 * Fintype.card V * Nat.clog 2 (Fintype.card V) := by
  classical
  let ed (S : Finset V) := E.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)
  have aux (k : ℕ) (S : Finset V) (hk : S.card ≤ 2^k) :
      (ed S).card ≤ 4 * S.card * k := by
    induction k generalizing S with
    | zero =>
      rw [pow_zero] at hk
      have hempty : ed S = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨x,y⟩ h
        obtain ⟨he,hx,hy⟩ := mem_filter.mp h
        exact hne x y he (congrArg a (card_le_one.mp hk x hx y hy))
      simp [hempty]
    | succ k ih =>
      by_cases hsmall : S.card ≤ 2^k
      · exact (ih S hsmall).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      rw [pow_succ] at hk
      obtain ⟨L,m,hsub,hL,hl,hr⟩ := XYSort.scale_cut a (2^k) S (by omega)
      let R := S \ L
      have hR : R.card = S.card - 2^k := by
        unfold R
        rw [card_sdiff_of_subset hsub,hL]
      have hsum : L.card + R.card = S.card := by omega
      have hleft := ih L hL.le
      have hright := ih R (by omega)
      let C := E.filter fun p => p.1 ∈ S ∧ (a p.1 - m).natAbs ≤ (a p.1 - a p.2).natAbs ∧
        (a p.1 - a p.2).natAbs ≤ (a p.1 - m).natAbs * 2
      have hC := XYSort.scale_charge a E hne huniq S m C (fun _ _ h => mem_filter.mp h)
      have hcross (x y : V) (he : (x,y) ∈ E) (hx : x ∈ S) (hy : y ∈ S)
          (hc : a x ≤ m ∧ m ≤ a y ∨ a y ≤ m ∧ m ≤ a x) :
          (x,y) ∈ C ∨ (x,y) ∈ C.image Prod.swap := by
        by_cases hdist : (a y - m).natAbs ≤ (a x - m).natAbs
        · exact Or.inl (mem_filter.mpr ⟨he, hx, by dsimp; omega, by dsimp; omega⟩)
        · exact Or.inr (mem_image.mpr ⟨(y,x),
            mem_filter.mpr ⟨hsym x y he, hy, by dsimp; omega, by dsimp; omega⟩, rfl⟩)
      have hcover : ed S ⊆ (ed L ∪ ed R) ∪ (C ∪ C.image Prod.swap) := by
        rintro ⟨x,y⟩ h
        obtain ⟨he,hx,hy⟩ := mem_filter.mp h
        simp only [mem_union]
        by_cases hxl : x ∈ L
        · by_cases hyl : y ∈ L
          · exact .inl (.inl (mem_filter.mpr ⟨he, hxl, hyl⟩))
          · exact .inr (hcross x y he hx hy (.inl ⟨hl x hxl, hr y (mem_sdiff.mpr ⟨hy,hyl⟩)⟩))
        · have hxr : x ∈ R := mem_sdiff.mpr ⟨hx,hxl⟩
          by_cases hyl : y ∈ L
          · exact .inr (hcross x y he hx hy (.inr ⟨hl y hyl, hr x hxr⟩))
          · exact .inl (.inr (mem_filter.mpr ⟨he,hxr, mem_sdiff.mpr ⟨hy,hyl⟩⟩))
      calc
        _ ≤ _ := card_le_card hcover
        _ ≤ _ := card_union_le _ _
        _ ≤ _ := Nat.add_le_add (card_union_le _ _) (card_union_le _ _)
        _ ≤ (4 * L.card * k + 4 * R.card * k) + (S.card * 2 + S.card * 2) :=
          Nat.add_le_add (Nat.add_le_add hleft hright) (Nat.add_le_add hC (card_image_le.trans hC))
        _ = _ := by rw [← Nat.add_mul, ← Nat.mul_add, hsum, Nat.mul_succ (4 * S.card) k]; omega
  simpa [ed] using aux (Nat.clog 2 (Fintype.card V)) univ (by
    rw [card_univ]
    exact Nat.le_pow_clog (by decide) _)

end

-- Solutions.GraphLift
section
open Finset
namespace XYSort
private theorem graph_count {V P : Type} [Fintype V] (a : V → ℤ) (D : Finset (V × P))
    (dst : V → P → V)
    (hs : ∀ x p, (x,p) ∈ D → (dst x p,p) ∈ D ∧ dst (dst x p) p = x)
    (hn : ∀ x p, (x,p) ∈ D → a x ≠ a (dst x p))
    (hu : ∀ x p q, (x,p) ∈ D → (x,q) ∈ D →
      Nat.log 2 (a x - a (dst x p)).natAbs = Nat.log 2 (a x - a (dst x q)).natAbs → p = q) :
    D.card ≤ 4 * Fintype.card V * Nat.clog 2 (Fintype.card V) := by
  classical
  let f : V × P → V × V := fun t => (t.1, dst t.1 t.2)
  have hi : Set.InjOn f D := by
    rintro ⟨x,p⟩ hp ⟨y,q⟩ hq h
    change (x, dst x p) = (y, dst y q) at h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    rw [hu x p q hp hq (by rw [he])]
  rw [← card_image_of_injOn hi]
  apply XYSort.scale_bound a
  · intro x y h
    obtain ⟨⟨u,p⟩, hp, he⟩ := mem_image.mp h
    change (u, dst u p) = (x, y) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact mem_image.mpr ⟨(dst u p,p), (hs u p hp).1, Prod.ext rfl (hs u p hp).2⟩
  · intro x y h
    obtain ⟨⟨u,p⟩, hp, he⟩ := mem_image.mp h
    change (u, dst u p) = (x, y) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hn u p hp
  · intro x y z h k hl
    obtain ⟨⟨u,p⟩, hp, he⟩ := mem_image.mp h
    obtain ⟨⟨v,q⟩, hq, hf⟩ := mem_image.mp k
    change (u, dst u p) = (x, y) at he
    change (v, dst v q) = (x, z) at hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hv, hz⟩ := Prod.mk.inj hf
    subst v z
    rw [hu u p q hp hq hl]

private theorem sum_change {n r : ℕ} (A : Fin n → ℤ) (x : Fin r → Fin n) (i : Fin r) (b : Fin n) :
    (∑ j, A (x j)) - (∑ j, A (Function.update x i b j)) = A (x i) - A b := by
  have h : (∑ j ∈ univ.erase i, A (Function.update x i b j)) =
      ∑ j ∈ univ.erase i, A (x j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [← add_sum_erase _ (fun j => A (x j)) (mem_univ i),
    ← add_sum_erase _ (fun j => A (Function.update x i b j)) (mem_univ i), h,
    Function.update_self]
  omega

variable {n r : ℕ}
theorem flip_inv (f : Cell n → Cell n) (hf : Function.Involutive f) (x : Tup n r) (p : Cell r) :
    flipAt f (flipAt f x p) p = x := by
  simp [flipAt, entry, hf _]

theorem flip_active (f : Cell n → Cell n) (hf : Function.Involutive f) (x : Tup n r) (p : Cell r)
    (h : entry x p ∈ active f) : entry (flipAt f x p) p ∈ active f := by
  have he : entry (flipAt f x p) p = f (entry x p) := by simp [entry, flipAt]
  rw [he]
  simp only [active, mem_filter, mem_univ, true_and, hf _] at h ⊢
  exact Ne.symm h

theorem good_bound (A B : Fin n → ℤ) (f : Cell n → Cell n) (hf : Function.Involutive f)
    (hv : ∀ e ∈ active f, val A B e ≠ val A B (f e)) (r : ℕ) :
    (good f (color A B f) r).card ≤
      4 * Fintype.card (Tup n r) * Nat.clog 2 (Fintype.card (Tup n r)) := by
  classical
  let a : Tup n r → ℤ := fun x => (∑ j, A (x.1 j)) + (∑ j, B (x.2 j))
  have diff (x : Tup n r) (p : Cell r) :
      a x - a (flipAt f x p) = val A B (entry x p) - val A B (f (entry x p)) := by
    have ha := sum_change A x.1 p.1 (f (entry x p)).1
    have hb := sum_change B x.2 p.2 (f (entry x p)).2
    simp only [a, flipAt, val, entry] at *
    omega
  apply graph_count a _ (flipAt f)
  · intro x p h
    simp only [good, mem_filter, mem_univ, true_and, flip_inv f hf] at h ⊢
    exact ⟨⟨flip_active f hf x p h.1, h.2.2, h.2.1⟩, True.intro⟩
  · intro x p h he
    simp only [good, mem_filter, mem_univ, true_and] at h
    have hd := diff x p
    rw [he, sub_self] at hd
    exact hv _ h.1 (sub_eq_zero.mp hd.symm)
  · intro x p q hp hq he
    simp only [good, mem_filter, mem_univ, true_and] at hp hq
    rw [diff, diff] at he
    exact hq.2.1 p hp.1 he

end XYSort
end

-- Solutions.Lift
section
namespace XYSort
open Finset
private theorem times_sum {ι : Type} (s : Finset ι) (k : ℕ) (g : ι → ℕ) :
    k * ∑ i ∈ s, g i = ∑ i ∈ s, k * g i := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using (sum_nsmul s k g).symm

private theorem half_remains {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (f : Cell n → Cell n) (hf : Function.Involutive f) (c : Cell n → ℕ)
    (hs : sparse f c r) (p : Cell r) :
    Fintype.card (Tup n r) * (active f).card ≤
      (2 * n^2) * ((good f c r).filter (fun e => e.2 = p)).card := by
  classical
  let D := univ.filter (fun x : Tup n r => entry x p ∈ active f)
  let B := D.filter (fun x => ¬ uniqueAt f c x p)
  let C := fun q : Cell r => univ.filter (fun x : Tup n r => entry x p ∈ active f ∧
      entry x q ∈ active f ∧ c (entry x q) = c (entry x p))
  have hB : 4 * B.card ≤ D.card := by
    let S := univ.erase p
    have sub : B ⊆ S.biUnion C := by
      intro x hx
      obtain ⟨hd, hu⟩ := mem_filter.mp hx
      unfold uniqueAt at hu
      push Not at hu
      obtain ⟨q, hq, he, hne⟩ := hu
      exact mem_biUnion.mpr ⟨q, mem_erase.mpr ⟨hne, mem_univ _⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2, hq, he⟩⟩
    apply Nat.le_of_mul_le_mul_left (c := r^2) _ (by positivity)
    calc
      _ = 4 * r^2 * B.card := by ring
      _ ≤ 4 * r^2 * (∑ q ∈ S, (C q).card) :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ q ∈ S, 4 * r^2 * (C q).card := times_sum _ _ _
      _ ≤ ∑ _q ∈ S, D.card := sum_le_sum fun q hq =>
        collision_count hn f c hs p q (mem_erase.mp hq).1.symm
      _ = S.card * D.card := sum_const_nat (fun _ _ => rfl)
      _ ≤ r^2 * D.card := by
        apply Nat.mul_le_mul_right
        simpa [Cell, Fintype.card_prod, pow_two] using (card_le_univ S)
  let U := D.filter (fun x => uniqueAt f c x p ∧ uniqueAt f c (flipAt f x p) p)
  have sub : D ⊆ U ∪ (B ∪ B.image (fun x => flipAt f x p)) := by
    intro x hx
    by_cases h : uniqueAt f c x p
    · by_cases h' : uniqueAt f c (flipAt f x p) p
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h, h'⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
          ⟨flipAt f x p, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            flip_active f hf x p (mem_filter.mp hx).2⟩, h'⟩, flip_inv f hf x p⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx, h⟩))
  have hD : D.card ≤ 2 * U.card := by
    have hh := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))
    omega
  have hi : U.card ≤ ((good f c r).filter (fun e => e.2 = p)).card := by
    apply card_le_card_of_injOn (fun x => (x,p))
    · intro x hx
      obtain ⟨hd, hu⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2, hu⟩, rfl⟩
    · intro x _ y _ h
      exact (Prod.mk.inj h).1
  rw [← active_count f p, mul_comm 2 (n^2), mul_assoc]
  exact Nat.mul_le_mul_left _ (hD.trans (Nat.mul_le_mul_left _ hi))

theorem matching_bound {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (A B : Fin n → ℤ) (f : Cell n → Cell n) (hf : Function.Involutive f)
    (hv : ∀ e ∈ active f, val A B e ≠ val A B (f e))
    (hs : sparse f (color A B f) r) :
    r * (active f).card ≤ 16 * n^2 * Nat.clog 2 n := by
  classical
  let T := Fintype.card (Tup n r)
  let G := good f (color A B f) r
  have hcard : T = n^r * n^r := by simp [T, Fintype.card_prod]
  have hlog : Nat.clog 2 T ≤ Nat.clog 2 n * r + Nat.clog 2 n * r := by
    apply Nat.clog_le_of_le_pow
    rw [hcard, pow_add, pow_mul]
    have h := Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) n) r
    exact Nat.mul_le_mul h h
  have ht : 0 < T := by rw [hcard]; positivity
  apply Nat.le_of_mul_le_mul_left (c := r * T) _ (by positivity)
  calc
    _ = ∑ _p : Cell r, T * (active f).card := by
      rw [sum_const_nat (m := T * (active f).card) (fun _ _ => rfl)]
      simp [Cell, Fintype.card_prod]; ring
    _ ≤ ∑ p : Cell r, (2 * n^2) * (G.filter (fun e => e.2 = p)).card :=
      sum_le_sum fun p _ => half_remains hn hr f hf _ hs p
    _ = (2 * n^2) * G.card := by
      rw [← times_sum]
      exact congrArg _ (card_eq_sum_card_fiberwise (s := G) (f := Prod.snd)
        (t := univ) (fun _ _ => mem_univ _)).symm
    _ ≤ (2 * n^2) * (4 * T * (Nat.clog 2 n * r + Nat.clog 2 n * r)) :=
      Nat.mul_le_mul_left _ ((good_bound A B f hf hv r).trans (Nat.mul_le_mul_left _ hlog))
    _ = _ := by ring

end XYSort
end

-- Solutions.Heavy
section
namespace XYSort
open Finset
private theorem line_bound {n r : ℕ} (f : Cell n → Cell n) (c : Cell n → ℕ)
    (records : Cell n → List ℕ) (hrec : ∀ e ∈ active f, c e ∈ records e)
    (line : Fin n → Cell n) (s : ℕ)
    (hmiss : ∀ j, line j ∈ active f → c (line j) = s →
      ¬ n ≤ 4 * r^2 * (∑ k, (records (line k)).count s)) :
    4 * r^2 * (univ.filter fun j => line j ∈ active f ∧ c (line j) = s).card ≤ n := by
  let D := univ.filter fun j => line j ∈ active f ∧ c (line j) = s
  change 4 * r^2 * D.card ≤ n
  by_cases h : D.Nonempty
  · obtain ⟨j,hj⟩ := h
    obtain ⟨ha,he⟩ := (mem_filter.mp hj).2
    have hcount : D.card ≤ ∑ k, (records (line k)).count s := by
      rw [card_eq_sum_ones]
      refine le_trans ?_ (sum_le_sum_of_subset (subset_univ D))
      apply sum_le_sum
      intro k hk
      obtain ⟨hak,hek⟩ := (mem_filter.mp hk).2
      exact List.count_pos_iff.mpr (hek ▸ hrec _ hak)
    exact (Nat.mul_le_mul_left _ hcount).trans (le_of_not_ge (hmiss j ha he))
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem heavy_scale {n L : ℕ} (hn : 0 < n) (hL : 16 * Nat.clog 2 n < L)
    (A B : Fin n → ℤ) (f : Cell n → Cell n) (hf : Function.Involutive f)
    (hv : ∀ e ∈ active f, val A B e ≠ val A B (f e))
    (hsize : n^2 ≤ L^9 * (active f).card)
    (records : Cell n → List ℕ) (hrec : ∀ e ∈ active f, color A B f e ∈ records e) :
    ∃ e ∈ active f, kept records (L^10) e (color A B f e) := by
  by_contra h
  push Not at h
  have hs : sparse f (color A B f) (L^10) := by
    intro i s
    constructor
    · apply line_bound f (color A B f) records hrec (fun j => (i,j)) s
      intro j ha he ht
      apply h (i,j) ha
      rw [he]
      exact Or.inl ht
    · apply line_bound f (color A B f) records hrec (fun j => (j,i)) s
      intro j ha he ht
      apply h (j,i) ha
      rw [he]
      exact Or.inr ht
  have hl : 0 < L := by omega
  have hm := matching_bound hn (by positivity) A B f hf hv hs
  exact (lt_irrefl (L * n^2)) (calc
    L * n^2 ≤ L * (L^9 * (active f).card) := Nat.mul_le_mul_left L hsize
    _ = L^10 * (active f).card := by ring
    _ ≤ 16 * n^2 * Nat.clog 2 n := hm
    _ = 16 * Nat.clog 2 n * n^2 := by ring
    _ < L * n^2 := Nat.mul_lt_mul_of_pos_right hL (by positivity))

end XYSort
end

-- Solutions.ScaleTable
section
namespace XYSort
open Finset
variable {n d : ℕ}
def scaleTable (A B : Fin n → ℤ) (p q : Cell n) : ℕ :=
  Nat.log 2 (val A B p - val A B q).natAbs

private def shiftScale (A B : Fin n → ℤ) (p q : Cell n) : ℕ :=
  Nat.log 2 (val A B p - val A B q).toNat

private def decodeScale (f : Cell n → Cell n → ℕ) (p q : Cell n) := f p q + f q p

private theorem decode_shiftScale (A B : Fin n → ℤ) :
    decodeScale (shiftScale A B) = scaleTable A B := by
  funext p q
  unfold decodeScale scaleTable shiftScale
  rcases le_total (val A B p) (val A B q) with h|h
  · rw [show (val A B p - val A B q).toNat = 0 by omega,
      show (val A B q - val A B p).toNat = (val A B p - val A B q).natAbs by omega]
    simp
  · rw [show (val A B q - val A B p).toNat = 0 by omega,
      show (val A B p - val A B q).toNat = (val A B p - val A B q).natAbs by omega]
    simp

private def marg (r : Cell n → ℕ) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => ∑ j, r (i,j), fun j => ∑ i, r (i,j))

private theorem marg_sum (r : Cell n → ℕ) (A B : Fin n → ℤ) :
    ∑ p, val A B p * (r p : ℤ) =
      (∑ i, A i * ((marg r).1 i : ℤ)) + ∑ j, B j * ((marg r).2 j : ℤ) := by
  simp only [marg, Fintype.sum_prod_type, val, add_mul, sum_add_distrib, Nat.cast_sum, mul_sum]
  rw [sum_comm (f := fun i j => B j * (r (i,j) : ℤ))]

private def lhsCounts (f : Cell n → Cell n → ℕ) (p : Cell n) := ∑ q, f p q

private def rhsCounts (f : Cell n → Cell n → ℕ) (q : Cell n) := ∑ p, f p q

private theorem scale_sum (f : Cell n → Cell n → ℕ) (A B : Fin n → ℤ) :
    (∑ p, ∑ q, (val A B p - val A B q) * (f p q : ℤ)) =
      (∑ p, val A B p * (lhsCounts f p : ℤ)) -
      (∑ q, val A B q * (rhsCounts f q : ℤ)) := by
  simp only [lhsCounts, rhsCounts, sub_mul, sum_sub_distrib, Nat.cast_sum, mul_sum]
  rw [sum_comm (f := fun p q => val A B q * (f p q : ℤ))]

private theorem scale_inj (A B C D : Fin n → ℤ)
    (h₁ : marg (lhsCounts (shiftScale A B)) = marg (lhsCounts (shiftScale C D)))
    (h₂ : marg (rhsCounts (shiftScale A B)) = marg (rhsCounts (shiftScale C D))) :
    shiftScale A B = shiftScale C D := by
  let f := shiftScale A B
  let g := shiftScale C D
  have eq (X Y : Fin n → ℤ) :
      ∑ p, ∑ q, (val X Y p - val X Y q) * ((f p q : ℤ) - g p q) = 0 := by
    simp only [mul_sub, sum_sub_distrib]
    rw [scale_sum,scale_sum,marg_sum,marg_sum,marg_sum,marg_sum]
    unfold f g
    rw [h₁,h₂,sub_self]
  let L (p q : Cell n) :=
    ((val A B p - val A B q) - (val C D p - val C D q)) * ((f p q : ℤ) - g p q)
  have sum0 : ∑ p, ∑ q, L p q = 0 := by
    simp only [L,sub_mul,sum_sub_distrib] at eq ⊢
    rw [eq,eq,sub_zero]
  have strict (p q : Cell n) (h : f p q ≠ g p q) : 0 < L p q := by
    rcases lt_or_gt_of_ne h with h'|h'
    · have hd : val A B p - val A B q < val C D p - val C D q := by
        by_contra! e
        exact h'.not_ge (Nat.log_mono_right (Int.toNat_le_toNat e))
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hd) (sub_neg.mpr (by exact_mod_cast h'))
    · have hd : val C D p - val C D q < val A B p - val A B q := by
        by_contra! e
        exact h'.not_ge (Nat.log_mono_right (Int.toNat_le_toNat e))
      exact mul_pos (sub_pos.mpr hd) (sub_pos.mpr (by exact_mod_cast h'))
  have nn (p q : Cell n) : 0 ≤ L p q := by
    by_cases h : f p q = g p q
    · simp [L,h]
    · exact (strict p q h).le
  funext p q
  by_contra h
  have lo := single_le_sum (s := univ) (f := fun p => ∑ q, L p q)
    (fun i _ => sum_nonneg (fun j _ => nn i j)) (mem_univ p)
  exact (strict p q h).not_ge ((single_le_sum (fun j _ => nn p j) (mem_univ q)).trans
    (lo.trans_eq sum0))

private noncomputable def dirTables (n d : ℕ) : Finset (Cell n → Cell n → ℕ) := by
  classical
  exact (univ.image fun f : Cell n → Cell n → Fin (d+1) => fun p q => (f p q).val).filter
    (fun f => ∃ A B : Fin n → ℤ, f = shiftScale A B)

noncomputable def scaleTables (n d : ℕ) : Finset (Cell n → Cell n → ℕ) := by
  classical
  exact (dirTables n d).image decodeScale

theorem scaleTable_mem (A B : Fin n → ℤ)
    (h : ∀ p q, (val A B p - val A B q).natAbs < 2^d) :
    scaleTable A B ∈ scaleTables n d := by
  classical
  unfold scaleTables
  refine mem_image.mpr ⟨shiftScale A B,?_,decode_shiftScale A B⟩
  have hd (p q : Cell n) : shiftScale A B p q < d + 1 := by
    unfold shiftScale
    by_cases hz : (val A B p - val A B q).toNat = 0
    · simp [hz]
    apply Nat.lt_succ_of_le
    apply Nat.le_of_lt
    apply Nat.log_lt_of_lt_pow hz
    have := h p q
    omega
  unfold dirTables
  exact mem_filter.mpr ⟨mem_image.mpr
    ⟨fun p q => ⟨shiftScale A B p q, hd p q⟩,mem_univ _,rfl⟩,A,B,rfl⟩

private theorem small_marg (r : Cell n → ℕ) (h : ∀ p, r p ≤ n^2*d) (a : Fin n → Cell n) :
    ∑ i, r (a i) < n^3*d+1 := by
  apply Nat.lt_succ_of_le
  calc
    _ ≤ ∑ _ : Fin n, n^2*d := sum_le_sum fun i _ => h _
    _ = n^3*d := by simp; ring

private abbrev PairCode (n d : ℕ) :=
  (Fin n → Fin (n^3*d+1)) × (Fin n → Fin (n^3*d+1))

private def margCode (r : Cell n → ℕ) (h : ∀ p, r p ≤ n^2*d) : PairCode n d :=
  (fun i => ⟨(marg r).1 i, small_marg r h (fun j => (i,j))⟩,
   fun j => ⟨(marg r).2 j, small_marg r h (fun i => (i,j))⟩)

private theorem margCode_eq {r s : Cell n → ℕ} {hr : ∀ p, r p ≤ n^2*d}
    {hs : ∀ p, s p ≤ n^2*d} (e : margCode r hr = margCode s hs) : marg r = marg s :=
  Prod.ext (funext fun i => congrArg Fin.val (congrFun (congrArg Prod.fst e) i))
    (funext fun j => congrArg Fin.val (congrFun (congrArg Prod.snd e) j))

theorem scaleTables_card (n d : ℕ) :
    (scaleTables n d).card ≤ (n^3*d+1)^(4*n) := by
  classical
  have bd (f : dirTables n d) (p q : Cell n) : f.val p q ≤ d := by
    have hf := f.property
    unfold dirTables at hf
    obtain ⟨g,_,hg⟩ := mem_image.mp (mem_filter.mp hf).1
    rw [← hg]
    exact Nat.le_of_lt_succ (g p q).isLt
  have sb (r : Cell n → ℕ) (h : ∀ p, r p ≤ d) : ∑ p, r p ≤ n^2*d := by
    calc
      _ ≤ ∑ _ : Cell n, d := sum_le_sum fun i _ => h _
      _ = n^2*d := by simp [Cell,Fintype.card_prod,pow_two]
  let encode : dirTables n d → PairCode n d × PairCode n d := fun f =>
    (margCode (lhsCounts f.val) (fun p => sb _ (bd f p)),
     margCode (rhsCounts f.val) (fun q => sb _ (fun p => bd f p q)))
  have inj : Function.Injective encode := by
    intro f g e
    have h₁ : marg (lhsCounts f.val) = marg (lhsCounts g.val) :=
      margCode_eq (hr := fun p => sb _ (bd f p)) (hs := fun p => sb _ (bd g p)) (congrArg Prod.fst e)
    have h₂ : marg (rhsCounts f.val) = marg (rhsCounts g.val) :=
      margCode_eq (hr := fun q => sb _ (fun p => bd f p q)) (hs := fun q => sb _ (fun p => bd g p q)) (congrArg Prod.snd e)
    have hf := f.property
    have hg := g.property
    unfold dirTables at hf hg
    obtain ⟨A,B,he⟩ := (mem_filter.mp hf).2
    obtain ⟨C,D,he'⟩ := (mem_filter.mp hg).2
    apply Subtype.ext
    rw [he,he'] at h₁ h₂ ⊢
    exact scale_inj A B C D h₁ h₂
  unfold scaleTables
  apply card_image_le.trans
  rw [show 4*n = n+n+(n+n) by ring]
  simpa [PairCode,Fintype.card_prod,Fintype.card_fun,pow_add] using
    Fintype.card_le_of_injective encode inj

end XYSort
end

-- Solutions.MatchedScale
section
namespace XYSort
open Finset
variable {n L : ℕ}
/-- A matching as used in the sampling lemma defines an involution fixing
every unmatched cell. Its active set has two vertices for each edge. -/
theorem matching_involution (M : Finset (Cell n × Cell n)) (hm : IsMatching M) :
    ∃ f : Cell n → Cell n, Function.Involutive f ∧ (active f).card = 2*M.card ∧
      ∀ x ∈ active f, (x,f x) ∈ M ∨ (f x,x) ∈ M := by
  classical
  let R (x y : Cell n) := (x,y) ∈ M ∨ (y,x) ∈ M
  have symm {x y} (h : R x y) : R y x := h.symm
  have ne {x y} (h : R x y) : x ≠ y := by
    rcases h with h|h
    · exact hm.1 _ h
    · exact (hm.1 _ h).symm
  have unique {x y z} (hxy : R x y) (hxz : R x z) : y = z := by
    rcases hxy with h|h <;> rcases hxz with k|k
    · exact congrArg Prod.snd (show (x,y) = (x,z) from
        by_contra fun e => (hm.2 _ h _ k e).1 rfl)
    · have e : (x,y) = (z,x) := by_contra fun e => (hm.2 _ h _ k e).2.1 rfl
      exact ((hm.1 _ h) ((congrArg Prod.snd e).symm)).elim
    · have e : (y,x) = (x,z) := by_contra fun e => (hm.2 _ h _ k e).2.2.1 rfl
      exact ((hm.1 _ h) (congrArg Prod.fst e)).elim
    · exact congrArg Prod.fst (show (y,x) = (z,x) from
        by_contra fun e => (hm.2 _ h _ k e).2.2.2 rfl)
  let f (x : Cell n) := if h : ∃ y, R x y then h.choose else x
  have maps {x y} (h : R x y) : f x = y := by
    have ht : ∃ z, R x z := ⟨y,h⟩
    rw [show f x = ht.choose from dif_pos ht]
    exact unique ht.choose_spec h
  have partner (x) (hx : f x ≠ x) : R x (f x) := by
    by_cases h : ∃ y, R x y
    · rw [show f x = h.choose from dif_pos h]
      exact h.choose_spec
    · exact (hx (dif_neg h)).elim
  have invol : Function.Involutive f := by
    intro x
    by_cases hx : f x = x
    · rw [hx,hx]
    exact maps (symm (partner _ hx))
  refine ⟨f,invol,?_,fun x hx => partner x (mem_filter.mp hx).2⟩
  have left : Set.InjOn Prod.fst (M : Set (Cell n × Cell n)) := by
    intro e he d hd hed
    exact by_contra fun h => (hm.2 _ he _ hd h).1 hed
  have right : Set.InjOn Prod.snd (M : Set (Cell n × Cell n)) := by
    intro e he d hd hed
    exact by_contra fun h => (hm.2 _ he _ hd h).2.2.2 hed
  have dis : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨d,hd,eq⟩ := mem_image.mp hy
    by_cases h : e = d
    · subst d
      exact hm.1 _ he eq.symm
    exact (hm.2 _ he _ hd h).2.1 eq.symm
  have activeEq : active f = M.image Prod.fst ∪ M.image Prod.snd := by
    ext x
    constructor
    · intro hx
      rcases partner x (mem_filter.mp hx).2 with h|h
      · exact mem_union_left _ (mem_image_of_mem Prod.fst h)
      · exact mem_union_right _ (mem_image_of_mem Prod.snd h)
    · intro hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hx
        exact (maps (Or.inl h : R x y)).trans_ne (ne (Or.inl h : R x y)).symm
      · obtain ⟨⟨y,x⟩,h,rfl⟩ := mem_image.mp hx
        exact (maps (Or.inr h : R x y)).trans_ne (ne (Or.inr h : R x y)).symm
  rw [activeEq,card_union_of_disjoint dis,card_image_of_injOn left,card_image_of_injOn right,
    two_mul]

theorem scaleTable_symm (A B : Fin n → ℤ) (p q : Cell n) :
    scaleTable A B p q = scaleTable A B q p := by
  unfold scaleTable
  congr 1
  omega

/-- A sufficiently large matching whose scales were recorded at both
endpoints must have a retained scale at one of them. -/
theorem matched_scale (hn : 0 < n) (hL : 16 * Nat.clog 2 n < L)
    (A B : Fin n → ℤ) (hinj : Function.Injective (val A B))
    (M : Finset (Cell n × Cell n)) (hm : IsMatching M)
    (hsize : n^2 ≤ L^9 * (2*M.card)) (records : Cell n → List ℕ)
    (hrec : ∀ e ∈ M, scaleTable A B e.1 e.2 ∈ records e.1 ∧
                      scaleTable A B e.1 e.2 ∈ records e.2) :
    ∃ e ∈ M, kept records (L^10) e.1 (scaleTable A B e.1 e.2) ∨
             kept records (L^10) e.2 (scaleTable A B e.1 e.2) := by
  obtain ⟨f,hf,hcard,hpair⟩ := matching_involution M hm
  have hv : ∀ x ∈ active f, val A B x ≠ val A B (f x) :=
    fun x hx h => (mem_filter.mp hx).2 (hinj h).symm
  have hr (x) (hx : x ∈ active f) : color A B f x ∈ records x := by
    change scaleTable A B x (f x) ∈ records x
    rcases hpair _ hx with h|h
    · exact (hrec _ h).1
    rw [scaleTable_symm]
    exact (hrec _ h).2
  obtain ⟨x,hx,keep⟩ := heavy_scale hn hL A B f hf hv (by rwa [hcard]) records hr
  change kept records (L^10) x (scaleTable A B x (f x)) at keep
  rcases hpair _ hx with h|h
  · exact ⟨_,h,Or.inl keep⟩
  rw [scaleTable_symm] at keep
  exact ⟨_,h,Or.inr keep⟩

theorem mem_lineScales (hn : 0 < n) (records : Fin n → List ℕ) (r s : ℕ) :
    s ∈ lineScales records r ↔ n ≤ 4 * r^2 * (∑ i, (records i).count s) := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  by_contra hnone
  have hz : ∑ i, (records i).count s = 0 := by
    refine sum_eq_zero fun i hi => List.count_eq_zero_of_not_mem (fun hs => ?_)
    exact hnone (mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr hs⟩)
  rw [hz,mul_zero] at h
  exact hn.not_ge h

theorem kept_iff_scales (hn : 0 < n) (records : Cell n → List ℕ)
    (r : ℕ) (e : Cell n) (s : ℕ) :
    kept records r e s ↔ s ∈ rowScales records r e.1 ∨ s ∈ columnScales records r e.2 := by
  rw [rowScales,columnScales,mem_lineScales hn,mem_lineScales hn]
  rfl

private theorem sum_counts_le (S : Finset ℕ) (l : List ℕ) :
    ∑ s ∈ S, l.count s ≤ l.length := by
  rw [← l.sum_toFinset_count_eq_length]
  calc
    _ = ∑ s ∈ S.filter (· ∈ l.toFinset), l.count s := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi h
      exact List.count_eq_zero_of_not_mem (fun hm =>
        h (mem_filter.mpr ⟨hi,List.mem_toFinset.mpr hm⟩))
    _ ≤ _ := sum_le_sum_of_subset (fun _ hi => (mem_filter.mp hi).2)

theorem lineScales_card (hn : 0 < n) (records : Fin n → List ℕ)
    (r : ℕ) {D : ℕ} (hlen : ∀ i, (records i).length ≤ D) :
    (lineScales records r).card ≤ 4 * r^2 * D := by
  let S := lineScales records r
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n * S.card = ∑ _s ∈ S, n := by simp [Nat.mul_comm]
    _ ≤ ∑ s ∈ S, 4 * r^2 * (∑ i, (records i).count s) :=
      sum_le_sum (fun s hs => (mem_lineScales hn records r s).mp hs)
    _ = 4 * r^2 * ∑ i, ∑ s ∈ S, (records i).count s := by rw [← mul_sum,sum_comm]
    _ ≤ 4 * r^2 * ∑ _i : Fin n, D := Nat.mul_le_mul_left _
      (sum_le_sum fun i _ => (sum_counts_le S (records i)).trans (hlen i))
    _ = n * (4 * r^2 * D) := by simp; ring

/-- Three possible scales for each of at most six times L² neighbours
produce at most 72 L²² distinct retained scales on any row or column. -/
theorem scale_lists_card (hn : 0 < n) (records : Cell n → List ℕ)
    (hlen : ∀ e, (records e).length ≤ 18*L^2) (i : Fin n) :
    (rowScales records (L^10) i).card ≤ 72*L^22 ∧
    (columnScales records (L^10) i).card ≤ 72*L^22 := by
  rw [show 72*L^22 = 4 * (L^10)^2 * (18*L^2) by ring]
  exact ⟨lineScales_card hn (fun j => records (i,j)) _ (fun _ => hlen _),
         lineScales_card hn (fun j => records (j,i)) _ (fun _ => hlen _)⟩

end XYSort
end

-- Solutions.BandMatching
section
namespace XYSort
open Finset
private theorem band_gap {x y s t : ℕ} (ht : 0 < t) (lt : x < y)
    (same : x/t = y/t) (modEq : x%s = y%s) : x+s ≤ y ∧ y ≤ x+t := by
  constructor
  · have h := Nat.mod_add_div x s
    have k := Nat.mod_add_div y s
    have hdiv : x/s < y/s := by
      by_contra! hle
      have := Nat.mul_le_mul_left s hle
      omega
    have step := Nat.mul_le_mul_left s (show x/s+1 ≤ y/s from hdiv)
    rw [Nat.mul_succ] at step
    omega
  · have h := Nat.mod_add_div x t
    rw [same] at h
    have k := Nat.mod_add_div y t
    have := Nat.mod_lt y ht
    omega

/-- If more than L⁵ positions per band remain on average, two entries share a
band number and a residue modulo L⁵. Their difference is in the required range. -/
private theorem band_pair {V : Type} {N L : ℕ} (a : V → ℕ)
    (ha : Function.Injective a) (bound : ∀ x, a x < N) (S : Finset V) (hL : 0 < L)
    (hs : (N/L^6+1)*L^5 < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ a x + L^5 ≤ a y ∧ a y ≤ a x + L^6 := by
  let B := range (N/L^6+1) ×ˢ range (L^5)
  let f (x : V) := (a x / L^6, a x % L^5)
  have small : B.card < S.card := by simpa only [B,card_product,card_range] using hs
  have maps : Set.MapsTo f S B := by
    intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (bound x).le)),mem_range.mpr (Nat.mod_lt _ (pow_pos hL _))⟩
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small maps
  obtain ⟨same,rem⟩ := Prod.mk.inj eq
  rcases lt_or_gt_of_ne (ha.ne ne) with h|h
  · exact ⟨x,hx,y,hy,ne,band_gap (pow_pos hL _) h same rem⟩
  · exact ⟨y,hy,x,hx,ne.symm,band_gap (pow_pos hL _) h same.symm rem.symm⟩

/-- The deterministic matching used in Claim 6.3. Each step removes two
vertices, and the remaining set is still large enough for the next step. -/
theorem band_matching {V : Type} [Fintype V] [DecidableEq V] {N L m : ℕ}
    (a : V → ℕ) (ha : Function.Injective a) (bound : ∀ x, a x < N) (S : Finset V)
    (hL : 0 < L) (hs : 2*m + (N/L^6+1)*L^5 < S.card) :
    ∃ M : Finset (V × V), IsMatching M ∧ M.card = m ∧
      ∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S ∧ a p.1 + L^5 ≤ a p.2 ∧ a p.2 ≤ a p.1 + L^6 := by
  induction m generalizing S with
  | zero => exact ⟨∅,by simp [IsMatching],rfl,by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,y,hy,ne,lo,up⟩ := band_pair a ha bound S hL (by omega)
    have hy' : y ∈ S.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    obtain ⟨M,matched,card,good⟩ := ih ((S.erase x).erase y) (by
      rw [card_erase_of_mem hy',card_erase_of_mem hx]
      omega)
    have fresh (p : V × V) (hp : p ∈ M) :
        x ≠ p.1 ∧ x ≠ p.2 ∧ y ≠ p.1 ∧ y ≠ p.2 := by
      obtain ⟨hp1,hp2,_⟩ := good p hp
      simp only [mem_erase] at hp1 hp2
      exact ⟨hp1.2.1.symm,hp2.2.1.symm,hp1.1.symm,hp2.1.symm⟩
    have new : (x,y) ∉ M := fun h => (fresh _ h).1 rfl
    refine ⟨insert (x,y) M,⟨?_,?_⟩,by rw [card_insert_of_notMem new,card],?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact ne
      · exact matched.1 p hp
    · intro p hp q hq hn
      rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
      · exact (hn rfl).elim
      · exact fresh q hq
      · obtain ⟨b,c,d,e⟩ := fresh p hp
        exact ⟨b.symm,d.symm,c.symm,e.symm⟩
      · exact matched.2 p hp q hq hn
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact ⟨hx,hy,lo,up⟩
      · obtain ⟨hp1,hp2,h⟩ := good p hp
        simp only [mem_erase] at hp1 hp2
        exact ⟨hp1.2.2,hp2.2.2,h⟩

end XYSort
end

-- Solutions.BandFamily
section
namespace XYSort
open Finset
variable {n L : ℕ}
def band (a : Cell n → ℕ) (L : ℕ) (x y : Cell n) : Prop :=
  (a x + L^5 ≤ a y ∧ a y ≤ a x + L^6) ∨ (a y + L^5 ≤ a x ∧ a x ≤ a y + L^6)

noncomputable def missedCells (a : Cell n → ℕ) (L : ℕ)
    (f : Cell n → Cell n → ℕ) (test : Cell n → ℕ → Prop) := by
  classical
  exact univ.filter fun x => ¬ ∃ y, band a L x y ∧ test x (f x y)

theorem missed_iff {a : Cell n → ℕ} {f : Cell n → Cell n → ℕ} {test : Cell n → ℕ → Prop}
    {x : Cell n} : x ∈ missedCells a L f test ↔ ¬ ∃ y, band a L x y ∧ test x (f x y) := by
  classical
  simp [missedCells]

abbrev ScaleListCode (n L : ℕ) := Fin n → Fin (72*L^22) → Fin (n^2+2)

abbrev ScaleCode (n L : ℕ) := ScaleListCode n L × ScaleListCode n L

def scaleTest (c : ScaleCode n L) (p : Cell n) (s : ℕ) : Prop :=
  (∃ j, (c.1 p.1 j).val = s) ∨ ∃ j, (c.2 p.2 j).val = s

theorem list_code (S : Fin n → Finset ℕ) (size : ∀ i, (S i).card ≤ 72*L^22) :
    ∃ C : ScaleListCode n L, ∀ i s, s ≤ n^2 → ((∃ j, (C i j).val = s) ↔ s ∈ S i) := by
  classical
  let v := fun i (j : Fin (72*L^22)) =>
    if hj : j.val < (S i).card then ((S i).equivFin.symm ⟨j,hj⟩).val else n^2+1
  refine ⟨fun i j => ⟨min (v i j) (n^2+1),by omega⟩,?_⟩
  intro i s hs
  constructor
  · rintro ⟨j,h⟩
    change min (v i j) (n^2+1) = s at h
    have e : v i j = s := by omega
    unfold v at e
    split at e
    · rw [← e]
      exact Subtype.property _
    · omega
  · intro h
    let k := (S i).equivFin ⟨s,h⟩
    let j : Fin (72*L^22) := ⟨k.val,k.isLt.trans_le (size i)⟩
    refine ⟨j,?_⟩
    have eq : v i j = s := by
      unfold v
      rw [dif_pos (show j.val < (S i).card from k.isLt)]
      exact congrArg Subtype.val ((S i).equivFin.symm_apply_apply ⟨s,h⟩)
    change min (v i j) (n^2+1) = s
    omega

noncomputable def bandFamily (a : Cell n → ℕ) (L : ℕ) : Finset (Finset (Cell n)) := by
  classical
  exact (scaleTables n (n^2) ×ˢ (univ : Finset (ScaleCode n L))).image
    fun c => missedCells a L c.1 (scaleTest c.2)

theorem bandFamily_bound (a : Cell n → ℕ) (hn : 2 ≤ n) (hl : 0 < L) :
    (bandFamily a L).card ≤ n^(500*n*L^22) := by
  classical
  have h₁ : n^3*n^2 + 1 ≤ n^6 := by
    rw [← pow_add]
    have hp : 0 < n^(3+2) := by positivity
    rw [show (6:ℕ) = 3+2+1 by decide,pow_succ n (3+2)]
    nlinarith
  have h₂ : n^2+2 ≤ n^3 := by
    rw [pow_succ]; nlinarith [Nat.pow_le_pow_left hn 2]
  unfold bandFamily
  apply card_image_le.trans
  rw [card_product,card_univ]
  have c : Fintype.card (ScaleCode n L) = (n^2+2)^(144*n*L^22) := by
    simp only [ScaleCode,ScaleListCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ← pow_mul,← pow_add]
    congr 1
    ring
  rw [c]
  calc
    _ ≤ (n^6)^(4*n) * (n^3)^(144*n*L^22) :=
      Nat.mul_le_mul ((scaleTables_card _ _).trans (Nat.pow_le_pow_left h₁ _))
        (Nat.pow_le_pow_left h₂ _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by omega)
      have := Nat.le_mul_of_pos_right n (show 0 < L^22 by positivity)
      nlinarith

theorem bandFamily_mem (a : Cell n → ℕ) (A B : Fin n → ℤ)
    (bits : ∀ p q, (val A B p - val A B q).natAbs < 2^(n^2))
    (R C : Fin n → Finset ℕ) (size : ∀ i, (R i).card ≤ 72*L^22 ∧ (C i).card ≤ 72*L^22)
    (test : Cell n → ℕ → Prop) (eq : ∀ x s, test x s ↔ s ∈ R x.1 ∨ s ∈ C x.2) :
    missedCells a L (scaleTable A B) test ∈ bandFamily a L := by
  classical
  obtain ⟨r,hr⟩ := list_code R (fun i => (size i).1)
  obtain ⟨c,hc⟩ := list_code C (fun i => (size i).2)
  refine mem_image.mpr ⟨(scaleTable A B,(r,c)),mem_product.mpr
    ⟨scaleTable_mem A B bits,mem_univ _⟩,?_⟩
  have e (x y : Cell n) : scaleTest (r,c) x (scaleTable A B x y) ↔
      test x (scaleTable A B x y) := by
    have small : scaleTable A B x y ≤ n^2 :=
      (Nat.log_mono_right (bits x y).le).trans (Nat.log_pow (by decide : 1 < 2) _).le
    exact (or_congr (hr _ _ small) (hc _ _ small)).trans (eq _ _).symm
  ext x
  simp only [missed_iff,e]

end XYSort
end

-- Solutions.PrefixScale
section
namespace XYSort
theorem prefixBits_mono (D t : ℕ) : Monotone (prefixBits D t) :=
  fun _ _ h => Nat.div_le_div_right h

theorem prefixBits_shorten {D r t a b : ℕ} (hrt : r ≤ t) (ht : t ≤ D)
    (eq : prefixBits D t a = prefixBits D t b) : prefixBits D r a = prefixBits D r b := by
  unfold prefixBits at *
  rw [show D-r = (D-t)+(t-r) by omega,Nat.pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,eq]

theorem lcp_le (D a b : ℕ) : lcp D a b ≤ D := Nat.findGreatest_le D

theorem lcp_eq {D a b : ℕ} (ha : a < 2^D) (hb : b < 2^D) :
    prefixBits D (lcp D a b) a = prefixBits D (lcp D a b) b := by
  apply Nat.findGreatest_spec (P := fun t => prefixBits D t a = prefixBits D t b) (Nat.zero_le D)
  simp [prefixBits,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]

theorem le_lcp {D t a b : ℕ} (ht : t ≤ D) (eq : prefixBits D t a = prefixBits D t b) :
    t ≤ lcp D a b :=
  Nat.le_findGreatest (P := fun t => prefixBits D t a = prefixBits D t b) ht eq

theorem shifted_fits {d a : ℕ} (ha : a < 2^d) : a + thirdShift (d+3) < 2^(d+3) := by
  unfold thirdShift
  rw [Nat.pow_add]
  omega

private theorem pow_two_mod_three (n : ℕ) : ∃ k : ℕ, 2^n = 3*k+1 ∨ 2^n = 3*k+2 := by
  induction n with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,h|h⟩ := ih
    · exact ⟨2*k,Or.inr (by rw [Nat.pow_succ,h]; omega)⟩
    · exact ⟨2*k+1,Or.inl (by rw [Nat.pow_succ,h]; omega)⟩

/-- At every dyadic width w ≥ 8, the shifted boundaries are separated from
the original boundaries by at least w/4 in both directions. -/
private theorem shift_separation {D u : ℕ} (hu : u ≤ D) (hw : 8 ≤ 2^u) :
    let w := 2^u
    let s := thirdShift D
    ∃ k : ℕ, 4*(k*w) + w ≤ 4*s ∧ 4*s + w ≤ 4*(k*w+w) := by
  dsimp only [thirdShift]
  obtain ⟨k,hk⟩ := pow_two_mod_three (D-u)
  have eq : 2^D = 2^(D-u) * 2^u := by rw [← Nat.pow_add,Nat.sub_add_cancel hu]
  refine ⟨k,?_⟩
  rcases hk with h|h <;> rw [h,Nat.add_mul,Nat.mul_assoc] at eq <;> omega

private theorem common_interval {D u a b : ℕ} (hu : u ≤ D) (hw : 8 ≤ 2^u)
    (hab : a < b) (hd : 4*(b-a) < 2^u) :
    a / 2^u = b / 2^u ∨ (a + thirdShift D) / 2^u = (b + thirdShift D) / 2^u := by
  let w := 2^u
  let s := thirdShift D
  let m := b / w
  obtain ⟨k,hlo,hhi⟩ := shift_separation hu hw
  change 4*(k*w)+w ≤ 4*s at hlo
  change 4*s+w ≤ 4*(k*w+w) at hhi
  have hmono : a / w ≤ b / w := Nat.div_le_div_right hab.le
  rcases hmono.eq_or_lt with h|h
  · exact Or.inl h
  right
  have ha : a < m * w := (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mp h
  have hb : m * w ≤ b := Nat.div_mul_le_self _ _
  have ha' : (m+k) * w ≤ a+s := by rw [Nat.add_mul]; omega
  have hb' : b+s < (m+k+1) * w := by rw [Nat.succ_mul,Nat.add_mul]; omega
  exact (Nat.div_eq_of_lt_le ha' (by omega : a+s < (m+k+1)*w)).trans
    (Nat.div_eq_of_lt_le (by omega : (m+k)*w ≤ b+s) hb').symm

theorem log_gap_lt {D t a b : ℕ} (hab : a < b)
    (eq : prefixBits D t a = prefixBits D t b) :
    Nat.log 2 (b-a) < D-t := by
  apply Nat.log_lt_of_lt_pow (by omega)
  let w := 2^(D-t)
  have hm := Nat.div_mul_le_self a w
  have hu := Nat.lt_div_mul_add (a := b) (b := w) (Nat.pow_pos (by decide))
  change a / w = b / w at eq
  rw [eq] at hm
  omega

/-- Equation (5). Use the longer of the two common prefixes. The width of
its dyadic interval determines the true scale up to three possibilities. -/
theorem prefix_scale {d a b : ℕ} (hab : a < b) (hb : b < 2^d) :
    let D := d+3
    let s := thirdShift D
    let t := max (lcp D a b) (lcp D (a+s) (b+s))
    let h := Nat.log 2 (b-a)
    a+s < 2^D ∧ b+s < 2^D ∧ D-t ∈ ({h+1,h+2,h+3} : Finset ℕ) := by
  intro D s t h
  have ha' : a+s < 2^D := shifted_fits (hab.trans hb)
  have hb' : b+s < 2^D := shifted_fits hb
  refine ⟨ha',hb',?_⟩
  have hu : h+3 ≤ D := by
    have : h < d := Nat.log_lt_of_lt_pow (by omega : b-a ≠ 0) (by omega)
    omega
  have hd : 4*(b-a) < 2^(h+3) := by
    have ht : b-a < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.pow_add] at ht ⊢
    omega
  have hw : 8 ≤ 2^(h+3) := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ h+3 by omega)
  have ht : D - (h+3) ≤ t := by
    have e : D - (D - (h+3)) = h+3 := by omega
    rcases common_interval hu hw hab hd with eq|eq
    · apply le_trans _ (le_max_left _ _)
      exact le_lcp (Nat.sub_le _ _) (by simpa only [prefixBits,e] using eq)
    · apply le_trans _ (le_max_right _ _)
      exact le_lcp (Nat.sub_le _ _) (by simpa only [prefixBits,e] using eq)
  have lo : h < D - lcp D a b :=
    log_gap_lt hab (lcp_eq (by omega) (by omega))
  have ls : h < D - lcp D (a+s) (b+s) := by
    simpa only [Nat.add_sub_add_right] using
      log_gap_lt (Nat.add_lt_add_right hab s) (lcp_eq ha' hb')
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

end XYSort
end

-- Solutions.ScaleCandidates
section
namespace XYSort
open Finset
theorem lcp_comm (D a b : ℕ) : lcp D a b = lcp D b a := by
  have aux (u : ℕ) :
      Nat.findGreatest (fun t => prefixBits D t a = prefixBits D t b) u =
      Nat.findGreatest (fun t => prefixBits D t b = prefixBits D t a) u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      simp only [Nat.findGreatest_succ,ih]
      simp only [eq_comm (a := prefixBits D (u+1) b)]
  exact aux D

theorem scaleCandidates_card (d a b : ℕ) : (scaleCandidates d a b).card ≤ 3 :=
  (card_filter_le _ _).trans card_le_three

theorem scaleCandidates_symm (d a b : ℕ) :
    scaleCandidates d a b = scaleCandidates d b a := by
  unfold scaleCandidates
  dsimp only
  rw [lcp_comm (d+3) a b,lcp_comm (d+3) (a + thirdShift (d+3)) (b + thirdShift (d+3))]

private theorem scaleCandidates_ordered {d a b : ℕ} (hab : a < b) (hb : b < 2^d) :
    Nat.log 2 (b-a) ∈ scaleCandidates d a b := by
  have small := Nat.log_lt_of_lt_pow (by omega : b-a ≠ 0) (show b-a < 2^d by omega)
  have hit := (prefix_scale hab hb).2.2
  simp only [scaleCandidates,mem_filter,mem_insert,mem_singleton] at hit ⊢
  omega

theorem scaleCandidates_hit {d a b : ℕ} (ha : a < 2^d) (hb : b < 2^d) (hne : a ≠ b) :
    Nat.log 2 ((a:ℤ)-b).natAbs ∈ scaleCandidates d a b := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [show ((a:ℤ)-b).natAbs = b-a by omega]
    exact scaleCandidates_ordered h hb
  · rw [show ((a:ℤ)-b).natAbs = a-b by omega,scaleCandidates_symm]
    exact scaleCandidates_ordered h ha

variable {n d : ℕ}
theorem cellCandidates_card (d : ℕ) (A B : Fin n → ℤ) (p q : Cell n) :
    (cellCandidates d A B p q).card ≤ 3 := scaleCandidates_card _ _ _

/-- §6.3. With nonnegative distinct d-bit sums the set recorded at either
endpoint always includes the true scale used by the matching argument. -/
theorem cellCandidates_hit (A B : Fin n → ℤ)
    (hn : ∀ p, 0 ≤ val A B p) (hb : ∀ p, (val A B p).toNat < 2^d)
    (hi : Function.Injective (val A B)) {p q : Cell n} (hne : p ≠ q) :
    scaleTable A B p q ∈ cellCandidates d A B p q := by
  have hne' : (val A B p).toNat ≠ (val A B q).toNat := by
    have := hi.ne hne
    have := hn p
    have := hn q
    omega
  simpa only [Int.toNat_of_nonneg (hn p),Int.toNat_of_nonneg (hn q),cellCandidates,scaleTable]
    using scaleCandidates_hit (hb p) (hb q) hne'

end XYSort
end

-- Solutions.BuildRecords
section
namespace XYSort
open Finset
variable {n d L D : ℕ} [NeZero d]
/-- An upper bound for the number of samples in the half-open full-order
interval starting at p also bounds the difference of the two sample ranks. -/
theorem sampleRank_gap {x : Cell n → Fin d} {a : Cell n → ℕ} {p q : Cell n}
    {r k : ℕ}
    (hcount : (univ.filter (fun v => x v = 0 ∧ a p ≤ a v ∧ a v < a p + r)).card ≤ k)
    (h : a q ≤ a p + r) :
    sampleRank x a q ≤ sampleRank x a p + k := by
  unfold sampleRank
  refine le_trans ?_ ((card_union_le _ _).trans (Nat.add_le_add le_rfl hcount))
  apply card_le_card
  intro v hv
  obtain ⟨hx,lt⟩ := (mem_filter.mp hv).2
  rcases lt_or_ge (a v) (a p) with hlt|hle
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hx,hlt⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx,hle,lt.trans_le h⟩)

theorem sampleNeighbors_card (x : Cell n → Fin d) (a : Cell n → ℕ)
    (ha : Function.Injective a) (k : ℕ) (p : Cell n) :
    (sampleNeighbors x a k p).card ≤ 2*k := by
  let r := sampleRank x a
  let I := Ico (r p - k) (r p + k + 1)
  have hI : r p ∈ I := mem_Ico.mpr ⟨Nat.sub_le _ _,by omega⟩
  have le : (I.erase (r p)).card ≤ 2*k := by
    rw [card_erase_of_mem hI,Nat.card_Ico]
    omega
  apply le_trans _ le
  apply card_le_card_of_injOn r
  · intro q hq
    obtain ⟨hp,hq',hne,hle,hge⟩ := (mem_filter.mp hq).2
    refine mem_erase.mpr ⟨fun e => hne (sampleRank_inj ha hp hq' e.symm),mem_Ico.mpr ?_⟩
    unfold r
    omega
  · intro i hi j hj e
    exact sampleRank_inj ha (mem_filter.mp hi).2.2.1 (mem_filter.mp hj).2.2.1 e

private theorem record_count (A B : Fin n → ℤ) (D : ℕ) (p : Cell n) (l : List (Cell n)) :
    (l.flatMap fun q => (cellCandidates D A B p q).toList).length ≤ 3*l.length := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.flatMap_cons,List.length_append,length_toList,List.length_cons]
    have := cellCandidates_card D A B p q
    omega

/-- §6.3. The sorted sample suffices to generate all the necessary records.
A cell in the sample contributes at most three scales for each of at most
3L² predecessors and 3L² successors. -/
theorem build_records (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (A B : Fin n → ℤ) (hn : ∀ p, 0 ≤ val A B p) (hb : ∀ p, (val A B p).toNat < 2^D)
    (hi : Function.Injective (val A B)) (hL : 0 < L)
    (density : ∀ k : ℕ, (univ.filter (fun p => x p = 0 ∧ k ≤ a p ∧ a p < k + L^6)).card ≤ 3*L^2) :
    let R := scaleRecords x a A B L D
    (∀ e, (R e).length ≤ 18*L^2) ∧
    (∀ p q, x p = 0 → x q = 0 → band a L p q → scaleTable A B p q ∈ R p) := by
  constructor
  · intro e
    apply (record_count A B D e _).trans
    rw [length_toList]
    have := sampleNeighbors_card x a ha (3*L^2) e
    omega
  · intro p q hp hq hband
    have h₅ := pow_pos hL 5
    have ne : p ≠ q := by
      intro eq
      subst q
      unfold band at hband
      omega
    have mem : q ∈ sampleNeighbors x a (3*L^2) p := by
      unfold band at hband
      exact mem_filter.mpr ⟨mem_univ _,hp,hq,ne,
        sampleRank_gap (density (a q)) (by omega),
        sampleRank_gap (density (a p)) (by omega)⟩
    exact List.mem_flatMap.mpr ⟨q,mem_toList.mpr mem,
      mem_toList.mpr (cellCandidates_hit A B hn hb hi ne)⟩

end XYSort
end

-- Solutions.Buckets
section
namespace XYSort
open Finset
variable {n d L k : ℕ} [NeZero d]
variable {a : Cell n → ℕ} {x : Cell n → Fin d} {p q : Cell n}
@[simp] theorem mem_bucket :
    p ∈ bucket x a k ↔ x p ≠ 0 ∧ sampleRank x a p = k := by
  simp [bucket]

theorem sampleRank_le_of_le (x : Cell n → Fin d) (h : a p ≤ a q) :
    sampleRank x a p ≤ sampleRank x a q := by
  apply card_le_card
  intro v hv
  obtain ⟨_,hx,hl⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_univ _,hx,hl.trans_le h⟩

theorem sampleRank_le_size (x : Cell n → Fin d) (a : Cell n → ℕ) (p : Cell n) :
    sampleRank x a p ≤ sampleSize x := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩

/-- For a nonsampled entry, a sampled key precedes it exactly when the
sampled key's rank is strictly below the entry's insertion position. -/
theorem sample_before_iff {v : Cell n} (hv : x v = 0) :
    a v < a p ↔ sampleRank x a v < sampleRank x a p :=
  ⟨sampleRank_lt hv,fun h => lt_of_not_ge fun le => h.not_ge (sampleRank_le_of_le x le)⟩

theorem before_sample_iff (ha : Function.Injective a) {v : Cell n} (hp : x p ≠ 0)
    (hv : x v = 0) : a p < a v ↔ sampleRank x a p ≤ sampleRank x a v := by
  have ne : a p ≠ a v := fun h => hp ((congrArg x (ha h)).trans hv)
  exact ⟨fun h => sampleRank_le_of_le x h.le,fun h =>
    lt_of_le_of_ne (le_of_not_gt fun lt => h.not_gt (sampleRank_lt hv lt)) ne⟩

/-- The extreme ranks inside a bucket cannot differ by L⁵ or more. -/
theorem bucket_card (ha : Function.Injective a)
    (spacing : ∀ c e, a c + L^5 ≤ a e → ∃ v, x v = 0 ∧ a c < a v ∧ a v < a e) (k : ℕ) :
    (bucket x a k).card ≤ L^5 := by
  rcases (bucket x a k).eq_empty_or_nonempty with empty|ne
  · simp [empty]
  obtain ⟨c,hc,lo⟩ := exists_min_image _ a ne
  have sub : (bucket x a k).image a ⊆ Ico (a c) (a c + L^5) := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    refine mem_Ico.mpr ⟨lo e he,lt_of_not_ge ?_⟩
    intro h
    obtain ⟨v,hv,hcv,hve⟩ := spacing c e h
    have lt := (sampleRank_le_of_le x hcv.le).trans_lt (sampleRank_lt hv hve)
    rw [(mem_bucket.mp hc).2,(mem_bucket.mp he).2] at lt
    exact lt_irrefl _ lt
  have bound := card_le_card sub
  rwa [card_image_of_injective _ ha,Nat.card_Ico,Nat.add_sub_cancel_left] at bound

@[simp] theorem mem_rightBoundary :
    p ∈ rightBoundary x a k ↔ x p = 0 ∧ sampleRank x a p = k := by
  simp [rightBoundary]

theorem rightBoundary_card (ha : Function.Injective a) (x : Cell n → Fin d) (k : ℕ) :
    (rightBoundary x a k).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,ep⟩ := mem_rightBoundary.mp hp
  obtain ⟨hq,eq⟩ := mem_rightBoundary.mp hq
  exact sampleRank_inj ha hp hq (ep.trans eq.symm)

@[simp] theorem mem_bucketPart : p ∈ bucketPart x a k ↔ sampleRank x a p = k := by
  simp only [bucketPart,List.mem_append,List.mem_mergeSort,mem_toList,mem_bucket,mem_rightBoundary]
  by_cases hp : x p = 0 <;> simp [hp]

theorem bucketPart_pairwise (ha : Function.Injective a) (x : Cell n → Fin d) (k : ℕ) :
    (bucketPart x a k).Pairwise (fun p q => a p < a q) := by
  let cmp := fun p q => decide (a p ≤ a q)
  have hle := List.pairwise_mergeSort (le := cmp)
    (by intro p q r; simp only [cmp,decide_eq_true_eq]; omega)
    (by intro p q; simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; omega)
    (bucket x a k).toList
  have nd := (List.mergeSort_perm (bucket x a k).toList cmp).nodup_iff.mpr (nodup_toList _)
  apply List.pairwise_append.mpr
  constructor
  · apply (hle.and nd).imp
    intro p q h
    exact lt_of_le_of_ne (of_decide_eq_true h.1) (fun eq => h.2 (ha eq))
  constructor
  · apply (nodup_toList _).imp_of_mem
    intro p q hp hq ne
    exact (ne (card_le_one.mp (rightBoundary_card ha x k) _ (mem_toList.mp hp) _
      (mem_toList.mp hq))).elim
  · intro p hp q hq
    obtain ⟨hp,ep⟩ := mem_bucket.mp (mem_toList.mp (List.mem_mergeSort.mp hp))
    obtain ⟨hq,eq⟩ := mem_rightBoundary.mp (mem_toList.mp hq)
    exact (before_sample_iff ha hp hq).mpr (ep.trans eq.symm).le

theorem mem_bucketOutput (x : Cell n → Fin d) (a : Cell n → ℕ) (p : Cell n) :
    p ∈ bucketOutput x a :=
  List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (sampleRank_le_size x a p)),
    mem_bucketPart.mpr rfl⟩

theorem bucketOutput_pairwise (ha : Function.Injective a) (x : Cell n → Fin d) :
    (bucketOutput x a).Pairwise (fun p q => a p < a q) := by
  refine List.pairwise_flatMap.mpr ⟨fun k _ => bucketPart_pairwise ha x k,?_⟩
  apply List.pairwise_lt_range.imp
  intro i j h p hp q hq
  rw [← mem_bucketPart.mp hp, ← mem_bucketPart.mp hq] at h
  exact lt_of_not_ge fun le => h.not_ge (sampleRank_le_of_le x le)

theorem bucketOutput_nodup (ha : Function.Injective a) (x : Cell n → Fin d) :
    (bucketOutput x a).Nodup :=
  (bucketOutput_pairwise ha x).imp fun lt eq => lt.ne (congrArg a eq)

theorem bucketOutput_length (ha : Function.Injective a) (x : Cell n → Fin d) :
    (bucketOutput x a).length = n^2 := by
  have full : (bucketOutput x a).toFinset = univ :=
    eq_univ_of_forall fun p => List.mem_toFinset.mpr (mem_bucketOutput x a p)
  rw [← List.toFinset_card_of_nodup (bucketOutput_nodup ha x),full,card_univ]
  simp [Cell,Fintype.card_prod,pow_two]

/-- A machine that has written the concatenated list to its designated
output cells meets the mission's exact sorting specification. No spacing
or probability assumption enters the correctness proof. -/
theorem bucket_sortedOutput (X Y : Fin n → ℝ) (x : Cell n → Fin d) (s : State)
    (written : ∀ i : Fin (bucketOutput x (trueRank X Y)).length,
      s.mem (2*i.val) = ((bucketOutput x (trueRank X Y)).get i).1.val ∧
      s.mem (2*i.val+1) = ((bucketOutput x (trueRank X Y)).get i).2.val) :
    sortedOutput X Y s := by
  let l := bucketOutput x (trueRank X Y)
  have len : l.length = n^2 := bucketOutput_length (trueRank_inj X Y) x
  let order : Fin (n^2) ≃ Cell n := (Fin.castOrderIso len.symm).toEquiv.trans
    ((bucketOutput_nodup (trueRank_inj X Y) x).getEquivOfForallMemList l
      (mem_bucketOutput x (trueRank X Y)))
  refine ⟨order,fun i => written (Fin.cast len.symm i),?_⟩
  intro i j hij
  rcases hij.eq_or_lt with eq|lt
  · exact le_of_eq (congrArg (fun k => X (order k).1 + Y (order k).2) eq)
  have h : trueRank X Y (order i) < trueRank X Y (order j) :=
    List.pairwise_iff_get.mp (bucketOutput_pairwise (trueRank_inj X Y) x)
      _ _ ((Fin.cast_lt_cast len.symm).mpr lt)
  rcases (trueRank_lt_iff X Y _ _).mp h with low|tie
  · exact low.le
  · exact tie.1.le

end XYSort
end

-- Solutions.DyadicSplit
section
namespace XYSort
open Finset
variable {j k l m x : ℕ}
/-- Intersecting dyadic intervals are nested, with the smaller exponent
determining the contained interval. -/
theorem dyadic_nested (h : j ≤ l) (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) :
    dyadicI j k ⊆ dyadicI l m := by
  have he (a : ℕ) : a * 2^l = (a * 2^(l-j)) * 2^j := by
    rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel h]
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hy
  rw [he] at hl' hr'
  have low : m * 2^(l-j) ≤ k := by
    by_contra! hk
    exact hr.not_ge ((Nat.mul_le_mul_right _ hk).trans hl')
  have high : k+1 ≤ (m+1) * 2^(l-j) := by
    by_contra! hk
    exact hr'.not_ge ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)).trans hl)
  intro y hy
  obtain ⟨h1,h2⟩ := mem_Ico.mp hy
  rw [dyadicI, mem_Ico, he m, he (m+1)]
  exact ⟨(Nat.mul_le_mul_right _ low).trans h1,h2.trans_le (Nat.mul_le_mul_right _ high)⟩

theorem dyadic_nested_or (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) :
    dyadicI j k ⊆ dyadicI l m ∨ dyadicI l m ⊆ dyadicI j k := by
  rcases le_total j l with h | h
  · exact Or.inl (dyadic_nested h hx hy)
  · exact Or.inr (dyadic_nested h hy hx)

end XYSort
end

-- Solutions.TriePieces
section
namespace XYSort.Trie
open Finset
def Starts (T : Pieces) (x : ℕ) := ∃ j k, (j,k) ∈ T ∧ k*2^j = x

def Ends (T : Pieces) (x : ℕ) := ∃ j k, (j,k) ∈ T ∧ (k+1)*2^j = x+1

/-- Pieces partitioning the depths of one path. -/
structure Partition (D : ℕ) (T : Pieces) : Prop where
  bounded : ∀ j k, (j,k) ∈ T → (k+1)*2^j ≤ D+1
  cover : ∀ x ≤ D, ∃ j k, (j,k) ∈ T ∧ x ∈ dyadicI j k
  unique : ∀ j k l m, (j,k) ∈ T → (l,m) ∈ T →
    ∀ x ∈ dyadicI j k, x ∈ dyadicI l m → (j,k) = (l,m)

variable {D j k l m x : ℕ} {T : Pieces}
theorem left_mem (j k : ℕ) : k*2^j ∈ dyadicI j k := by
  exact mem_Ico.mpr ⟨le_rfl,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)⟩

theorem mem_iff_div : x ∈ dyadicI j k ↔ x / 2^j = k := by
  constructor
  · intro h
    exact Nat.div_eq_of_lt_le (mem_Ico.mp h).1 (mem_Ico.mp h).2
  · rintro rfl
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)⟩

/-- If the start of any stored piece belongs to I, I's first depth is
also stored. A lookup failure there therefore rules out the whole of I. -/
theorem Partition.start_of_start (p : Partition D T) (hx : x ∈ dyadicI j k)
    (hs : Starts T x) : Starts T (k*2^j) := by
  obtain ⟨r,s,hr,rfl⟩ := hs
  have hu : k*2^j ≤ s*2^r := (mem_Ico.mp hx).1
  have hd := p.bounded r s hr
  have hlt := (mem_Ico.mp (left_mem r s)).2
  obtain ⟨l,m,hl,ha⟩ := p.cover _ (show k*2^j ≤ D by omega)
  refine ⟨l,m,hl,?_⟩
  apply le_antisymm (mem_Ico.mp ha).1
  rcases dyadic_nested_or ha (left_mem j k) with h|h
  · exact (mem_Ico.mp (h (left_mem l m))).1
  · have eq := p.unique l m r s hl hr _ (h hx) (left_mem r s)
    cases eq
    exact hu

/-- If a node ends inside I, a continuing path must start a fresh piece
at the depth just beyond I. A piece crossing the boundary would contain
the node's own depth, contradicting uniqueness. -/
theorem Partition.start_after_end (p : Partition D T) (hx : x ∈ dyadicI j k)
    (he : Ends T x) (hle : (k+1)*2^j ≤ D) : Starts T ((k+1)*2^j) := by
  obtain ⟨r,s,hr,hend⟩ := he
  obtain ⟨l,m,hl,hb⟩ := p.cover _ hle
  refine ⟨l,m,hl,?_⟩
  obtain ⟨low,high⟩ := mem_Ico.mp hb
  apply le_antisymm low
  by_contra! hlt
  have hy : m*2^l ∈ dyadicI j k ∨ k*2^j ∈ dyadicI l m := by
    simp only [dyadicI,mem_Ico]
    have := (mem_Ico.mp (left_mem j k)).2
    omega
  have nested : dyadicI l m ⊆ dyadicI j k ∨ dyadicI j k ⊆ dyadicI l m := by
    rcases hy with h|h
    · exact dyadic_nested_or (left_mem l m) h
    · exact dyadic_nested_or h (left_mem j k)
  rcases nested with h|h
  · exact lt_irrefl _ (mem_Ico.mp (h hb)).2
  · have hnode : x ∈ dyadicI r s := by
      have := (mem_Ico.mp (left_mem r s)).2
      rw [dyadicI,mem_Ico]
      omega
    have eq := p.unique l m r s hl hr _ (h hx) hnode
    cases eq
    have := (mem_Ico.mp hx).2
    omega

theorem candidates_card (D : ℕ) (depths : Finset ℕ) :
    (candidates D depths).card ≤ depths.card * (height D + 1) := by
  apply card_image_le.trans
  rw [card_product,card_range]

variable {depths : Finset ℕ}
theorem mem_candidates {a : ℕ} : a ∈ candidates D depths ↔
    ∃ x ∈ depths, ∃ j ≤ height D, ∃ k, x ∈ dyadicI j k ∧ k * 2^j = a := by
  constructor
  · intro h
    obtain ⟨⟨x,j⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    exact ⟨x,h1,j,Nat.le_of_lt_succ (mem_range.mp h2),_,mem_iff_div.mpr rfl,rfl⟩
  · rintro ⟨x,hx,j,hj,k,hk,rfl⟩
    refine mem_image.mpr ⟨(x,j),mem_product.mpr ⟨hx,mem_range.mpr (Nat.lt_succ_of_le hj)⟩,?_⟩
    exact congrArg (· * 2^j) (mem_iff_div.mp hk)

theorem height_bound (h : (k+1)*2^j ≤ D+1) : j ≤ height D := by
  have he : 2^j ≤ (k+1)*2^j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (he.trans (h.trans (Nat.le_pow_clog (by decide) _)))

/-- For every listed length t, Q contains the start of the unique piece
containing t. Its lower endpoint has depth at least t. -/
theorem Partition.candidate (p : Partition D T) (ht : x ∈ depths) (hd : x ≤ D) :
    ∃ j k, (j,k) ∈ T ∧ x ∈ dyadicI j k ∧ k*2^j ∈ candidates D depths := by
  obtain ⟨j,k,hjk,hx⟩ := p.cover _ hd
  exact ⟨j,k,hjk,hx,mem_candidates.mpr
    ⟨x,ht,j,height_bound (p.bounded j k hjk),k,hx,rfl⟩⟩

end XYSort.Trie
end

-- Solutions.TrieEdges
section
namespace XYSort.Trie
open Finset
variable {lo hi x j k l m : ℕ}
theorem edge_cover (ha : lo ≤ x) (hb : x ≤ hi) :
    ∃ j k, (j,k) ∈ edge lo hi ∧ x ∈ dyadicI j k := by
  refine ⟨largest lo hi x, x / 2^(largest lo hi x),?_,mem_iff_div.mpr rfl⟩
  exact mem_image.mpr ⟨x,mem_Icc.mpr ⟨ha,hb⟩,rfl⟩

theorem edge_bounds (hp : (j,k) ∈ edge lo hi) :
    lo ≤ k*2^j ∧ (k+1)*2^j ≤ hi+1 := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  have h0 : Fits lo hi x 0 := by simp [Fits,hl,hr]
  exact Nat.findGreatest_spec (Nat.zero_le (height hi)) h0

/-- A strictly larger dyadic interval containing this piece cannot fit. -/
theorem edge_maximal (hp : (j,k) ∈ edge lo hi)
    (sub : dyadicI j k ⊆ dyadicI l m)
    (hl : lo ≤ m*2^l) (hr : (m+1)*2^l ≤ hi+1) : l ≤ j := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hm := mem_iff_div.mp (sub (mem_iff_div.mpr (rfl : x / 2^(largest lo hi x) = _)))
  have hf : Fits lo hi x l := by unfold Fits; rw [hm]; exact ⟨hl,hr⟩
  exact Nat.le_findGreatest (height_bound hr) hf

theorem edge_unique (hp : (j,k) ∈ edge lo hi) (hq : (l,m) ∈ edge lo hi)
    (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) : (j,k) = (l,m) := by
  have eq : j = l := by
    rcases le_total j l with h|h
    · exact le_antisymm h (edge_maximal hp (dyadic_nested h hx hy)
        (edge_bounds hq).1 (edge_bounds hq).2)
    · exact le_antisymm (edge_maximal hq (dyadic_nested h hy hx)
        (edge_bounds hp).1 (edge_bounds hp).2) h
  subst l
  exact Prod.ext rfl ((mem_iff_div.mp hx).symm.trans (mem_iff_div.mp hy))

/-- Either the parent sticks out to the left, or it sticks out to the right.
This forces the corresponding extremal block number at the given height. -/
theorem edge_extreme (hp : (j,k) ∈ edge lo hi) :
    k = (lo-1) / 2^j + 1 ∨ k = (hi+1) / 2^j - 1 := by
  obtain ⟨hl,hr⟩ := edge_bounds hp
  have hk := Nat.mod_add_div k 2
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · have hleft : (k/2)*2^(j+1) = k*2^j := by
      rw [show k/2 * 2^(j+1) = (2*(k/2)) * 2^j by ring, show 2*(k/2) = k by omega]
    have hright : (k/2+1)*2^(j+1) = (k+2)*2^j := by
      rw [show (k/2+1)*2^(j+1) = (2*(k/2)+2) * 2^j by ring,show 2*(k/2)+2 = k+2 by omega]
    have he : hi+1 < (k+2)*2^j := by
      by_contra! hfit
      have sub : dyadicI j k ⊆ dyadicI (j+1) (k/2) := by
        intro y hy
        rw [dyadicI,mem_Ico,hleft,hright]
        exact ⟨(mem_Ico.mp hy).1,lt_of_lt_of_le (mem_Ico.mp hy).2
          (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      exact (Nat.lt_succ_self j).not_ge (edge_maximal hp sub (hl.trans_eq hleft.symm)
        (hright.trans_le hfit))
    right
    rw [Nat.div_eq_of_lt_le hr he,Nat.add_sub_cancel]
  · have hodd : 0 < k := by omega
    have hleft : (k/2)*2^(j+1) = (k-1)*2^j := by
      rw [show k/2 * 2^(j+1) = (2*(k/2)) * 2^j by ring, show 2*(k/2) = k-1 by omega]
    have hright : (k/2+1)*2^(j+1) = (k+1)*2^j := by
      rw [show (k/2+1)*2^(j+1) = (2*(k/2)+2) * 2^j by ring,show 2*(k/2)+2 = k+1 by omega]
    have he : (k-1)*2^j < lo := by
      by_contra! hfit
      have sub : dyadicI j k ⊆ dyadicI (j+1) (k/2) := by
        intro y hy
        rw [dyadicI,mem_Ico,hleft,hright]
        exact ⟨(Nat.mul_le_mul_right _ (Nat.sub_le k 1)).trans (mem_Ico.mp hy).1,
          (mem_Ico.mp hy).2⟩
      exact (Nat.lt_succ_self j).not_ge (edge_maximal hp sub (hfit.trans_eq hleft.symm)
        (hright.trans_le hr))
    left
    have heq : (lo-1) / 2^j = k-1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.sub_add_cancel hodd]
        omega
    omega

theorem edge_card (lo hi : ℕ) : (edge lo hi).card ≤ 2 * (height hi + 1) := by
  let J := range (height hi + 1)
  let L := J.image (fun j => (j,(lo-1) / 2^j + 1))
  let R := J.image (fun j => (j,(hi+1) / 2^j - 1))
  have sub : edge lo hi ⊆ L ∪ R := by
    rintro ⟨j,k⟩ hp
    have hj : j ∈ J := mem_range.mpr (Nat.lt_succ_of_le (height_bound (edge_bounds hp).2))
    rcases edge_extreme hp with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨j,hj,Prod.ext rfl e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j,hj,Prod.ext rfl e.symm⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [two_mul,← card_range (height hi+1)]
  exact Nat.add_le_add card_image_le card_image_le

end XYSort.Trie
end

-- Solutions.PrefixCandidates
section
namespace XYSort
open Finset
open scoped Classical
variable {V : Type*} {S : Finset V} {a : V → ℕ} {D t x y : ℕ}
theorem prefixCandidates_subset (S : Finset V) (a : V → ℕ) (D t x : ℕ) :
    prefixCandidates S a D t x ⊆ S := by
  intro i hi
  simp only [prefixCandidates, firstBy, lastBy, prefixRange, mem_union, mem_filter] at hi
  rcases hi with ((h|h)|(h|h)) <;> exact h.1.1

theorem prefixCandidates_card (ha : Set.InjOn a ↑S) (D t x : ℕ) :
    (prefixCandidates S a D t x).card ≤ 4 := by
  have h₁ (T : Finset V) (h : T ⊆ S) : (firstBy T a).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    exact ha (h hi) (h hj) (le_antisymm (hm j hj) (hn i hi))
  have h₂ (T : Finset V) (h : T ⊆ S) : (lastBy T a).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    obtain ⟨hj,hn⟩ := mem_filter.mp hj
    exact ha (h hi) (h hj) (le_antisymm (hn i hi) (hm j hj))
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (h₁ _ (filter_subset _ _)) (h₂ _ (filter_subset _ _))))
    ((card_union_le _ _).trans (Nat.add_le_add (h₂ _ (filter_subset _ _)) (h₁ _ (filter_subset _ _)))))

/-- Every sample entry strictly between the two keys has their common prefix. -/
theorem between_lcp {z : ℕ} (hx : x < 2^D) (hy : y < 2^D)
    (h : (x < z ∧ z < y) ∨ (y < z ∧ z < x)) :
    prefixBits D (lcp D x y) z = prefixBits D (lcp D x y) x := by
  have eq := lcp_eq hx hy
  have mono := prefixBits_mono D (lcp D x y)
  rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact le_antisymm ((mono hr.le).trans_eq eq.symm) (mono hl.le)
  · exact le_antisymm (mono hr.le) (eq.trans_le (mono hl.le))

theorem sample_lcp (hx : x < 2^D) (hy : y < 2^D)
    (h : ∃ i ∈ S, (x < a i ∧ a i < y) ∨ (y < a i ∧ a i < x)) :
    (prefixRange S a D (lcp D x y) x).Nonempty := by
  obtain ⟨i,hi,hm⟩ := h
  exact ⟨i,mem_filter.mpr ⟨hi,between_lcp hx hy hm⟩⟩

/-- The search depends only on x and the queried depth. The unknown other
endpoint y can lie on either side. Any depth past the longest common prefix
suffices, whether or not the range at that depth is empty. -/
theorem prefixCandidates_hit
    (h : ∃ i ∈ S, (x < a i ∧ a i < y) ∨ (y < a i ∧ a i < x))
    (ht : lcp D x y < t) (hD : t ≤ D) :
    ∃ i ∈ prefixCandidates S a D t x, (x < a i ∧ a i < y) ∨ (y < a i ∧ a i < x) := by
  have mono := prefixBits_mono D t
  have hne : prefixBits D t x ≠ prefixBits D t y := fun e => ht.not_ge (le_lcp hD e)
  obtain ⟨i,hi,hm⟩ := h
  rcases hm with ⟨hxi,hiy⟩|⟨hyi,hix⟩
  · rcases (mono hxi.le).eq_or_lt with he|he
    · have hmatch : i ∈ prefixRange S a D t x := mem_filter.mpr ⟨hi,he.symm⟩
      obtain ⟨j,hj,hmax⟩ := exists_max_image _ a ⟨i,hmatch⟩
      refine ⟨j,mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,hmax⟩)),
        Or.inl ⟨hxi.trans_le (hmax i hmatch),?_⟩⟩
      exact lt_of_not_ge fun hyj => hne
        (le_antisymm (mono (hxi.trans hiy).le) ((mono hyj).trans_eq (mem_filter.mp hj).2))
    · have hr : i ∈ S.filter (fun j => prefixBits D t x < prefixBits D t (a j)) :=
        mem_filter.mpr ⟨hi,he⟩
      obtain ⟨j,hj,hmin⟩ := exists_min_image _ a ⟨i,hr⟩
      exact ⟨j,mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hj,hmin⟩)),
        Or.inl ⟨lt_of_not_ge fun le => (mem_filter.mp hj).2.not_ge (mono le),
          (hmin i hr).trans_lt hiy⟩⟩
  · rcases (mono hix.le).eq_or_lt with he|he
    · have hmatch : i ∈ prefixRange S a D t x := mem_filter.mpr ⟨hi,he⟩
      obtain ⟨j,hj,hmin⟩ := exists_min_image _ a ⟨i,hmatch⟩
      refine ⟨j,mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hj,hmin⟩)),
        Or.inr ⟨?_,(hmin i hmatch).trans_lt hix⟩⟩
      exact lt_of_not_ge fun hjy => hne
        (le_antisymm ((mem_filter.mp hj).2.symm.trans_le (mono hjy)) (mono (hyi.trans hix).le))
    · have hl : i ∈ S.filter (fun j => prefixBits D t (a j) < prefixBits D t x) :=
        mem_filter.mpr ⟨hi,he⟩
      obtain ⟨j,hj,hmax⟩ := exists_max_image _ a ⟨i,hl⟩
      exact ⟨j,mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hj,hmax⟩)),
        Or.inr ⟨hyi.trans_le (hmax i hl),
          lt_of_not_ge fun le => (mem_filter.mp hj).2.not_ge (mono le)⟩⟩

end XYSort
end

-- Solutions.Depths
section
namespace XYSort
open Finset
theorem depths_card (D : ℕ) (H : Finset ℕ) : (depths D H).card ≤ 3*H.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => 3) (fun _ _ => card_le_three)).trans
  simp [mul_comm]

end XYSort
end

-- Solutions.TriePaths
section
namespace XYSort.Trie
open Finset
variable {x j k : ℕ}
/-- Every matched node at least as deep as the desired start is deep
enough, since a node cannot end in the interior of this piece. -/
theorem Partition.end_after_start {D y : ℕ} {T : Pieces} (p : Partition D T)
    (hp : (j,k) ∈ T) (hx : x ∈ dyadicI j k)
    (he : Ends T y) (hy : k*2^j ≤ y) : x ≤ y := by
  by_contra! hlt
  obtain ⟨r,s,hr,hend⟩ := he
  have hyn : y ∈ dyadicI r s := by
    have := (mem_Ico.mp (left_mem r s)).2
    rw [dyadicI,mem_Ico]
    omega
  have hm := (mem_Ico.mp hx).2
  have eq := p.unique j k r s hp hr y (mem_Ico.mpr ⟨hy,hlt.trans hm⟩) hyn
  cases eq
  omega

/-- Three depths are generated per possible scale, each with one left
endpoint per tree height. -/
theorem scale_candidates_card (D : ℕ) (H : Finset ℕ) :
    (candidates D (depths D H)).card ≤ 3 * H.card * (height D + 1) :=
  (candidates_card _ _).trans (Nat.mul_le_mul_right _ (depths_card D H))

end XYSort.Trie
end

-- Solutions.TrieShrink
section
namespace XYSort
open Finset
variable {j k : ℕ}
/-- On a miss discard the whole interval. On a match extending beyond
its end retain only later candidates. Otherwise keep the interval itself. -/
theorem dyadic_shrink {Q : Finset ℕ}
    (hl : Q.card ≤ 3*(Q ∩ dyadicI j k).card)
    (hu : 3*(Q ∩ dyadicI j k).card ≤ 2*Q.card) :
    3*(Q \ dyadicI j k).card ≤ 2*Q.card ∧
    3*(Q.filter fun x => (k+1)*2^j ≤ x).card ≤ 2*Q.card ∧
    3*(Q ∩ dyadicI j k).card ≤ 2*Q.card := by
  have hmiss : 3*(Q \ dyadicI j k).card ≤ 2*Q.card := by
    have := card_sdiff_add_card_inter Q (dyadicI j k)
    omega
  refine ⟨hmiss,(Nat.mul_le_mul_left _ (card_le_card ?_)).trans hmiss,hu⟩
  intro x hx
  obtain ⟨hx,hle⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨hx,fun he => (mem_Ico.mp he).2.not_ge hle⟩

/-- Two successive reductions by a factor of 2/3 more than halve the count.
The reduction hypothesis is needed only before the first singleton or empty set. -/
theorem dyadic_iterations (m : ℕ → ℕ)
    (hstep : ∀ t < 2*Nat.clog 2 (m 0), 1 < m t → 3*m (t+1) ≤ 2*m t) :
    ∃ t ≤ 2*Nat.clog 2 (m 0), m t ≤ 1 := by
  let b := Nat.clog 2 (m 0)
  by_contra! bad
  have halve (t : ℕ) (ht : t < b) : 2 * m (2*(t+1)) ≤ m (2*t) := by
    have h1 : 2*t < 2*b := by omega
    have h2 : 2*t+1 < 2*b := by omega
    have s1 := hstep _ h1 (bad _ h1.le)
    have s2 := hstep _ h2 (bad _ h2.le)
    rw [show 2*(t+1) = 2*t+1+1 by omega]
    omega
  have bound (t : ℕ) (ht : t ≤ b) : 2^t * m (2*t) ≤ m 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (halve t ht)).trans (ih (Nat.le_of_succ_le ht))
  have hi : 2^b * m (2*b) ≤ 2^b * 1 := by
    rw [mul_one]
    exact (bound b le_rfl).trans (Nat.le_pow_clog (by decide) _)
  exact (bad (2*b) le_rfl).not_ge (Nat.le_of_mul_le_mul_left hi (Nat.pow_pos (by decide)))

end XYSort
end

-- Solutions.TrieSearch
section
namespace XYSort.Trie
open Finset
/-- Properties used by the search control. A successful answer names the
depth at the end of the edge, not necessarily the queried depth. -/
structure LookupLaws (f : ℕ → Option ℕ) : Prop where
  above : ∀ x y, f x = some y → x ≤ y
  covers : ∀ u y v z, f u = some y → f v = some z → v ≤ y → z ≤ y
  start : ∀ j k x y, x ∈ dyadicI j k → f x = some y → ∃ z, f (k*2^j) = some z
  after : ∀ j k x y z, f (k*2^j) = some y → y < (k+1)*2^j →
    (k+1)*2^j ≤ x → f x = some z → ∃ w, f ((k+1)*2^j) = some w

theorem balanced (Q : Finset ℕ) (hq : 1 < Q.card) :
    let m := (Q ∩ dyadicI (splitLevel Q hq) (splitIndex Q hq)).card
    Q.card ≤ 3*m ∧ 3*m ≤ 2*Q.card :=
  (mem_filter.mp ((anchors Q (splitLevel Q hq)).min'_mem (splitLevel_ok Q hq))).2

variable {f : ℕ → Option ℕ}
private def Actual (f : ℕ → Option ℕ) (y : ℕ) : Prop :=
  y = 0 ∨ ∃ x, f x = some y

private structure Progress (f : ℕ → Option ℕ) (Q : Finset ℕ) (s : SearchState) : Prop where
  cost : s.cost ≤ 2
  shrink : 1 < Q.card → 3*s.remaining.card ≤ 2*Q.card
  finish : Q.card ≤ 1 → s.remaining = ∅
  actual : Actual f s.depth
  preserve : ∀ x ∈ Q, ∀ y, f x = some y → x ∈ s.remaining ∨ y ≤ s.depth

/-- If the returned depth reaches the end of the interval, every key
discarded by jumping to the right is already covered. -/
private theorem jump (hf : LookupLaws f) (Q : Finset ℕ) {stop y key c : ℕ}
    (hq : 1 < Q.card) (hc : c ≤ 2)
    (hshrink : 3*(Q.filter (stop ≤ ·)).card ≤ 2*Q.card)
    (hy : f key = some y) (hstop : stop ≤ y) :
    Progress f Q ⟨Q.filter (stop ≤ ·),y,c⟩ := by
  refine ⟨hc,fun _ => hshrink,fun h => (hq.not_ge h).elim,Or.inr ⟨key,hy⟩,?_⟩
  intro x hx z hz
  rcases le_total stop x with h|h
  · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
  · exact Or.inr (hf.covers _ _ _ _ hy hz (h.trans hstop))

private theorem interval_progress (hf : LookupLaws f) (Q : Finset ℕ) (hq : 1 < Q.card)
    {j k : ℕ} (lo : Q.card ≤ 3*(Q ∩ dyadicI j k).card)
    (up : 3*(Q ∩ dyadicI j k).card ≤ 2*Q.card) :
    Progress f Q ((intervalProbe Q j k).run f) := by
  obtain ⟨hmiss,hlater,hinside⟩ := dyadic_shrink lo up
  unfold intervalProbe
  cases hleft : f (k*2^j) with
  | none =>
    simp only [Probe.run,hleft]
    refine ⟨by simp,fun _ => hmiss,fun h => (hq.not_ge h).elim,Or.inl rfl,?_⟩
    intro x hx y hy
    refine Or.inl (mem_sdiff.mpr ⟨hx,?_⟩)
    intro hi
    obtain ⟨z,hz⟩ := hf.start _ _ _ _ hi hy
    rw [hleft] at hz
    contradiction
  | some y =>
    simp only [Probe.run,hleft]
    by_cases reach : (k+1)*2^j ≤ y
    · simp only [if_pos reach,Probe.run]
      exact jump hf Q hq (by decide) hlater hleft reach
    simp only [if_neg reach,Probe.run]
    cases hright : f ((k+1)*2^j) with
    | some z =>
      simp only [Probe.run]
      exact jump hf Q hq (by decide) hlater hright (hf.above _ _ hright)
    | none =>
      simp only [Probe.run]
      refine ⟨by simp,fun _ => hinside,fun h => (hq.not_ge h).elim,
        Or.inr ⟨_,hleft⟩,?_⟩
      intro x hx z hz
      rcases le_total (k*2^j) x with h|h
      · refine Or.inl (mem_inter.mpr ⟨hx,mem_Ico.mpr ⟨h,?_⟩⟩)
        by_contra! hlate
        obtain ⟨w,hw⟩ := hf.after _ _ _ _ _ hleft (lt_of_not_ge reach) hlate hz
        rw [hright] at hw
        contradiction
      · exact Or.inr (hf.covers _ _ _ _ hleft hz (h.trans (hf.above _ _ hleft)))

private theorem probe_progress (hf : LookupLaws f) (Q : Finset ℕ) :
    Progress f Q ((probe Q).run f) := by
  unfold probe
  split
  next hq => exact interval_progress hf Q hq (balanced Q hq).1 (balanced Q hq).2
  next hq =>
    split
    next hn =>
      simp only [Probe.run]
      refine ⟨by simp,fun h => (hq h).elim,fun _ => rfl,?_,?_⟩
      · cases hs : f (Q.min' hn) with
        | none => exact Or.inl rfl
        | some y => exact Or.inr ⟨_,hs⟩
      · intro x hx y hy
        have he := card_le_one.mp (le_of_not_gt hq) _ (Q.min'_mem hn) _ hx
        right
        simp [he,hy]
    next hn =>
      refine ⟨by simp [Probe.run],fun h => (hq h).elim,fun _ => rfl,Or.inl rfl,?_⟩
      intro x hx
      exact (hn ⟨x,hx⟩).elim

private structure Invariant (f : ℕ → Option ℕ) (Q : Finset ℕ) (t : ℕ) (s : SearchState) : Prop where
  cost : s.cost ≤ 2*t
  actual : Actual f s.depth
  preserve : ∀ x ∈ Q, ∀ y, f x = some y → x ∈ s.remaining ∨ y ≤ s.depth

private theorem invariant (hf : LookupLaws f) (Q : Finset ℕ) (t : ℕ) :
    Invariant f Q t (rounds f Q t) := by
  induction t with
  | zero => exact ⟨le_rfl,Or.inl rfl,fun _ hx _ _ => Or.inl hx⟩
  | succ t ih =>
    let s := rounds f Q t
    let u := (probe s.remaining).run f
    have hu : Progress f s.remaining u := probe_progress hf _
    rw [rounds]
    refine ⟨?_,?_,?_⟩
    · rw [Nat.mul_succ]
      exact Nat.add_le_add ih.cost hu.cost
    · change Actual f (max s.depth u.depth)
      rcases max_choice s.depth u.depth with h|h
      · rw [h]; exact ih.actual
      · rw [h]; exact hu.actual
    · intro x hx y hy
      rcases ih.preserve _ hx _ hy with hrem|hle
      · exact (hu.preserve _ hrem _ hy).imp_right (fun he => he.trans (le_max_right _ _))
      · exact Or.inr (hle.trans (le_max_left _ _))

private theorem finish (hf : LookupLaws f) (Q : Finset ℕ) :
    (rounds f Q (2*Nat.clog 2 Q.card+1)).remaining = ∅ := by
  let m := fun i => (rounds f Q i).remaining.card
  have hstep (t : ℕ) : 1 < m t → 3*m (t+1) ≤ 2*m t := by
    intro ht
    exact (probe_progress hf (rounds f Q t).remaining).shrink ht
  obtain ⟨t,ht,hle⟩ := dyadic_iterations m (fun t _ => hstep t)
  have stable (i : ℕ) (hi : t ≤ i) : m i ≤ 1 := by
    induction i,hi using Nat.le_induction with
    | base => exact hle
    | succ i _ ih =>
      have hz : (rounds f Q (i+1)).remaining = ∅ :=
        (probe_progress hf (rounds f Q i).remaining).finish ih
      exact (card_eq_zero.mpr hz).le.trans (Nat.zero_le 1)
  exact (probe_progress hf (rounds f Q (2*Nat.clog 2 Q.card)).remaining).finish (stable _ ht)

/-- Every success at a candidate is covered by the actual match returned by
the search, with zero as the initial root depth. -/
theorem search_correct (hf : LookupLaws f) (Q : Finset ℕ) :
    (search f Q).2 ≤ 2*(2*Nat.clog 2 Q.card+1) ∧
    ((search f Q).1 = 0 ∨ ∃ x, f x = some (search f Q).1) ∧
    ∀ x ∈ Q, ∀ y, f x = some y → y ≤ (search f Q).1 := by
  have h := invariant hf Q (2*Nat.clog 2 Q.card+1)
  refine ⟨h.cost,h.actual,?_⟩
  intro x hx y hy
  exact (h.preserve x hx y hy).resolve_left (by rw [finish hf Q]; simp)

end XYSort.Trie
end

-- Solutions.TrieOracle
section
namespace XYSort.Trie
open Finset
open scoped Classical
noncomputable def lookup (S : Finset ℕ) (T : Pieces) (u t : ℕ) : Option ℕ :=
  let R := S.filter (t ≤ ·)
  if h : t ≤ u ∧ Starts T t ∧ R.Nonempty then some (R.min' h.2.2) else none

variable {D u t y : ℕ} {S : Finset ℕ} {T : Pieces}
theorem lookup_eq_some : lookup S T u t = some y ↔
    t ≤ u ∧ Starts T t ∧ y ∈ S ∧ t ≤ y ∧ ∀ z ∈ S, t ≤ z → y ≤ z := by
  unfold lookup
  dsimp only
  split
  · rename_i h
    rw [Option.some.injEq,min'_eq_iff]
    simp only [mem_filter,h.1,h.2.1,true_and,and_assoc, and_imp]
  · rename_i h
    refine ⟨(fun eq => nomatch eq),?_⟩
    rintro ⟨ht,hs,hy,le,_⟩
    exact (h ⟨ht,hs,y,mem_filter.mpr ⟨hy,le⟩⟩).elim

theorem lookup_spec (hd : D ∈ S) (he : ∀ z ∈ S, Ends T z) (hu : u ≤ D) :
    ∀ t ≤ u, Starts T t → ∃ y, lookup S T u t = some y ∧ Ends T y ∧ t ≤ y := by
  intro t ht hs
  let R := S.filter (t ≤ ·)
  have hR : R.Nonempty := ⟨D,mem_filter.mpr ⟨hd,ht.trans hu⟩⟩
  obtain ⟨hmem,hle⟩ := mem_filter.mp (R.min'_mem hR)
  exact ⟨R.min' hR,lookup_eq_some.mpr ⟨ht,hs,hmem,hle,fun z hz hz' =>
    R.min'_le z (mem_filter.mpr ⟨hz,hz'⟩)⟩,he _ hmem,hle⟩

/-- Both non-monotone search rules follow from dyadic partitioning. -/
theorem lookup_laws (p : Partition D T) (hd : D ∈ S) (he : ∀ z ∈ S, Ends T z)
    (hu : u ≤ D) : LookupLaws (lookup S T u) where
  above := fun _ _ h => (lookup_eq_some.mp h).2.2.2.1
  covers := fun _ _ _ _ hy hz le =>
    (lookup_eq_some.mp hz).2.2.2.2 _ (lookup_eq_some.mp hy).2.2.1 le
  start := by
    intro j k x y hx h
    obtain ⟨hxu,hs,_⟩ := lookup_eq_some.mp h
    obtain ⟨z,hz,_⟩ := lookup_spec hd he hu _ ((mem_Ico.mp hx).1.trans hxu)
      (p.start_of_start hx hs)
    exact ⟨z,hz⟩
  after := by
    intro j k x y z ha hy hx hz
    obtain ⟨_,_,hyS,hlo,_⟩ := lookup_eq_some.mp ha
    have bound := hx.trans (lookup_eq_some.mp hz).1
    have start := p.start_after_end (j := j) (k := k) (mem_Ico.mpr ⟨hlo,hy⟩)
      (he y hyS) (bound.trans hu)
    obtain ⟨w,hw,_⟩ := lookup_spec hd he hu _ bound start
    exact ⟨w,hw⟩

end XYSort.Trie
end

-- Solutions.TrieNodes
section
namespace XYSort.Trie
open Finset
/-- Node identifiers are pairs of the depth and the prefix at that depth. -/
def nodeKeys (S : Finset ℕ) (D : ℕ) :=
  S.biUnion fun y => (nodes S D y).image (fun t => (t,prefixBits D t y))

theorem lcp_self (D x : ℕ) : lcp D x x = D :=
  le_antisymm (lcp_le _ _ _) (le_lcp le_rfl rfl)

theorem lcp_symm (D x y : ℕ) : lcp D x y = lcp D y x := by
  simp only [lcp,eq_comm]

variable {D x y z : ℕ} {S : Finset ℕ}
theorem lcp_chain_le (hx : x < 2^D) (hy : y < 2^D) (hz : z < 2^D) :
    min (lcp D x y) (lcp D y z) ≤ lcp D x z := by
  apply le_lcp ((min_le_left _ _).trans (lcp_le _ _ _))
  exact (prefixBits_shorten (min_le_left _ _) (lcp_le _ _ _) (lcp_eq hx hy)).trans
    (prefixBits_shorten (min_le_right _ _) (lcp_le _ _ _) (lcp_eq hy hz))

/-- Replacing x by a closer key preserves the first mismatch with y. -/
theorem lcp_of_lt (hx : x < 2^D) (hy : y < 2^D) (hz : z < 2^D)
    (h : lcp D x y < lcp D x z) : lcp D z y = lcp D x y := by
  have lo := lcp_chain_le hz hx hy
  rw [lcp_symm D z x] at lo
  have hi := lcp_chain_le hx hz hy
  omega

theorem nodeKey_mem {t : ℕ} (hy : y ∈ S) (ht : t ∈ nodes S D y) :
    (t,prefixBits D t y) ∈ nodeKeys S D :=
  mem_biUnion.mpr ⟨y,hy,mem_image_of_mem _ ht⟩

/-- When inserting x, choose an old leaf z maximizing its common prefix
with x. The only possible new keys are x itself and that prefix. Every
shallower branching point of x was already a branching point of z. -/
theorem nodeKeys_insert (small : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) (hz : z ∈ S)
    (best : ∀ y ∈ S, lcp D x y ≤ lcp D x z) :
    nodeKeys (insert x S) D ⊆ insert (D,prefixBits D D x)
      (insert (lcp D x z,prefixBits D (lcp D x z) x) (nodeKeys S D)) := by
  let out := insert (D,prefixBits D D x)
      (insert (lcp D x z,prefixBits D (lcp D x z) x) (nodeKeys S D))
  have old {y t : ℕ} (hy : y ∈ S) (ht : t ∈ nodes S D y) :
      (t,prefixBits D t y) ∈ out :=
    mem_insert_of_mem (mem_insert_of_mem (nodeKey_mem hy ht))
  have common (y : ℕ) (hy : y ∈ S) :
      (lcp D x y,prefixBits D (lcp D x y) x) ∈ out := by
    rcases (best y hy).eq_or_lt with eq|lt
    · rw [eq]
      exact mem_insert_of_mem (mem_insert_self _ _)
    · rw [lcp_eq hx (small y hy)]
      apply old hy
      have he : lcp D y z = lcp D x y :=
        (lcp_symm D y z).trans (lcp_of_lt hx (small _ hy) (small _ hz) lt)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨z,hz,he⟩))
  intro key hk
  obtain ⟨y,hy,hk⟩ := mem_biUnion.mp hk
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
  change (t,prefixBits D t y) ∈ out
  rcases mem_insert.mp hy with eq|hy
  · subst y
    simp only [nodes,mem_insert,mem_image] at ht
    rcases ht with rfl|rfl|⟨u,rfl|hu,rfl⟩
    · have eq : prefixBits D 0 x = prefixBits D 0 z := by
        simp [prefixBits,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt (small _ hz)]
      rw [eq]
      exact old hz (mem_insert_self _ _)
    · exact mem_insert_self _ _
    · rw [lcp_self]
      exact mem_insert_self _ _
    · exact common _ hu
  · have ht' : t = lcp D y x ∨ t ∈ nodes S D y := by
      simp only [nodes,image_insert,mem_insert] at ht ⊢
      exact ht.elim (fun h => .inr (.inl h)) fun h =>
        h.elim (fun h => .inr (.inr (.inl h))) fun h => h.imp_right fun h => .inr (.inr h)
    rcases ht' with rfl|ht'
    · rw [lcp_symm D y x,← lcp_eq hx (small _ hy)]
      exact common _ hy
    · exact old hy ht'

/-- The compressed trie has at most two keys per sampled integer, plus
the root. A singleton contributes just its root and its leaf. -/
theorem nodeKeys_card (S : Finset ℕ) (D : ℕ) (small : ∀ y ∈ S, y < 2^D) :
    (nodeKeys S D).card ≤ 2*S.card+1 := by
  induction S using Finset.induction_on with
  | empty => simp [nodeKeys]
  | @insert x S hx ih =>
    have sm : ∀ y ∈ S, y < 2^D := fun y hy => small y (mem_insert_of_mem hy)
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp only [nodeKeys,insert_empty_eq, singleton_biUnion, nodes, image_singleton,
        lcp_self, card_singleton]
      exact card_image_le.trans ((card_insert_le _ _).trans (by simp))
    obtain ⟨z,hz,best⟩ := S.exists_max_image (lcp D x) ne
    have le := card_le_card (nodeKeys_insert sm (small x (mem_insert_self _ _)) hz best)
    have h₁ := le.trans (card_insert_le _ _)
    have h₂ := h₁.trans (Nat.add_le_add_right (card_insert_le _ _) _)
    have prev := ih sm
    rw [card_insert_of_notMem hx]
    omega

end XYSort.Trie
end

-- Solutions.TrieCanonical
section
namespace XYSort.Trie
open Finset
def path (S : Finset ℕ) : Pieces := S.biUnion fun y => edge (low S y) y

variable {S : Finset ℕ} {D t y z j k : ℕ}
theorem low_le (S : Finset ℕ) (y : ℕ) : low S y ≤ y := by
  by_cases hz : y = 0
  · simp [low,hz]
  rw [low,if_neg hz]
  exact (Finset.sup_lt_iff (show (⊥ : ℕ) < y from Nat.pos_of_ne_zero hz)).mpr
    (fun _ hx => (mem_filter.mp hx).2)

/-- All nodes before y are strictly shallower than its incoming edge. -/
theorem before_low (hz : z ∈ S) (hzy : z < y) : z < low S y := by
  rw [low,if_neg (by omega : y ≠ 0)]
  exact Nat.lt_succ_of_le (le_sup (f := id) (mem_filter.mpr ⟨hz,hzy⟩))

theorem low_le_iff (h0 : 0 ∈ S) :
    low S y ≤ t ↔ ∀ z ∈ S, t ≤ z → y ≤ z := by
  constructor
  · intro ht z hz htz
    exact le_of_not_gt fun hzy => (before_low hz hzy).not_ge (ht.trans htz)
  · intro hmin
    by_cases hy : y = 0
    · simp [low,hy]
    have ht : 0 < t := lt_of_not_ge (fun hz => hy (Nat.eq_zero_of_le_zero (hmin 0 h0 hz)))
    rw [low,if_neg hy]
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < t from ht)).mpr
    intro z hz
    obtain ⟨hs,hl⟩ := mem_filter.mp hz
    exact lt_of_not_ge (fun htz => hl.not_ge (hmin z hs htz))

/-- A piece belongs to the edge of the first node at or beyond each
of its depths, including its start. -/
theorem edge_owner (h0 : 0 ∈ S) (hp : (j,k) ∈ edge (low S y) y)
    (hx : t ∈ dyadicI j k) : t ≤ y ∧ ∀ z ∈ S, t ≤ z → y ≤ z := by
  obtain ⟨a,b⟩ := edge_bounds hp
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  exact ⟨Nat.le_of_lt_succ (hr.trans_le b),(low_le_iff h0).mp (a.trans hl)⟩

theorem starts_path (hy : y ∈ S) : Starts (edge (low S y) y) t → Starts (path S) t := by
  rintro ⟨j,k,hp,e⟩
  exact ⟨j,k,mem_biUnion.mpr ⟨y,hy,hp⟩,e⟩

theorem starts_edge_iff (h0 : 0 ∈ S) (hy : y ∈ S) (ht : t ≤ y)
    (hmin : ∀ z ∈ S, t ≤ z → y ≤ z) :
    Starts (edge (low S y) y) t ↔ Starts (path S) t := by
  refine ⟨starts_path hy,?_⟩
  rintro ⟨j,k,hp,rfl⟩
  obtain ⟨z,hz,he⟩ := mem_biUnion.mp hp
  obtain ⟨hl,hm⟩ := edge_owner h0 he (left_mem j k)
  have eq := le_antisymm (hmin z hz hl) (hm y hy ht)
  subst z
  exact ⟨j,k,he,rfl⟩

theorem path_ends (hy : y ∈ S) : Ends (path S) y := by
  obtain ⟨j,k,hp,hx⟩ := edge_cover (low_le S y) le_rfl
  exact ⟨j,k,mem_biUnion.mpr ⟨y,hy,hp⟩,le_antisymm (edge_bounds hp).2 (mem_Ico.mp hx).2⟩

theorem path_root (h0 : 0 ∈ S) : (0,0) ∈ path S := by
  obtain ⟨j,k,hp,hx⟩ := edge_cover (low_le S 0) le_rfl
  have hj := height_bound (edge_bounds hp).2
  have hk := mem_iff_div.mp hx
  simp [height] at hj hk
  subst j k
  exact mem_biUnion.mpr ⟨0,h0,hp⟩

theorem path_spec (S : Finset ℕ) (h0 : 0 ∈ S) (hd : D ∈ S) (hb : ∀ x ∈ S, x ≤ D) :
    Partition D (path S) ∧ (0,0) ∈ path S ∧ (∀ x ∈ S, Ends (path S) x) := by
  refine ⟨⟨?_,?_,?_⟩,path_root h0,fun _ h => path_ends h⟩
  · intro j k hp
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hp
    exact (edge_bounds he).2.trans (Nat.succ_le_succ (hb _ hy))
  · intro x hx
    let R := S.filter (x ≤ ·)
    have hR : R.Nonempty := ⟨D,mem_filter.mpr ⟨hd,hx⟩⟩
    obtain ⟨hy,hle⟩ := mem_filter.mp (R.min'_mem hR)
    have hlo : low S (R.min' hR) ≤ x := (low_le_iff h0).mpr
      (fun z hz hz' => R.min'_le z (mem_filter.mpr ⟨hz,hz'⟩))
    obtain ⟨j,k,hp,hx⟩ := edge_cover hlo hle
    exact ⟨j,k,mem_biUnion.mpr ⟨_,hy,hp⟩,hx⟩
  · intro j k l m hp hq x hx hx'
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hp
    obtain ⟨z,hz,hf⟩ := mem_biUnion.mp hq
    obtain ⟨a,b⟩ := edge_owner h0 he hx
    obtain ⟨c,d⟩ := edge_owner h0 hf hx'
    have eq := le_antisymm (b z hz c) (d y hy a)
    subst z
    exact edge_unique he hf hx hx'

end XYSort.Trie
end

-- Solutions.TrieDictionary
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
theorem read_eq {T : Finset Record} {k : ℕ × ℕ} (r : Option ℕ)
    (h : ∀ y, (k,y) ∈ T ↔ r = some y) : read T k = r := by
  unfold read
  dsimp only
  split
  next yes =>
    let R := T.filter (fun e => e.1 = k)
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp ((R.image Prod.snd).min'_mem (yes.image _))
    obtain ⟨he,hk⟩ := mem_filter.mp hp
    change a = k at hk
    subst a
    exact (congrArg some eq.symm).trans ((h b).mp he).symm
  next no =>
    cases r with
    | none => rfl
    | some y => exact (no ⟨(k,y),mem_filter.mpr ⟨(h y).mpr rfl,rfl⟩⟩).elim

theorem edge_mem {key : ℕ} {b : ℕ} :
    ((t,key),b) ∈ edgeRecords S D y r ↔
      b = r ∧ key = prefixBits D t y ∧ Starts (edge (low (nodes S D y) r) r) t := by
  constructor
  · intro h
    obtain ⟨⟨j,k⟩,hp,he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    exact ⟨rfl,rfl,j,k,hp,rfl⟩
  · rintro ⟨rfl,rfl,j,k,hp,rfl⟩
    exact mem_image.mpr ⟨(j,k),hp,rfl⟩

theorem mem_dictionary {key : ℕ} :
    ((t,key),r) ∈ dictionary S D ↔
    ∃ y ∈ S, r ∈ nodes S D y ∧ key = prefixBits D t y ∧
      Starts (edge (low (nodes S D y) r) r) t := by
  constructor
  · intro h
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp h
    obtain ⟨rfl,eq,hp⟩ := edge_mem.mp h
    exact ⟨y,hy,hs,eq,hp⟩
  · rintro ⟨y,hy,hr,eq,hp⟩
    exact mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨r,hr,edge_mem.mpr ⟨rfl,eq,hp⟩⟩⟩

theorem node_bound (h : r ∈ nodes S D y) : r ≤ D := by
  simp only [nodes,mem_insert,mem_image] at h
  rcases h with rfl|rfl|⟨x,_,rfl⟩
  · exact Nat.zero_le _
  · rfl
  · exact lcp_le _ _ _

theorem edge_least {N : Finset ℕ} (h : Starts (edge (low N r) r) t) :
    t ≤ r ∧ ∀ s ∈ N, t ≤ s → r ≤ s := by
  obtain ⟨j,k,hp,rfl⟩ := h
  obtain ⟨lo,hi⟩ := edge_bounds hp
  have := (mem_Ico.mp (left_mem j k)).2
  refine ⟨by omega,?_⟩
  intro s hs hts
  by_contra! lt
  rw [low,if_neg (by omega)] at lo
  have up : s ≤ (N.filter (· < r)).sup id := le_sup (f := id) (mem_filter.mpr ⟨hs,lt⟩)
  omega

end XYSort.Trie
end

-- Solutions.TrieConsistent
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D y z t r s : ℕ}
private theorem nodes_transfer (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) (hr : r ∈ nodes S D y) : r ∈ nodes S D z := by
  simp only [nodes,mem_insert,mem_image] at hr ⊢
  rcases h.eq_or_lt with h|h
  · exact .inr (.inr ⟨y,hy,(lcp_symm D z y).trans h.symm⟩)
  rcases hr with hr | hr | ⟨x,hx,rfl⟩
  · exact .inl hr
  · exact .inr (.inl hr)
  · exact .inr (.inr ⟨x,hx,lcp_of_lt (bound y hy) (bound x hx) (bound z hz) h⟩)

/-- The two paths have exactly the same retained nodes through their LCP. -/
theorem nodes_common (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) : r ∈ nodes S D y ↔ r ∈ nodes S D z :=
  ⟨nodes_transfer bound hy hz h, nodes_transfer bound hz hy (h.trans_eq (lcp_symm D y z))⟩

theorem low_common (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) : low (nodes S D y) r = low (nodes S D z) r := by
  have same : (nodes S D y).filter (· < r) = (nodes S D z).filter (· < r) := by
    ext i
    by_cases hi : i < r
    · simp only [mem_filter,hi,and_true,nodes_common bound hy hz (hi.le.trans h)]
    · simp [hi]
  rw [low,low,same]

end XYSort.Trie
end

-- Solutions.TrieRead
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
/-- All the lookups on x can be analyzed on a single path. The choice
of path is used only in the proof, and need not itself be computed. -/
theorem ask_eq (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D)
    (hz : z ∈ S) (best : ∀ y ∈ S, lcp D x y ≤ lcp D x z) :
    ask S D x = lookup (nodes S D z) (path (nodes S D z)) (lcp D x z) := by
  funext t
  apply read_eq
  intro r
  rw [mem_dictionary,lookup_eq_some]
  have h0 : 0 ∈ nodes S D z := by simp [nodes]
  constructor
  · rintro ⟨y,hy,hr,eq,hs⟩
    obtain ⟨le,first⟩ := edge_least hs
    have ht := le.trans (node_bound hr)
    have upper := (le_lcp ht eq).trans (best y hy)
    have he := eq.symm.trans (prefixBits_shorten upper (lcp_le _ _ _) (lcp_eq hx (bound _ hz)))
    have limit := first _ (show lcp D y z ∈ nodes S D y from mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz))) (le_lcp ht he)
    have mem := (nodes_common bound hy hz limit).mp hr
    have first' : ∀ i ∈ nodes S D z, t ≤ i → r ≤ i := by
      intro i hi hti
      rcases le_total i (lcp D y z) with h|h
      · exact first _ ((nodes_common bound hy hz h).mpr hi) hti
      · exact limit.trans h
    rw [low_common bound hy hz limit] at hs
    exact ⟨upper,starts_path mem hs,mem,le,first'⟩
  · rintro ⟨le,start,hr,htr,hmin⟩
    exact ⟨z,hz,hr,prefixBits_shorten le (lcp_le _ _ _) (lcp_eq hx (bound _ hz)),
      (starts_edge_iff h0 hr htr hmin).mpr start⟩

theorem ask_laws (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) : LookupLaws (ask S D x) := by
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    have empty (t : ℕ) : ask ∅ D x t = none := by simp [ask,read,dictionary]
    constructor <;> intros <;> simp_all only [reduceCtorEq]
  obtain ⟨z,hz,best⟩ := exists_max_image S (lcp D x) h
  rw [ask_eq bound hx hz best]
  have h0 : 0 ∈ nodes S D z := by simp [nodes]
  have hd : D ∈ nodes S D z := by simp [nodes]
  obtain ⟨p,_,he⟩ := path_spec _ h0 hd (fun _ h => node_bound h)
  exact lookup_laws p hd he (lcp_le _ _ _)

theorem seek_cost (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) (H : Finset ℕ) :
    (seek S D x H).2 ≤ 2*(2*Nat.clog 2 (candidates D (depths D H)).card+1) :=
  (search_correct (ask_laws bound hx) _).1

/-- In either the fully matched or the end-mismatch case the reached depth is
at least t. This includes the case where the answer points at a leaf. -/
theorem seek_deep (bound : ∀ y ∈ S, y < 2^D) (hx : x < 2^D) {H : Finset ℕ}
    (ht : t ∈ depths D H) (htD : t ≤ D) (matchAt : ∃ y ∈ S, prefixBits D t x = prefixBits D t y) :
    t ≤ (seek S D x H).1 := by
  obtain ⟨y,hy,eq⟩ := matchAt
  obtain ⟨z,hz,best⟩ := exists_max_image S (lcp D x) ⟨y,hy⟩
  have h0 : 0 ∈ nodes S D z := by simp [nodes]
  have hd : D ∈ nodes S D z := by simp [nodes]
  obtain ⟨p,_,he⟩ := path_spec _ h0 hd (fun _ h => node_bound h)
  have upper := (le_lcp htD eq).trans (best y hy)
  obtain ⟨j,k,hp,hmem,hc⟩ := p.candidate ht htD
  have hs : Starts (path (nodes S D z)) (k*2^j) := ⟨j,k,hp,rfl⟩
  obtain ⟨w,hw,hw',le⟩ := lookup_spec hd he (lcp_le D x z) _ ((mem_Ico.mp hmem).1.trans upper) hs
  unfold seek
  rw [ask_eq bound hx hz best]
  exact (p.end_after_start hp hmem hw' le).trans
    ((search_correct (lookup_laws p hd he (lcp_le _ _ _)) _).2.2 _ hc w hw)

end XYSort.Trie
end

-- Solutions.ListSearch
section
namespace XYSort
open Finset
variable {V : Type} [DecidableEq V] {D d : ℕ} {v : V → ℕ} {S : Finset V} {p q : V}
def inside (v : V → ℕ) (p i q : V) :=
  (v p < v i ∧ v i < v q) ∨ (v q < v i ∧ v i < v p)

omit [DecidableEq V] in
theorem oneSearch_hit (bound : ∀ i ∈ S, v i < 2^D) (hp : v p < 2^D) (hq : v q < 2^D) {H : Finset ℕ}
    (h : ∃ i ∈ S, inside v p i q) (hc : lcp D (v p) (v q) ∈ depths D H)
    (lt : lcp D (v p) (v q) < D) :
    ∃ i ∈ oneSearch S v D (v p) H, inside v p i q := by
  obtain ⟨i,hi⟩ := sample_lcp (a := v) (S := S) hp hq h
  have small : ∀ y ∈ S.image v, y < 2^D := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact bound _ hj
  have lo := Trie.seek_deep small hp hc lt.le
    ⟨v i,mem_image_of_mem _ (mem_filter.mp hi).1,(mem_filter.mp hi).2.symm⟩
  exact prefixCandidates_hit h (lt_min lt (Nat.lt_succ_of_le lo)) (min_le_left _ _)

theorem listSearch_size (hv : Function.Injective v) (S : Finset V) (d : ℕ) (x : V) (H : Finset ℕ) :
    listSearch S v d x H ⊆ S ∧ (listSearch S v d x H).card ≤ 8 := by
  have hs : Function.Injective (shifted (d+3) v) :=
    fun i j e => hv (Nat.add_right_cancel e)
  refine ⟨union_subset (prefixCandidates_subset _ _ _ _ _) (prefixCandidates_subset _ _ _ _ _),
    (card_union_le _ _).trans ?_⟩
  exact Nat.add_le_add (prefixCandidates_card hv.injOn _ _ _) (prefixCandidates_card hs.injOn _ _ _)

theorem listSearch_hit (bound : ∀ i ∈ S, v i < 2^d) (hp : v p < 2^d) (hq : v q < 2^d)
    (h : ∃ i ∈ S, inside v p i q) {H : Finset ℕ}
    (hh : Nat.log 2 ((v p:ℤ)-v q).natAbs ∈ H) :
    ∃ i ∈ listSearch S v d p H, inside v p i q := by
  let D := d+3
  let w := shifted D v
  let u := lcp D (v p) (v q)
  let z := lcp D (w p) (w q)
  let s := Nat.log 2 ((v p:ℤ)-v q).natAbs
  have ne : v p ≠ v q := by
    obtain ⟨i,_,hi⟩ := h
    unfold inside at hi
    omega
  have hit := scaleCandidates_hit hp hq ne
  change s ∈ (({D - max u z - 1,D - max u z - 2,D - max u z - 3} : Finset ℕ).filter
    fun k => k < d ∧ k < D - max u z) at hit
  obtain ⟨alts,_,strict⟩ := mem_filter.mp hit
  have member : max u z ∈ depths D H := by
    refine mem_biUnion.mpr ⟨s,hh,?_⟩
    simp only [mem_insert,mem_singleton] at alts ⊢
    omega
  have small : max u z < D := by omega
  rcases le_total z u with le|le
  · rw [max_eq_left le] at member small
    have hp' := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ D))
    have hq' := hq.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ D))
    obtain ⟨i,hi,good⟩ := oneSearch_hit
      (fun j hj => (bound j hj).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ D)))
      hp' hq' h member small
    exact ⟨i,mem_union_left _ hi,good⟩
  · rw [max_eq_right le] at member small
    have equiv (i) : inside w p i q ↔ inside v p i q := by simp [inside,w,shifted]
    have h' : ∃ i ∈ S, inside w p i q := by simpa only [equiv] using h
    obtain ⟨i,hi,good⟩ := oneSearch_hit (v := w)
      (fun j hj => shifted_fits (bound j hj)) (shifted_fits hp) (shifted_fits hq) h' member small
    exact ⟨i,mem_union_right _ hi,(equiv i).mp good⟩

end XYSort
end

-- Solutions.Neighborhood
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] {a r : V → ℕ} {h : ℕ}
/-- Compare sizes of sets of rank positions by following each entry from r
to a. The first ranking need only be injective. -/
private theorem rank_count (ha : Function.Injective a) (hr : Function.Injective r)
    (hrb : ∀ x, r x < Fintype.card V) (S T : Finset ℕ)
    (hs : ∀ i ∈ S, i < Fintype.card V) (sub : ∀ z, r z ∈ S → a z ∈ T) :
    S.card ≤ T.card := by
  have full : univ.image r = range (Fintype.card V) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨z,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (hrb z)
    · rw [card_image_of_injective _ hr,card_range,card_univ]
  let U := univ.filter fun z => r z ∈ S
  have left : S ⊆ U.image r := by
    intro i hi
    have hm : i ∈ univ.image r := by rw [full]; exact mem_range.mpr (hs i hi)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,hi⟩)
  have right : U.image a ⊆ T := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact sub _ (mem_filter.mp hz).2
  have h₁ := card_le_card left
  have h₂ := card_le_card right
  rw [card_image_of_injective _ hr] at h₁
  rw [card_image_of_injective _ ha] at h₂
  exact h₁.trans h₂

private def near (a : V → ℕ) (w : ℕ) (x : V) :=
  univ.filter fun y => a x+w ≥ a y ∧ a y+w ≥ a x

private theorem near_card (ha : Function.Injective a) (w : ℕ) (x : V) :
    (near a w x).card ≤ 2*w+1 := by
  have hs : (near a w x).image a ⊆ Icc (a x-w) (a x+w) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨_,_,_⟩ := mem_filter.mp hy
    exact mem_Icc.mpr (by omega)
  have h := card_le_card hs
  rw [card_image_of_injective _ ha,Nat.card_Icc] at h
  omega

/-- At a center undisturbed in both orders, the second window contains
the whole first window. Otherwise w+1 consecutive surviving entries
would have to fit on one side of the center in fewer positions. -/
private theorem near_transfer (ha : Function.Injective a) (hr : Function.Injective r)
    (hrb : ∀ x, r x < Fintype.card V) {D : Finset V}
    (order : ∀ u ∉ D, ∀ v ∉ D, a u < a v ↔ r u < r v)
    (w : ℕ) (x y : V) (hx : x ∉ D) (hy : y ∉ D)
    (clean : ∀ z, (r x+w ≥ r z ∧ r z+w ≥ r x) → z ∉ D)
    (hxy : a x+w ≥ a y ∧ a y+w ≥ a x) :
    r x+w ≥ r y ∧ r y+w ≥ r x := by
  constructor
  · by_contra! h
    have count := rank_count ha hr hrb (Icc (r x) (r x+w)) (Ico (a x) (a y))
      (fun _ hi => (mem_Icc.mp hi).2.trans_lt (h.trans (hrb y))) (by
        intro z hz
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
        have good := clean z (by omega)
        exact mem_Ico.mpr ⟨le_of_not_gt fun hzx => h₁.not_gt ((order z good x hx).mp hzx),
          (order z good y hy).mpr (h₂.trans_lt h)⟩)
    rw [Nat.card_Icc,Nat.card_Ico] at count
    omega
  · by_contra! h
    have count := rank_count ha hr hrb (Icc (r x-w) (r x)) (Ioc (a y) (a x))
      (fun _ hi => (mem_Icc.mp hi).2.trans_lt (hrb x)) (by
        intro z hz
        obtain ⟨h₁,h₂⟩ := mem_Icc.mp hz
        have good := clean z (by omega)
        exact mem_Ioc.mpr ⟨(order y hy z good).mpr (by omega),
          le_of_not_gt fun hxz => h₂.not_gt ((order x hx z good).mp hxz)⟩)
    rw [Nat.card_Icc,Nat.card_Ioc] at count
    omega

/-- Window agreement before Section 6.1. Exclude every center within
distance w of a deleted entry in either ranking. -/
theorem CloseOrder.neighborhood (close : CloseOrder a r h)
    (ha : Function.Injective a) (hr : Function.Injective r)
    (hrb : ∀ x, r x < Fintype.card V) (w : ℕ) :
    ∃ E : Finset V, E.card ≤ (4*w+2)*h ∧ ∀ x ∉ E, ∀ y,
      (a x+w ≥ a y ∧ a y+w ≥ a x) → (a x < a y ↔ r x < r y) ∧
      ∀ z, ((a x < a z ∧ a z < a y) ∨ (a y < a z ∧ a z < a x)) ↔
        ((r x < r z ∧ r z < r y) ∨ (r y < r z ∧ r z < r x)) := by
  classical
  obtain ⟨D,hd,le⟩ := close
  have order : ∀ u ∉ D, ∀ v ∉ D, a u < a v ↔ r u < r v := by
    intro u hu v hv
    refine ⟨le u hu v hv,fun h => ?_⟩
    rcases lt_trichotomy (a u) (a v) with lt | eq | gt
    · exact lt
    · exact (h.ne (congrArg r (ha eq))).elim
    · exact (h.asymm (le v hv u hu gt)).elim
  refine ⟨D.biUnion (fun z => near a w z ∪ near r w z),?_,?_⟩
  · calc
      _ ≤ ∑ z ∈ D, (near a w z ∪ near r w z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ D, (4*w+2) := by
        apply sum_le_sum
        intro z _
        exact (card_union_le _ _).trans
          ((Nat.add_le_add (near_card ha w z) (near_card hr w z)).trans (by omega))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hd
  intro x hx y hxy
  have goodA : ∀ z, (a x+w ≥ a z ∧ a z+w ≥ a x) → z ∉ D :=
    fun z hz hd => hx (mem_biUnion.mpr ⟨z,hd,mem_union_left _ (mem_filter.mpr ⟨mem_univ x,hz.symm⟩)⟩)
  have goodR : ∀ z, (r x+w ≥ r z ∧ r z+w ≥ r x) → z ∉ D :=
    fun z hz hd => hx (mem_biUnion.mpr ⟨z,hd,mem_union_right _ (mem_filter.mpr ⟨mem_univ x,hz.symm⟩)⟩)
  have gx := goodA x (by omega)
  have gy := goodA y hxy
  have hxy' := near_transfer ha hr hrb order w x y gx gy goodR hxy
  refine ⟨order _ gx _ gy,?_⟩
  intro z
  by_cases hz : z ∈ D
  · have h₁ := mt (goodA z) (not_not.mpr hz)
    have h₂ := mt (goodR z) (not_not.mpr hz)
    omega
  rw [order x gx z hz,order z hz y gy,order y gy z hz,order z hz x gx]

end XYSort
end

-- Solutions.BandSample
section
namespace XYSort
open Finset
variable {n d L : ℕ} [NeZero d]
def orderedBand (a : Cell n → ℕ) (L : ℕ) (S : Finset (Cell n)) (p : Cell n × Cell n) :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ a p.1 + L^5 ≤ a p.2 ∧ a p.2 ≤ a p.1 + L^6

/-- Fix one matching per possible set of missed cells *before* looking at the
sample. The resulting guarantee is simultaneous over the whole family. -/
theorem band_sample (a : Cell n → ℕ) (ha : Function.Injective a) (rangeA : ∀ x, a x < n^2)
    (hl : 0 < L) (hd : 2 ≤ d) (m k : ℕ) :
    let Ω := samples n d
    0 < Ω.card ∧ ∃ B ⊆ Ω,
      (B.card:ℝ) / Ω.card ≤ ((bandFamily a L).card:ℝ) * ((n:ℝ)^2+1) *
        Real.exp ((k:ℝ)*Real.log 2 - m/(2*(d:ℝ)^2)) ∧
      ∀ x ∈ Ω, x ∉ B → ∀ S ∈ bandFamily a L,
      2*m + (n^2/L^6+1)*L^5 < S.card →
        ∃ M, IsMatching M ∧ k ≤ M.card ∧ ∀ p ∈ M,
          orderedBand a L S p ∧ x p.1 = 0 ∧ x p.2 = 0 := by
  classical
  intro Ω
  let G := (bandFamily a L).filter fun S => 2*m + (n^2/L^6+1)*L^5 < S.card
  have wit (S) (hs : S ∈ G) := band_matching (m := m) a ha rangeA S hl (mem_filter.mp hs).2
  choose! pick hp using wit
  let C := G.image pick
  have hC : ∀ M ∈ C, IsMatching M ∧ M.card = m := by
    intro M hM
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hM
    exact ⟨(hp S hs).1,(hp S hs).2.1⟩
  have hc : C.card ≤ (bandFamily a L).card := card_image_le.trans (card_filter_le _ _)
  have pop : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,sq]
  have sam := sample hd m k C hC
  rw [pop] at sam
  obtain ⟨hpos,hbound⟩ := sam
  let B := failures d ((n^2+1)/d) k C
  have h' : (2*d^2)^m * B.card ≤ (bandFamily a L).card * 2^k *
      (2*d^2 - 1)^m * (n^2+1) * Ω.card := hbound.trans (by gcongr; exact Subset.rfl)
  have bnd := sample_exp_bound hd h'
  rw [Nat.cast_pow (α := ℝ) n 2] at bnd
  refine ⟨hpos,B,fun x h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩,
    (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr bnd,?_⟩
  intro x hx good S hs hlarge
  have hg : S ∈ G := mem_filter.mpr ⟨hs,hlarge⟩
  have hM := (hp S hg).1
  have many : k ≤ retained (pick S) x := by
    by_contra! ht
    apply good
    simp only [B,failures,mem_filter,mem_univ,true_and]
    exact ⟨(mem_filter.mp hx).2,pick S,mem_image_of_mem _ hg,ht⟩
  let R := (pick S).filter fun p => x p.1 = 0 ∧ x p.2 = 0
  have sub : R ⊆ pick S := filter_subset _ _
  exact ⟨R,⟨fun p h => hM.1 p (sub h),fun p h q h' => hM.2 p (sub h) q (sub h')⟩,
    many,fun p h => ⟨(hp S hg).2.2 _ (sub h),(mem_filter.mp h).2⟩⟩

/-- The matching on the sample forces a recorded scale to be retained
at one of its endpoints. The table and lists can both depend on x. -/
theorem band_coverage {a : Cell n → ℕ} {x : Cell n → Fin d} (hn : 0 < n)
    (hl : 16*Nat.clog 2 n < L) (m k : ℕ) (hk : n^2 ≤ L^9 * (2*k))
    (ok : ∀ S ∈ bandFamily a L, 2*m + (n^2/L^6+1)*L^5 < S.card →
      ∃ M, IsMatching M ∧ k ≤ M.card ∧ ∀ p ∈ M, orderedBand a L S p ∧ x p.1 = 0 ∧ x p.2 = 0)
    (A B : Fin n → ℤ) (hi : Function.Injective (val A B))
    (bits : ∀ p q, (val A B p - val A B q).natAbs < 2^(n^2))
    (R : Cell n → List ℕ) (hlen : ∀ e, (R e).length ≤ 18*L^2)
    (hrec : ∀ p q, x p = 0 → x q = 0 → band a L p q → scaleTable A B p q ∈ R p) :
    (missedCells a L (scaleTable A B) (kept R (L^10))).card ≤ 2*m + (n^2/L^6+1)*L^5 := by
  classical
  by_contra! hlarge
  have mem := bandFamily_mem a A B bits _ _ (scale_lists_card hn R hlen)
    _ (kept_iff_scales hn R (L^10))
  obtain ⟨M,hm,many,valid⟩ := ok _ mem hlarge
  have size : n^2 ≤ L^9 * (2*M.card) :=
    hk.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ many))
  have pair (p) (hp : p ∈ M) : band a L p.1 p.2 ∧ band a L p.2 p.1 :=
    ⟨Or.inl (valid p hp).1.2.2,Or.inr (valid p hp).1.2.2⟩
  have recs (p) (hp : p ∈ M) :
      scaleTable A B p.1 p.2 ∈ R p.1 ∧ scaleTable A B p.1 p.2 ∈ R p.2 := by
    obtain ⟨_,h1,h2⟩ := valid p hp
    refine ⟨hrec _ _ h1 h2 (pair p hp).1,?_⟩
    rw [scaleTable_symm]
    exact hrec _ _ h2 h1 (pair p hp).2
  obtain ⟨p,hp,keep⟩ := matched_scale hn hl A B hi M hm size R recs
  rcases keep with kept₁|kept₂
  · exact missed_iff.mp (valid p hp).1.1 ⟨_,(pair p hp).1,kept₁⟩
  · rw [scaleTable_symm] at kept₂
    exact missed_iff.mp (valid p hp).1.2.1 ⟨_,(pair p hp).2,kept₂⟩

end XYSort
end

-- Solutions.BandBudget
section
namespace XYSort
open Filter
def bandK (n : ℕ) := n^2 / (Lpar n)^9 + 1

def bandM (n : ℕ) := 4 * bandK n * (sampleDenom n)^2

def bandLimit (n : ℕ) := 2 * bandM n + (n^2 / (Lpar n)^6 + 1) * (Lpar n)^5

/-- The matching threshold and the unmatched remainder together cost
at most 20 n²/L entries. The retained matching exceeds the threshold
needed for the contradiction with the sparse matching bound. -/
theorem band_budget :
    ∀ᶠ n : ℕ in atTop, bandLimit n ≤ 20*n^2/Lpar n ∧
      n^2 ≤ (Lpar n)^9 * (2 * bandK n) ∧ 16 * Nat.clog 2 n < Lpar n := by
  filter_upwards [eventually_ge_atTop (2^17),eventually_polylog 1 18 (by decide)]
    with n hn small
  have np : 0 < n := by omega
  have he : 17 ≤ ell n := by
    rw [← Nat.clog_pow 2 17 (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have hp : 0 < ell n := by omega
  have hl : 0 < Lpar n := by unfold Lpar; positivity
  have h9 : (Lpar n)^9 ≤ n^2 := by
    rw [Lpar,← pow_mul]
    rw [one_mul] at small
    exact small.trans (by nlinarith)
  have h6 := (Nat.pow_le_pow_right hl (show 6 ≤ 9 by decide)).trans h9
  refine ⟨?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hl).mpr
    have p := Nat.div_mul_le_self (n^2) ((Lpar n)^9)
    have q := Nat.div_mul_le_self (n^2) ((Lpar n)^6)
    calc
      _ = 8*((n^2 / (Lpar n)^9)*(Lpar n)^9 + (Lpar n)^9) +
          (n^2 / (Lpar n)^6)*(Lpar n)^6 + (Lpar n)^6 := by
        unfold bandLimit bandM bandK sampleDenom
        ring
      _ ≤ _ := by omega
  · have h : n^2 < bandK n * (Lpar n)^9 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    rw [mul_comm] at h
    exact h.le.trans (Nat.mul_le_mul_left _ (by omega))
  · have hc : Nat.clog 2 n ≤ ell n := Nat.clog_mono_right 2 (by omega)
    unfold Lpar
    nlinarith

theorem bandK_lower :
    ∀ᶠ n : ℕ in atTop, 520*n*(Lpar n)^22*ell n ≤ bandK n := by
  filter_upwards [eventually_polylog 520 63 (by decide),eventually_ge_atTop 2] with n h hn
  have he := (parameter_bounds hn).1
  have hp : 0 < ell n := by omega
  apply le_trans _ (Nat.le_succ _)
  apply (Nat.le_div_iff_mul_le (by unfold Lpar; positivity)).mpr
  calc
    _ = n * (520 * (ell n)^63) := by unfold Lpar; ring
    _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_left _ h

/-- Union bound for the possible graphs in Claim 6.3. -/
theorem band_probability :
    ∀ᶠ n : ℕ in atTop, ∀ F : ℕ, F ≤ n^(500*n*(Lpar n)^22) →
      (F : ℝ) * ((n:ℝ)^2+1) * Real.exp ((bandK n:ℝ) * Real.log 2 -
        (bandM n:ℝ)/(2*(sampleDenom n:ℝ)^2)) ≤ 1/(n:ℝ)^9 := by
  filter_upwards [bandK_lower,eventually_ge_atTop 2] with n large hn
  intro F hF
  let a := 500*n*(Lpar n)^22
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  obtain ⟨he,hd,_,hlog⟩ := parameter_bounds hn
  have dp : 0 < sampleDenom n := by omega
  have ep : 0 < ell n := by omega
  have extra : a + 12 ≤ 520*n*(Lpar n)^22 := by
    have one : 0 < n * (Lpar n)^22 := by unfold Lpar; positivity
    unfold a
    rw [mul_assoc,mul_assoc 520]
    omega
  have cap : ((a+12:ℕ):ℝ) * ell n ≤ (bandK n:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (ell n) extra).trans large
  have cost : ((a+12:ℕ):ℝ) * Real.log n ≤ (bandK n:ℝ) :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans cap
  have ratio : (bandM n:ℝ)/(2*(sampleDenom n:ℝ)^2) = 2*bandK n := by
    unfold bandM
    push_cast
    field_simp
    ring
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have tail : Real.exp ((bandK n:ℝ)*Real.log 2 -
      (bandM n:ℝ)/(2*(sampleDenom n:ℝ)^2)) ≤ ((n:ℝ)^(a+12))⁻¹ := by
    rw [ratio,← Real.exp_log (pow_pos hp (a+12)),Real.log_pow,← Real.exp_neg,
      Real.exp_le_exp]
    linarith only [cost,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (bandK n)) h2]
  have count : (F:ℝ) * ((n:ℝ)^2+1) ≤ (n:ℝ)^(a+3) := by
    rw [pow_add]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast hF
    · nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (n:ℝ))]
  apply (mul_le_mul count tail (by positivity) (by positivity)).trans
  rw [show a+12 = a+3+9 by omega,pow_add _ (a+3)]
  exact le_of_eq (by field_simp)

end XYSort
end

-- Solutions.Claim63
section
namespace XYSort
open Finset Filter
/-- Claim 6.3. The same exceptional samples work for all integer lists
and all record lists, even if these are functions of the sample. -/
theorem claim63 :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero (sampleDenom n)], ∀ a : Cell n → ℕ,
      Function.Injective a → (∀ p, a p < n^2) →
      let Ω := samples n (sampleDenom n)
      let L := Lpar n
      ∃ B ⊆ Ω, (B.card : ℝ) / Ω.card ≤ 1/(n:ℝ)^9 ∧
        ∀ x ∈ Ω, x ∉ B → ∀ A B : Fin n → ℤ, Function.Injective (val A B) →
        (∀ p q, (val A B p - val A B q).natAbs < 2^(n^2)) →
        ∀ R : Cell n → List ℕ, (∀ p, (R p).length ≤ 18*L^2) →
        (∀ p q, x p = 0 → x q = 0 → band a L p q → scaleTable A B p q ∈ R p) →
        (missedCells a L (scaleTable A B) (kept R (L^10))).card ≤ 20*n^2/L := by
  filter_upwards [band_budget,band_probability,eventually_ge_atTop 2] with n budget prob hn
  intro inst a ha bound Ω L
  obtain ⟨limit,hk,hl⟩ := budget
  have lp : 0 < Lpar n := Nat.zero_le _ |>.trans_lt hl
  obtain ⟨_,B,sub,fail,ok⟩ := band_sample a ha bound lp (parameter_bounds hn).2.1
    (bandM n) (bandK n)
  refine ⟨B,sub,fail.trans (prob _ (bandFamily_bound a hn lp)),?_⟩
  intro x hx outside A B hi bits R len recs
  exact (band_coverage (by omega) hl (bandM n) (bandK n) hk
    (ok x hx outside) A B hi bits R len recs).trans limit

end XYSort
end

-- Solutions.SampleSpacing
section
namespace XYSort
open Finset Filter
namespace Spacing
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]
private def layer (V : Type) [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] (s : ℕ) :=
  univ.filter (fun x : V → Fin d => sampleSize x = s)

private lemma change (x : V → Fin d) (v : V) (h : x v ≠ 0) :
    sampleSize (Function.update x v 0) = sampleSize x + 1 := by
  unfold sampleSize
  have he : univ.filter (fun i => Function.update x v 0 i = 0) =
      insert v (univ.filter (fun i => x i = 0)) := by
    ext i
    by_cases hi : i = v <;> simp [hi]
  rw [he, card_insert_of_notMem (by simp [h])]

private theorem recurrence (s : ℕ) :
    (layer V d s).card * (Fintype.card V - s) =
    (layer V d (s+1)).card * ((s+1)*(d-1)) := by
  let L := fun x : V → Fin d => univ.filter (fun v => x v ≠ 0)
  let R := fun x : V → Fin d =>
    (univ.filter (fun v => x v = 0)) ×ˢ ((univ : Finset (Fin d)).erase 0)
  have eq : ((layer V d s).sigma L).card = ((layer V d (s+1)).sigma R).card := by
    refine card_bij' (fun z _ => ⟨Function.update z.1 z.2 0, z.2, z.1 z.2⟩)
      (fun z _ => ⟨Function.update z.1 z.2.1 z.2.2, z.2.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨x,v⟩ hx
      simp [layer,L] at hx
      simp [layer,R,change x v hx.2,hx.1,hx.2]
    · rintro ⟨x,v,a⟩ hx
      simp [layer,R] at hx
      have h := change (Function.update x v a) v (by simp [hx.2.2])
      rw [Function.update_idem, ← hx.2.1, Function.update_eq_self, hx.1] at h
      simp [layer,L,hx.2.2, (Nat.succ.inj h).symm]
    · rintro ⟨x,v⟩ hx
      simp
    · rintro ⟨x,v,a⟩ hx
      simp [layer,R] at hx
      simp [← hx.2.1]
  rw [card_sigma, card_sigma] at eq
  refine Eq.trans (sum_const_nat (s := layer V d s) (f := fun x => (L x).card) ?_).symm
    (eq.trans (sum_const_nat ?_))
  · intro x hx
    have h := card_filter_add_card_filter_not (s := univ) (fun v => x v = 0)
    change sampleSize x + (L x).card = _ at h
    rw [(mem_filter.mp hx).2, card_univ] at h
    omega
  · intro x hx
    unfold R
    rw [card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact congrArg (· * (d-1)) (mem_filter.mp hx).2

private theorem peak (hd : 2 ≤ d) (j : ℕ) :
    (layer V d j).card ≤ (layer V d ((Fintype.card V + 1)/d)).card := by
  let m := (Fintype.card V + 1)/d
  have step (s : ℕ) : s < m → (layer V d s).card ≤ (layer V d (s+1)).card := by
    intro h
    have he := (Nat.le_div_iff_mul_le (NeZero.pos d)).mp (show s+1 ≤ m from h)
    have hl : (s+1)*(d-1) ≤ Fintype.card V - s := by rw [Nat.mul_sub, Nat.mul_one]; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (s+1)*(d-1) by exact Nat.mul_pos (by omega) (by omega))
    rw [← recurrence]
    exact Nat.mul_le_mul_left _ hl
  have down (s : ℕ) : m ≤ s → (layer V d (s+1)).card ≤ (layer V d s).card := by
    intro h
    have he := (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mp (show m < s+1 by omega)
    have hl : Fintype.card V - s ≤ (s+1)*(d-1) := by rw [Nat.mul_sub, Nat.mul_one]; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (s+1)*(d-1) by exact Nat.mul_pos (by omega) (by omega))
    rw [← recurrence]
    exact Nat.mul_le_mul_left _ hl
  rcases le_total j m with hj|hj
  · induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (step i hi).trans ih
  · induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi).trans ih

private theorem mode (hd : 2 ≤ d) :
    d^Fintype.card V ≤ (Fintype.card V+1) * (layer V d ((Fintype.card V+1)/d)).card := by
  have h : Set.MapsTo (sampleSize (V := V) (d := d)) ↑(univ : Finset (V → Fin d))
      ↑(range (Fintype.card V+1)) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have he := card_eq_sum_card_fiberwise h
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at he
  rw [he]
  apply (sum_le_sum (fun j (_ : j ∈ range (Fintype.card V+1)) => peak (V := V) hd j)).trans
  simp

theorem conditioning (n : ℕ) (hd : 2 ≤ d) :
    Fintype.card (Cell n → Fin d) ≤ (n^2+1)*(samples n d).card ∧ 0 < (samples n d).card := by
  have h := mode (V := Cell n) hd
  have hc : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,pow_two]
  rw [hc] at h
  rw [Fintype.card_fun,Fintype.card_fin,hc]
  exact ⟨h,by
    have hp : 0 < (n^2+1)*(samples n d).card := lt_of_lt_of_le (Nat.pow_pos (NeZero.pos _)) h
    exact Nat.pos_of_mul_pos_left hp⟩

def hits (A : Finset V) (x : V → Fin d) := (A.filter fun v => x v = 0).card

theorem hit_tails (A : Finset V) (k : ℕ) :
    ((univ.filter fun x : V → Fin d => k ≤ hits A x).card : ℝ) ≤
      Real.exp ((A.card:ℝ)/d - (k:ℝ)/2) * Fintype.card (V → Fin d) ∧
    ((univ.filter fun x : V → Fin d => hits A x ≤ 0).card : ℝ) ≤
      Real.exp (-((A.card:ℝ)/d)/2) * Fintype.card (V → Fin d) := by
  let e := Fintype.equivFin V
  let T := e.arrowCongr (Equiv.refl (Fin d))
  let test := fun i (z : Fin d) => e.symm i ∈ A ∧ z = 0
  have push (x : V → Fin d) :
      hits A x = (univ.filter fun i => test i (T x i)).card := by
    apply card_bij (fun v _ => e v)
    · intro v hv
      obtain ⟨ha,hx⟩ := mem_filter.mp hv
      simp [test,T,ha,hx]
    · exact fun _ _ _ _ h => e.injective h
    · intro i hi
      obtain ⟨ha,hx⟩ := (mem_filter.mp hi).2
      exact ⟨e.symm i,mem_filter.mpr ⟨ha,hx⟩,e.apply_symm_apply i⟩
  have mean : (∑ i, ((univ.filter (test i)).card:ℝ)/Fintype.card (Fin d)) =
      A.card / (d:ℝ) := by
    rw [← Equiv.sum_comp e]
    have one (v : V) : ((univ.filter (test (e v))).card:ℝ) = if v ∈ A then 1 else 0 := by
      by_cases h : v ∈ A <;> simp [test,h]
      rw [show (univ.filter fun x : Fin d => x = 0) = {0} by ext; simp,card_singleton]
    simp_rw [one, Fintype.card_fin, div_eq_mul_inv, ← sum_mul, sum_boole]
    simp
  have up := comparison_upper_tail test k _ mean.le
  have low := comparison_tail test 0 _ mean.ge
  rw [← Fintype.card_congr T] at up low
  rw [Nat.cast_zero,zero_sub,← neg_div] at low
  constructor
  · refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn T ?_ T.injective.injOn)) up
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans_eq (push x)⟩
  · refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn T ?_ T.injective.injOn)) low
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(push x).ge.trans (mem_filter.mp hx).2⟩

variable {n : ℕ}
def window (a : Cell n → ℕ) (k len : ℕ) :=
  univ.filter fun p => k ≤ a p ∧ a p < k + len

theorem window_upper (a : Cell n → ℕ) (ha : Function.Injective a) (k len : ℕ) :
    (window a k len).card ≤ len := by
  conv_rhs => rw [← card_range len]
  refine card_le_card_of_injOn (fun p => a p - k) ?_ ?_
  · intro p hp
    obtain ⟨h1,h2⟩ := (mem_filter.mp hp).2
    exact mem_range.mpr (show a p - k < len by omega)
  · intro p hp q hq eq
    have h1 := (mem_filter.mp hp).2.1
    have h2 := (mem_filter.mp hq).2.1
    apply ha
    dsimp at eq
    omega

theorem window_exact (a : Cell n → ℕ) (ha : Function.Injective a)
    (bound : ∀ p, a p < n^2) (k len : ℕ) (hle : k + len ≤ n^2) :
    (window a k len).card = len := by
  let e : Cell n ≃ Fin (n^2) :=
    Equiv.ofBijective (fun p => ⟨a p,bound p⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => ha (congrArg Fin.val h), by simp [Cell,Fintype.card_prod,pow_two]⟩)
  conv_rhs => rw [← card_range len]
  refine card_bij (fun p _ => a p - k) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1,h2⟩ := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  · intro p hp q hq eq
    have h1 := (mem_filter.mp hp).2.1
    have h2 := (mem_filter.mp hq).2.1
    apply ha
    omega
  · intro t ht
    have h := mem_range.mp ht
    obtain ⟨p,hp⟩ := e.surjective ⟨k+t,by omega⟩
    have eq : a p = k+t := congrArg Fin.val hp
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,by omega⟩,by omega⟩

variable (a : Cell n → ℕ) (L : ℕ)
def tooMany (d : ℕ) [NeZero d] (k : ℕ) :=
  univ.filter fun x : Cell n → Fin d => 3*L^2 ≤ hits (window a k (L^6)) x

def tooFew (d : ℕ) [NeZero d] (k : ℕ) : Finset (Cell n → Fin d) :=
  if k + L^5 ≤ n^2 then
    univ.filter fun x => hits (window a (k+1) (L^5-1)) x ≤ 0
  else ∅

theorem many_bound (ha : Function.Injective a) (hL : 2 ≤ L) (hd : d = L^4) (k : ℕ) :
    ((tooMany a L d k).card : ℝ) ≤
      Real.exp (-(L:ℝ)/4) * Fintype.card (Cell n → Fin d) := by
  apply (hit_tails (d:=d) (window a k (L^6)) (3*L^2)).1.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  have hl : (2:ℝ) ≤ L := by exact_mod_cast hL
  have upper : ((window a k (L^6)).card:ℝ) / d ≤ (L:ℝ)^2 := by
    apply (div_le_iff₀ (by exact_mod_cast NeZero.pos d : (0:ℝ) < d)).mpr
    rw [hd]
    exact_mod_cast (window_upper a ha k (L^6)).trans_eq (show L^6 = L^2 * L^4 by ring)
  push_cast
  nlinarith

theorem few_bound (ha : Function.Injective a) (bound : ∀ p, a p < n^2)
    (hL : 2 ≤ L) (hd : d = L^4) (k : ℕ) :
    ((tooFew a L d k).card : ℝ) ≤
      Real.exp (-(L:ℝ)/4) * Fintype.card (Cell n → Fin d) := by
  unfold tooFew
  split
  · rename_i valid
    apply (hit_tails (d:=d) (window a (k+1) (L^5-1)) 0).2.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    have h5 : 2 ≤ L^5 := (by decide : 2 ≤ 2^5).trans (Nat.pow_le_pow_left hL _)
    rw [window_exact a ha bound _ _ (by omega)]
    have lower : (L:ℝ) ≤ 2 * (↑(L^5-1:ℕ) / (d:ℝ)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast NeZero.pos d : (0:ℝ) < d)]
      exact_mod_cast (show L*d ≤ 2*(L^5-1) by rw [hd,show L * L^4 = L^5 by ring]; omega)
    linarith
  · simp only [card_empty,Nat.cast_zero]
    positivity

def bad (d : ℕ) [NeZero d] :=
  (range (n^2)).biUnion fun k => tooMany a L d k ∪ tooFew a L d k

theorem bad_bound (ha : Function.Injective a) (bound : ∀ p, a p < n^2)
    (hL : 2 ≤ L) (hd : d = L^4) :
    ((bad a L d).card : ℝ) ≤
      2*(n:ℝ)^2 * Real.exp (-(L:ℝ)/4) * Fintype.card (Cell n → Fin d) := by
  let B k := tooMany a L d k ∪ tooFew a L d k
  let p := Real.exp (-(L:ℝ)/4) * Fintype.card (Cell n → Fin d)
  have boundK (k : ℕ) : ((B k).card:ℝ) ≤ p+p := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (tooMany a L d k) (tooFew a L d k))
    rw [Nat.cast_add] at h
    exact h.trans (add_le_add (many_bound a L ha hL hd k) (few_bound a L ha bound hL hd k))
  calc
    _ ≤ ((∑ k ∈ range (n^2), (B k).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _k ∈ range (n^2), (p+p) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun k _ => boundK k
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_pow]; unfold p; ring

theorem good (bound : ∀ p, a p < n^2) (hL : 2 ≤ L)
    (x : Cell n → Fin d) (hx : x ∉ bad a L d) :
    (∀ k : ℕ, (univ.filter fun p => x p = 0 ∧ k ≤ a p ∧ a p < k + L^6).card ≤ 3*L^2) ∧
    (∀ c e, a c + L^5 ≤ a e → ∃ v, x v = 0 ∧ a c < a v ∧ a v < a e) := by
  constructor
  · intro k
    by_cases hk : k < n^2
    · by_contra! many
      apply hx
      apply mem_biUnion.mpr
      refine ⟨k,mem_range.mpr hk,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
      have eq : (window a k (L^6)).filter (fun p => x p = 0) =
          univ.filter (fun p => x p = 0 ∧ k ≤ a p ∧ a p < k + L^6) := by
        ext p
        simp [window,and_comm,and_assoc]
      exact many.le.trans_eq (congrArg Finset.card eq.symm)
    · have eq : (univ.filter fun p => x p = 0 ∧ k ≤ a p ∧ a p < k + L^6) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        exact hk (((mem_filter.mp hp).2.2.1).trans_lt (bound p))
      simp [eq]
  · intro c e h
    have valid : a c + L^5 ≤ n^2 := h.trans (bound e).le
    have hn : 0 < hits (window a (a c+1) (L^5-1)) x := by
      by_contra! miss
      apply hx
      refine mem_biUnion.mpr ⟨a c,mem_range.mpr (bound c),mem_union_right _ ?_⟩
      rw [tooFew,if_pos valid]
      exact mem_filter.mpr ⟨mem_univ _,miss⟩
    obtain ⟨v,hv⟩ := card_pos.mp hn
    obtain ⟨hw,hxv⟩ := mem_filter.mp hv
    obtain ⟨lo,up⟩ := (mem_filter.mp hw).2
    have : 0 < L^5 := pow_pos (by omega) _
    exact ⟨v,hxv,lo,by omega⟩

theorem decay (hn : 2 ≤ n) (he : 64 ≤ ell n) :
    2*(n:ℝ)^2 * Real.exp (-(Lpar n:ℝ)/4) * ((n:ℝ)^2+1) ≤ 1/(n:ℝ)^9 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have high : (64:ℝ) ≤ ell n := by exact_mod_cast he
  have exp : Real.exp (-(Lpar n:ℝ)/4) ≤ ((n:ℝ)^15)⁻¹ := by
    rw [← Real.exp_log (pow_pos hp 15),Real.log_pow,← Real.exp_neg,Real.exp_le_exp,Lpar]
    push_cast
    nlinarith [(parameter_bounds hn).2.2.2]
  have sq : (n:ℝ)^2 + 1 ≤ (n:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hn' (sq_nonneg (n:ℝ))]
  calc
    _ ≤ (n:ℝ)*(n:ℝ)^2 * ((n:ℝ)^15)⁻¹ * (n:ℝ)^3 :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hn' (by positivity))
        exp (by positivity) (by positivity)) sq (by positivity) (by positivity)
    _ = _ := by field_simp

end Spacing
open Spacing
/-- Simultaneous spacing after conditioning on the prescribed sample size.
The lower test inspects exactly L⁵−1 ranks strictly after the lower endpoint. -/
theorem sample_spacing :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero (sampleDenom n)] (a : Cell n → ℕ),
    Function.Injective a → (∀ t, a t < n^2) →
    ∃ B ⊆ samples n (sampleDenom n),
      (B.card:ℝ)/(samples n (sampleDenom n)).card ≤ 1/(n:ℝ)^9 ∧
      ∀ x ∉ B, x ∈ samples n (sampleDenom n) →
      (∀ k : ℕ, (univ.filter fun p => x p = 0 ∧ k ≤ a p ∧ a p < k + (Lpar n)^6).card ≤
        3*(Lpar n)^2) ∧
      (∀ c e, a c + (Lpar n)^5 ≤ a e → ∃ v, x v = 0 ∧ a c < a v ∧ a v < a e) := by
  filter_upwards [eventually_ge_atTop (2^64)] with n h
  intro inst a ha bound
  have hn : 2 ≤ n := by omega
  have he : 64 ≤ ell n := by
    rw [← Nat.clog_pow 2 64 (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have hl : 2 ≤ Lpar n := by unfold Lpar; nlinarith
  let d := sampleDenom n
  let Ω := samples n d
  let A := bad a (Lpar n) d
  refine ⟨A ∩ Ω,inter_subset_right,?_,fun x hx hΩ =>
    Spacing.good a (Lpar n) bound hl x (fun hA => hx (mem_inter.mpr ⟨hA,hΩ⟩))⟩
  obtain ⟨size,pos⟩ := conditioning n (parameter_bounds hn).2.1
  have hc : (Fintype.card (Cell n → Fin d):ℝ) ≤ ((n:ℝ)^2+1)*Ω.card := by
    exact_mod_cast size
  apply (div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr
  calc
    _ ≤ (A.card:ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_left)
    _ ≤ _ := bad_bound a (Lpar n) ha bound hl (show d = (Lpar n)^4 by rfl)
    _ ≤ 2*(n:ℝ)^2 * Real.exp (-(Lpar n:ℝ)/4) * (((n:ℝ)^2+1)*Ω.card) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (decay hn he) (Nat.cast_nonneg _)

end XYSort
end

-- Solutions.Guesses
section
namespace XYSort
open Finset Filter
variable {n d L D : ℕ} [NeZero d] {x : Cell n → Fin d} {a : Cell n → ℕ}
  {A B : Fin n → ℤ} {R : Cell n → List ℕ} {p : Cell n}
theorem guesses_size (nonneg : ∀ v, 0 ≤ val A B v) (hi : Function.Injective (val A B))
    (x : Cell n → Fin d) (D : ℕ) (R : Cell n → List ℕ) (L : ℕ) (p : Cell n) :
    guesses x A B D R L p ⊆ chosenCells x ∧ (guesses x A B D R L p).card ≤ 16 := by
  have hv : Function.Injective (intVals A B) := by
    intro i j e
    unfold intVals at e
    have := nonneg i
    have := nonneg j
    apply hi
    omega
  have row := listSearch_size hv (chosenCells x) D p (rowScales R (L^10) p.1)
  have col := listSearch_size hv (chosenCells x) D p (columnScales R (L^10) p.2)
  exact ⟨union_subset row.1 col.1,(card_union_le _ _).trans (Nat.add_le_add row.2 col.2)⟩

theorem guess_hit (hn : 0 < n) (nonneg : ∀ v, 0 ≤ val A B v)
    (hi : Function.Injective (val A B)) (bits : ∀ v, intVals A B v < 2^D)
    (density : ∀ k, (univ.filter fun v => x v = 0 ∧ k ≤ a v ∧ a v < k + L^6).card ≤ 3*L^2)
    (space : ∀ c e, a c + L^5 ≤ a e → ∃ v, x v = 0 ∧ a c < a v ∧ a v < a e)
    (agree : ∀ q, (a p + L^6 ≥ a q ∧ a q + L^6 ≥ a p) →
      ∀ i, inside a p i q ↔ inside (sumRank A B) p i q)
    (ok : ∃ q, band a L p q ∧ kept R (L^10) p (scaleTable A B p q)) :
    ∃ i ∈ guesses x A B D R L p, nearSample x a L p i := by
  obtain ⟨q,hq,keep⟩ := ok
  unfold band at hq
  have equiv (u v : Cell n) : sumRank A B u < sumRank A B v ↔ intVals A B u < intVals A B v := by
    rw [sumRank_lt_iff]
    unfold intVals
    have := nonneg u
    have := nonneg v
    by_cases h : u = v
    · subst v; simp
    have := hi.ne h
    omega
  have changeOrder (i) : inside a p i q ↔ inside (intVals A B) p i q := by
    rw [agree q (by omega)]
    simp only [inside,equiv]
  have sample : ∃ i ∈ chosenCells x, inside (intVals A B) p i q := by
    rcases hq with h|h
    · obtain ⟨i,hx,l,r⟩ := space p q h.1
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,(changeOrder i).mp (.inl ⟨l,r⟩)⟩
    · obtain ⟨i,hx,l,r⟩ := space q p h.1
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,(changeOrder i).mp (.inr ⟨l,r⟩)⟩
  have hs : Nat.log 2 ((intVals A B p:ℤ)-intVals A B q).natAbs = scaleTable A B p q := by
    simp only [intVals,scaleTable,Int.toNat_of_nonneg (nonneg p),Int.toNat_of_nonneg (nonneg q)]
  have hit : ∃ i ∈ guesses x A B D R L p, inside (intVals A B) p i q := by
    rw [← hs,kept_iff_scales hn] at keep
    rcases keep with h|h
    · obtain ⟨i,mem,hgood⟩ := listSearch_hit (fun i _ => bits i) (bits p) (bits q) sample h
      exact ⟨i,mem_union_left _ mem,hgood⟩
    · obtain ⟨i,mem,hgood⟩ := listSearch_hit (fun i _ => bits i) (bits p) (bits q) sample h
      exact ⟨i,mem_union_right _ mem,hgood⟩
  obtain ⟨i,mem,good⟩ := hit
  have bet := (changeOrder i).mpr good
  unfold inside at bet
  exact ⟨i,mem,sampleRank_gap (density (a p)) (by omega),sampleRank_gap (density (a i)) (by omega)⟩

private theorem exceptions_le (h : 0 < L) :
    20*n^2/L + (4*L^6+2)*(n^2/L^10) ≤ 26*n^2/L := by
  have h₆ : 0 < L^6 := pow_pos h _
  apply (Nat.le_div_iff_mul_le h).mpr
  rw [add_mul]
  refine (Nat.add_le_add (Nat.div_mul_le_self (20*n^2) L) ?_).trans
    (show 20*n^2 + 6*n^2 ≤ 26*n^2 by omega)
  calc
    _ ≤ 6*L^6*(n^2/L^10)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = 6*(n^2/L^10 * L^7) := by ring
    _ ≤ 6*(n^2/L^10 * L^10) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right h (by decide)))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- The same sorted sample is reused to make the lists and to perform all
the searches. The integer model and bit length may be functions of the sample. -/
theorem good_guesses :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero (sampleDenom n)] (a : Cell n → ℕ),
    Function.Injective a → (∀ p, a p < n^2) →
    let Ω := samples n (sampleDenom n)
    ∃ B ⊆ Ω, (B.card : ℝ) / Ω.card ≤ 2/(n:ℝ)^9 ∧
      ∀ x ∈ Ω, x ∉ B → GoodSample x a (Lpar n) := by
  filter_upwards [claim63,sample_spacing,eventually_ge_atTop 2] with n hc hs hn
  intro inst a ha bound Ω
  let L := Lpar n
  have hl : 0 < L := pow_pos (show 0 < ell n from lt_of_lt_of_le (by decide) (parameter_bounds hn).1) _
  obtain ⟨U,hu,pu,go⟩ := hc a ha bound
  obtain ⟨V,hv,pv,spacing⟩ := hs a ha bound
  refine ⟨U ∪ V,union_subset hu hv,?_,?_⟩
  · have h := (Nat.cast_le (α := ℝ)).mpr (card_union_le U V)
    rw [Nat.cast_add] at h
    apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg Ω.card)).trans
    rw [add_div]
    exact (add_le_add pu pv).trans_eq (by rw [← add_div]; norm_num)
  intro x hx ok
  obtain ⟨density,space⟩ := spacing x (fun h => ok (mem_union_right _ h)) hx
  refine ⟨density,space,?_⟩
  intro A B D hD nonneg hi bits close
  have diff (p q) : (val A B p - val A B q).natAbs < 2^(n^2) := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) hD
    have hp := (bits p).trans_le le
    have hq := (bits q).trans_le le
    unfold intVals at hp hq
    have := nonneg p
    have := nonneg q
    omega
  let R := scaleRecords x a A B L D
  obtain ⟨len,hit⟩ := build_records x a ha A B nonneg bits hi hl density
  have few := go x hx (fun h => ok (mem_union_left _ h)) A B hi diff R len hit
  have ranks := mem_allRanks.mp (sumRank_mem A B)
  have hr (v) : sumRank A B v < Fintype.card (Cell n) := by
    simpa [Cell,Fintype.card_prod,sq] using ranks.2.1 v
  obtain ⟨E,size,agree⟩ := close.neighborhood ha ranks.1 hr (L^6)
  refine ⟨scale_lists_card (by omega) R len,guesses_size nonneg hi x D R L,
    missedCells a L (scaleTable A B) (kept R (L^10)) ∪ E,
    (card_union_le _ _).trans ((Nat.add_le_add few size).trans (exceptions_le hl)),?_⟩
  intro p hp
  apply guess_hit (by omega) nonneg hi bits density space
  · exact fun q h => (agree p (fun e => hp (mem_union_right _ e)) q h).2
  · exact Classical.byContradiction fun h => hp (mem_union_left _ (missed_iff.mpr h))

end XYSort
end

-- Solutions.BucketSearch
section
namespace XYSort.Bucket
open Finset
/-- The predicate is true on sampled positions strictly before the desired
bucket. Buckets are numbered 0 through s for a sample of length s. -/
def Cut (P : ℕ → Bool) (s r : ℕ) : Prop :=
  r ≤ s ∧ ∀ i < s, P i = true ↔ i < r

variable {P : ℕ → Bool} {s r lo hi : ℕ}
theorem bisect_cost (P : ℕ → Bool) (fuel lo hi : ℕ) :
    (bisect P fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [bisect]
    split
    · dsimp only
      split <;> exact Nat.succ_le_succ (ih _ _)
    · exact Nat.zero_le _

theorem bisect_rank (cut : Cut P s r) (hl : lo ≤ r) (hr : r ≤ hi) (hu : hi ≤ s)
    {fuel : ℕ} (hw : hi-lo+1 ≤ 2^fuel) : (bisect P fuel lo hi).1 = r := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [pow_zero] at hw
    change lo = r
    omega
  | succ fuel ih =>
    rw [pow_succ] at hw
    rw [bisect]
    split
    next h =>
      dsimp only
      rw [if_congr (cut.2 _ (by omega : (lo+hi)/2 < s)) rfl rfl]
      split
      · exact ih (by omega) hr hu (by omega)
      · exact ih hl (by omega) (by omega) (by omega)
    next => exact show lo = r by omega

theorem binary_cost (P : ℕ → Bool) (lo hi : ℕ) :
    (binary P lo hi).2 ≤ Nat.clog 2 (hi-lo+1) := bisect_cost _ _ _ _

theorem binary_rank (cut : Cut P s r) (hl : lo ≤ r) (hr : r ≤ hi) (hu : hi ≤ s) :
    (binary P lo hi).1 = r :=
  bisect_rank cut hl hr hu (Nat.le_pow_clog (by decide) _)

theorem check_iff (cut : Cut P s r) (j : ℕ) : check P s j = true ↔ j = r := by
  have hr := cut.1
  unfold check
  split
  next h =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',← Bool.not_eq_true]
    by_cases hz : j = 0
    · by_cases he : j = s
      · simp [hz,show s = 0 by omega,show r = 0 by omega]
      · rw [cut.2 j (by omega)]
        omega
    · rw [cut.2 (j-1) (by omega)]
      by_cases he : j = s
      · omega
      · rw [cut.2 j (by omega)]
        omega
  next => simp [show j ≠ r by omega]

theorem attempt_cost (P : ℕ → Bool) (s lo hi : ℕ) :
    (attempt P s lo hi).2 ≤ Nat.clog 2 (hi-lo+1)+2 :=
  Nat.add_le_add_right (binary_cost P lo hi) _

theorem attempt_sound (cut : Cut P s r) {j : ℕ}
    (h : (attempt P s lo hi).1 = some j) : j = r := by
  simp only [attempt,check_iff cut] at h
  split at h
  · rename_i e
    exact (Option.some.inj h).symm.trans e
  · contradiction

theorem attempt_complete (cut : Cut P s r) (hl : lo ≤ r) (hr : r ≤ hi) (hu : hi ≤ s) :
    (attempt P s lo hi).1 = some r := by
  simp only [attempt,check_iff cut,binary_rank cut hl hr hu,if_true]

def close (k g r : ℕ) := g ≤ r+k ∧ r ≤ g+k

def windowCost (k : ℕ) := Nat.clog 2 (2*k+1)+2

def fullCost (s : ℕ) := Nat.clog 2 (s+1)+2

theorem window_cost (P : ℕ → Bool) (s k g : ℕ) :
    (window P s k g).2 ≤ windowCost k :=
  (attempt_cost _ _ _ _).trans (Nat.add_le_add_right (Nat.clog_mono_right _ (by omega)) _)

theorem window_hit (cut : Cut P s r) {k g : ℕ} (h : close k g r) :
    (window P s k g).1 = some r := by
  have := cut.1
  unfold close at h
  exact attempt_complete cut (by omega) (by omega) (by omega)

theorem search_rank (cut : Cut P s r) (k : ℕ) (gs : List ℕ) :
    (search P s k gs).1 = some r := by
  induction gs with
  | nil => exact attempt_complete cut (Nat.zero_le _) cut.1 le_rfl
  | cons g gs ih =>
    rw [search]
    dsimp only
    split
    · exact ih
    next h =>
      cases he : (window P s k g).1 with
      | none => exact (h he).elim
      | some j => exact congrArg some (attempt_sound cut he)

theorem search_cost (P : ℕ → Bool) (s k : ℕ) (gs : List ℕ) :
    (search P s k gs).2 ≤ gs.length * windowCost k + fullCost s := by
  induction gs with
  | nil => simpa [search,fullCost] using attempt_cost P s 0 s
  | cons g gs ih =>
    rw [search,List.length_cons,Nat.succ_mul]
    have hw := window_cost P s k g
    dsimp only
    split
    · dsimp only
      omega
    · omega

theorem search_fast (cut : Cut P s r) (k : ℕ) (gs : List ℕ)
    (hit : ∃ g ∈ gs, close k g r) :
    (search P s k gs).2 ≤ gs.length * windowCost k := by
  induction gs with
  | nil => simp at hit
  | cons g gs ih =>
    rw [search,List.length_cons,Nat.succ_mul]
    have hw := window_cost P s k g
    dsimp only
    split
    next miss =>
      have tail : ∃ g ∈ gs, close k g r := by
        obtain ⟨i,hi,good⟩ := hit
        rcases List.mem_cons.mp hi with rfl|hi
        · rw [window_hit cut good] at miss
          contradiction
        · exact ⟨i,hi,good⟩
      have := ih tail
      dsimp only
      omega
    · omega

variable {n d : ℕ} [NeZero d]
theorem sampleEntry_spec (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (i : Fin (sampleSize x)) :
    x (sampleEntry x a ha i) = 0 ∧ sampleRank x a (sampleEntry x a ha i) = i.val :=
  Classical.choose_spec (sampleRank_existsUnique ha i.isLt).exists

theorem answer_cut (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (p : Cell n) : Cut (answer x a ha p) (sampleSize x) (sampleRank x a p) := by
  refine ⟨sampleRank_le_size x a p,?_⟩
  intro i hi
  obtain ⟨hx,hr⟩ := sampleEntry_spec x a ha ⟨i,hi⟩
  rw [answer,dif_pos hi,decide_eq_true_eq,sample_before_iff hx,hr]

theorem findBucket_rank (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (L : ℕ) (p : Cell n) (G : Finset (Cell n)) :
    (findBucket x a ha L p G).1 = some (sampleRank x a p) :=
  search_rank (answer_cut x a ha p) _ _

theorem findBucket_cost (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (L : ℕ) (p : Cell n) (G : Finset (Cell n)) (hs : G.card ≤ 16) :
    (findBucket x a ha L p G).2 ≤ 16 * windowCost (3*L^2) + fullCost (sampleSize x) := by
  apply (search_cost _ _ _ _).trans
  rw [List.length_map,length_toList]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _

theorem findBucket_fast (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (L : ℕ) (p : Cell n) (G : Finset (Cell n)) (hs : G.card ≤ 16)
    (hit : ∃ i ∈ G, nearSample x a L p i) :
    (findBucket x a ha L p G).2 ≤ 16 * windowCost (3*L^2) := by
  apply (search_fast (answer_cut x a ha p) _ _ ?_).trans
  · rw [List.length_map,length_toList]
    exact Nat.mul_le_mul_right _ hs
  obtain ⟨i,hi,h⟩ := hit
  exact ⟨_,List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩,h⟩

end XYSort.Bucket
end

-- Solutions.BucketOutput
section
namespace XYSort.Bucket
open Finset
variable {n d s : ℕ} [NeZero d] {x : Cell n → Fin d} {a : Cell n → ℕ}
    {E : Fin s → Cell n}
theorem enum_size (mono : StrictMono (a ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) :
    s = sampleSize x := by
  have inj : Function.Injective E := fun _ _ h => mono.injective (congrArg a h)
  have he : univ.image E = univ.filter fun v => x v = 0 := by
    ext v
    simp [all]
  unfold sampleSize
  rw [← he,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem enum_rank (mono : StrictMono (a ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v)
    (i : Fin s) : sampleRank x a (E i) = i.val := by
  have inj : Function.Injective E := fun _ _ h => mono.injective (congrArg a h)
  have he : (univ.filter fun v => x v = 0 ∧ a v < a (E i)) = (Iio i).image E := by
    ext v
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,hv,lt⟩
      obtain ⟨j,rfl⟩ := (all v).mp hv
      exact ⟨j,mem_Iio.mpr (mono.lt_iff_lt.mp lt),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨mem_univ _,(all _).mpr ⟨j,rfl⟩,mono (mem_Iio.mp hj)⟩
  rw [sampleRank,he,card_image_of_injective _ inj,Fin.card_Iio]

/-- Answers are true exactly on sample positions below the query. -/
def enumAnswer (a : Cell n → ℕ) (E : Fin s → Cell n) (p : Cell n) (i : ℕ) : Bool :=
  if hi : i < s then decide (a (E ⟨i,hi⟩) < a p) else false

theorem enum_cut (mono : StrictMono (a ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v)
    (p : Cell n) : Cut (enumAnswer a E p) s (sampleRank x a p) := by
  refine ⟨(sampleRank_le_size x a p).trans_eq (enum_size mono all).symm,?_⟩
  intro i hi
  have he : x (E ⟨i,hi⟩) = 0 := (all _).mpr ⟨_,rfl⟩
  rw [enumAnswer,dif_pos hi,decide_eq_true_eq,sample_before_iff he,enum_rank mono all]

/-- The two Boolean comparisons at each proposed bucket suffice even if
all the guesses used in proposing it were wrong. -/
theorem assemble_eq (ha : Function.Injective a) (mono : StrictMono (a ∘ E))
    (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) (assign : Cell n → ℕ)
    (pass : ∀ p, x p ≠ 0 → check (enumAnswer a E p) s (assign p) = true) :
    assemble x a E assign = bucketOutput x a := by
  have size := enum_size mono all
  unfold assemble bucketOutput
  rw [← size]
  apply List.flatMap_congr
  intro k _
  have he : (univ.filter fun p => x p ≠ 0 ∧ assign p = k) = bucket x a k := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_bucket]
    by_cases hp : x p = 0
    · simp [hp]
    · rw [(check_iff (enum_cut mono all p) _).mp (pass p hp)]
  rw [he,bucketPart]
  congr 1
  split
  next hk =>
    have b : E ⟨k,hk⟩ ∈ rightBoundary x a k :=
      mem_rightBoundary.mpr ⟨(all _).mpr ⟨_,rfl⟩,enum_rank mono all _⟩
    have eq := eq_singleton_iff_unique_mem.mpr
      ⟨b,fun p hp => card_le_one.mp (rightBoundary_card ha x k) _ hp _ b⟩
    rw [eq,toList_singleton]
  next hk =>
    have eq : rightBoundary x a k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hx,hr⟩ := mem_rightBoundary.mp hp
      have := sampleRank_lt_size a hx
      omega
    simp [eq]

/-- Correctness for any proposed assignments passing the boundary checks,
conditional only on a correct sample array and writing the list to output. -/
theorem assemble_sortedOutput (X Y : Fin n → ℝ) (mono : StrictMono (trueRank X Y ∘ E))
    (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) (assign : Cell n → ℕ)
    (pass : ∀ p, x p ≠ 0 → check (enumAnswer (trueRank X Y) E p) s (assign p) = true)
    (state : State)
    (written : let l := assemble x (trueRank X Y) E assign
               ∀ i : Fin l.length, state.mem (2*i.val) = (l.get i).1.val ∧
                 state.mem (2*i.val+1) = (l.get i).2.val) :
    sortedOutput X Y state := by
  rw [assemble_eq (trueRank_inj X Y) mono all assign pass] at written
  exact bucket_sortedOutput X Y x state written

theorem searchAssignment_pass (ha : Function.Injective a) (mono : StrictMono (a ∘ E))
    (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) (L : ℕ) (G : Cell n → Finset (Cell n))
    (p : Cell n) : check (enumAnswer a E p) s (searchAssignment x a ha L G p) = true := by
  rw [check_iff (enum_cut mono all p),searchAssignment,findBucket_rank]
  rfl

theorem searches_sortedOutput (X Y : Fin n → ℝ) (mono : StrictMono (trueRank X Y ∘ E))
    (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) (L : ℕ) (G : Cell n → Finset (Cell n))
    (state : State)
    (written : let l := assemble x (trueRank X Y) E
                 (searchAssignment x (trueRank X Y) (trueRank_inj X Y) L G)
               ∀ i : Fin l.length, state.mem (2*i.val) = (l.get i).1.val ∧
                 state.mem (2*i.val+1) = (l.get i).2.val) :
    sortedOutput X Y state :=
  assemble_sortedOutput X Y mono all _ (fun p _ =>
    searchAssignment_pass (trueRank_inj X Y) mono all L G p) state written

end XYSort.Bucket
end

-- Solutions.Perturb
section
namespace XYSort
open Finset Filter Topology
variable {n : ℕ}
theorem readSum_perturb (X Y : Fin n → ℝ) (ε : ℝ) (s : State) (l : List (Bool × ℕ)) :
    readSum (perturbX X ε) (perturbY Y ε) s l =
      readSum X Y s l + (readTie n s l : ℝ) * ε := by
  induction l with
  | nil => simp [readSum,readTie]
  | cons p l ih =>
    rcases p with ⟨side,r⟩
    simp only [readSum,readTie,List.map_cons,List.sum_cons] at *
    rw [ih]
    by_cases h : s.reg r < n
    · cases side <;> simp [h,perturbX,perturbY] <;> ring
    · simp [h]

private noncomputable def possibleSums (X Y : Fin n → ℝ) : ℕ → Finset (ℝ × ℕ)
  | 0 => {(0,0)}
  | c+1 =>
    let S := possibleSums X Y c
    let A := univ.image fun i : Fin n => (X i,i.val * n)
    let B := univ.image fun i : Fin n => (Y i,i.val + 1)
    S ∪ (((A ∪ B) ×ˢ S).image fun p => p.1 + p.2)

private theorem possibleSums_mem (X Y : Fin n → ℝ) (s : State) (c : ℕ)
    (l : List (Bool × ℕ)) (h : l.length ≤ c) :
    (readSum X Y s l,readTie n s l) ∈ possibleSums X Y c := by
  induction c generalizing l with
  | zero =>
    have : l = [] := by simpa using h
    simp [this,readSum,readTie,possibleSums]
  | succ c ih =>
    rw [possibleSums]
    cases l with
    | nil => exact mem_union.mpr (Or.inl (ih _ (by simp)))
    | cons p l =>
      rcases p with ⟨side,r⟩
      have ih' := ih l (by simpa using h)
      simp only [readSum,readTie,List.map_cons,List.sum_cons] at ih' ⊢
      by_cases hr : s.reg r < n
      · refine mem_union.mpr (Or.inr (mem_image.mpr ?_))
        let i : Fin n := ⟨s.reg r,hr⟩
        cases side with
        | false =>
          refine ⟨((X i,i.val * n),(readSum X Y s l,readTie n s l)),mem_product.mpr ⟨mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ i))),ih'⟩,?_⟩
          simp [i,hr,readSum,readTie]
        | true =>
          refine ⟨((Y i,i.val + 1),(readSum X Y s l,readTie n s l)),mem_product.mpr ⟨mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ i))),ih'⟩,?_⟩
          simp [i,hr,readSum,readTie]
      · apply mem_union.mpr
        exact Or.inl (by simpa [hr] using ih')

private theorem small_shift (a b : ℝ × ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, a.1 + (a.2:ℝ) * ε < b.1 + (b.2:ℝ) * ε ↔
      a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  have tends (u : ℝ × ℕ) : Tendsto (fun ε : ℝ => u.1 + (u.2:ℝ) * ε) (𝓝[>] 0) (𝓝 u.1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_const_nhds (x := u.1)).add
      ((tendsto_const_nhds (x := (u.2:ℝ))).mul (tendsto_id (x := 𝓝 (0:ℝ)))))
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · filter_upwards [(tends a).eventually_lt (tends b) h] with ε hε
    simp [h,hε]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hp : 0 < ε := hε
    simp [h,mul_lt_mul_iff_of_pos_right hp]
  · filter_upwards [(tends b).eventually_lt (tends a) h] with ε hε
    simp [h.not_gt,h.ne',hε.not_gt]

private theorem small_shift_both (a b : ℝ × ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (a.1 + (a.2:ℝ) * ε < b.1 + (b.2:ℝ) * ε ↔
        a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) ∧
      (a.1 + (a.2:ℝ) * ε = b.1 + (b.2:ℝ) * ε ↔ a.1 = b.1 ∧ a.2 = b.2) := by
  filter_upwards [small_shift a b,small_shift b a] with ε h k
  refine ⟨h,?_⟩
  constructor
  · intro he
    have h₁ := mt h.mpr (not_lt_of_ge he.ge)
    have h₂ := mt k.mpr (not_lt_of_ge he.le)
    have eq := le_antisymm (not_lt.mp fun x => h₂ (Or.inl x))
      (not_lt.mp fun x => h₁ (Or.inl x))
    exact ⟨eq,le_antisymm (not_lt.mp fun x => h₂ (Or.inr ⟨eq.symm,x⟩))
      (not_lt.mp fun x => h₁ (Or.inr ⟨eq,x⟩))⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]

private theorem tie_lt (p q : Cell n) :
    p.1.val * n + (p.2.val + 1) < q.1.val * n + (q.2.val + 1) ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  have sep (u v : Cell n) (h : u.1 < v.1) :
      u.1.val * n + (u.2.val + 1) < v.1.val * n + (v.2.val + 1) := by
    have le := Nat.mul_le_mul_right n (show u.1.val + 1 ≤ v.1.val from h)
    rw [Nat.succ_mul] at le
    omega
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · simp [h,sep p q h]
  · simp [h]
  · simp [h.not_gt,h.ne',(sep q p h).not_gt]

/-- One real ε > 0 suffices simultaneously for all comparisons. -/
theorem perturbation (X Y : Fin n → ℝ) (C : ℕ) :
    ∃ ε : ℝ, Perturbation X Y C ε := by
  classical
  let f (p : Cell n) : ℝ × ℕ := (X p.1 + Y p.2,p.1.val * n + (p.2.val + 1))
  let S := possibleSums X Y C ∪ univ.image f
  have uniform : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a ∈ S, ∀ b ∈ S,
      (a.1 + (a.2:ℝ) * ε < b.1 + (b.2:ℝ) * ε ↔
        a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) ∧
      (a.1 + (a.2:ℝ) * ε = b.1 + (b.2:ℝ) * ε ↔ a.1 = b.1 ∧ a.2 = b.2) := by
    apply (Finset.eventually_all S).mpr
    intro a ha
    apply (Finset.eventually_all S).mpr
    exact fun b _ => small_shift_both a b
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,h⟩ := (pos.and uniform).exists
  refine ⟨ε,hε,?_,?_⟩
  · intro s l r hl hr
    rw [readSum_perturb,readSum_perturb]
    exact h _ (mem_union.mpr (Or.inl (possibleSums_mem X Y s C l hl)))
      _ (mem_union.mpr (Or.inl (possibleSums_mem X Y s C r hr)))
  · intro p q
    have mem (u : Cell n) : f u ∈ S := mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ _)))
    have eq (u : Cell n) : perturbX X ε u.1 + perturbY Y ε u.2 =
        (f u).1 + ((f u).2 : ℝ) * ε := by
      simp only [perturbX,perturbY,f,Nat.cast_add]
      ring
    rw [trueRank_lt_iff,eq p,eq q,(h _ (mem p) _ (mem q)).1,← tie_lt]

namespace Perturbation
variable {X Y : Fin n → ℝ} {C : ℕ} {ε : ℝ}
theorem gap_pos (h : Perturbation X Y C ε) (p q : Cell n)
    (lt : trueRank X Y p < trueRank X Y q) :
    0 < (perturbX X ε q.1 + perturbY Y ε q.2) - (perturbX X ε p.1 + perturbY Y ε p.2) :=
  sub_pos.mpr ((h.rank p q).mp lt)

/-- Sorting the selected comparisons by their gaps uses strictly positive gaps. -/
theorem selected_gap_pos (h : Perturbation X Y C ε) {s b q : ℕ} {E : Fin s → Cell n}
    {y : Fin s → Query b} {M : Fin q → Finset (Cell n × Cell n)}
    (selected : QueryPartition (trueRank X Y) E y M) (t : Fin q)
    (e : Cell n × Cell n) (he : e ∈ M t) :
    0 < (perturbX X ε e.2.1 + perturbY Y ε e.2.2) -
      (perturbX X ε e.1.1 + perturbY Y ε e.1.2) :=
  h.gap_pos _ _ (selected.oriented t e he)

end Perturbation
end XYSort
end

-- Solutions.SmallLists
section
namespace XYSort
open Finset Filter
namespace Small
variable {n : ℕ}
end Small
theorem modelBits_eventually :
    ∀ᶠ n : ℕ in atTop, modelBits n ≤ n^2 ∧ modelBits n + 3 ≤ 120000002*n*ell n := by
  filter_upwards [eventually_polylog 120000002 1 (by decide),
    eventually_ge_atTop 120000000] with n h hn
  rw [pow_one] at h
  have he := (parameter_bounds (show 2 ≤ n by omega)).1
  have h₁ : 120000002*n*ell n ≤ n^2 := by
    rw [mul_right_comm,pow_two]
    exact Nat.mul_le_mul_right _ h
  have h₂ := Nat.mul_le_mul hn he
  have h₃ : modelBits n + 3 ≤ 120000002*n*ell n := by
    rw [modelBits,if_pos hn,mul_assoc,mul_assoc]
    omega
  exact ⟨(Nat.le_add_right _ 3).trans (h₃.trans h₁),h₃⟩

end XYSort
end

-- Solutions.MinorRatio
section
namespace XYSort
open Finset
noncomputable section
variable {m q : ℕ} (F : Fin m → Fin q → ℝ)
theorem minMinor_mem : minMinor F ∈ minorValues F := min'_mem _ _

theorem maxMinor_mem : maxMinor F ∈ minorValues F := max'_mem _ _

theorem minMinor_pos : 0 < minMinor F := ((mem_minorValues F _).mp (minMinor_mem F)).1

theorem minMinor_le_one : minMinor F ≤ 1 := min'_le _ _ (empty_minor F)

theorem one_le_maxMinor : 1 ≤ maxMinor F := le_max' _ _ (empty_minor F)

theorem one_le_minorRatio : 1 ≤ minorRatio F := by
  rw [minorRatio,le_div_iff₀ (minMinor_pos F),one_mul]
  exact (minMinor_le_one F).trans (one_le_maxMinor F)

/-- The ratio is attained by two actual minors, including when either
one is the empty minor. -/
theorem minorRatio_attained :
    ∃ (r t : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q)
        (g : Fin t → Fin m) (b : Fin t → Fin q),
      Function.Injective f ∧ Function.Injective c ∧ Function.Injective g ∧
      Function.Injective b ∧ (Matrix.of (fun i j => F (g i) (b j))).det ≠ 0 ∧
      minorRatio F = |(Matrix.of (fun i j => F (f i) (c j))).det| /
        |(Matrix.of (fun i j => F (g i) (b j))).det| := by
  obtain ⟨_,r,f,c,hf,hc,eq₁⟩ := (mem_minorValues F _).mp (maxMinor_mem F)
  obtain ⟨pos,t,g,b,hg,hb,eq₂⟩ := (mem_minorValues F _).mp (minMinor_mem F)
  refine ⟨r,t,f,c,g,b,hf,hc,hg,hb,abs_pos.mp (eq₂.symm ▸ pos),?_⟩
  rw [eq₁,eq₂,minorRatio]

end
end XYSort
end

-- Solutions.SharedRows
section
namespace XYSort.Claim55
open Matrix Finset
variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {m q : ι → ℕ}
noncomputable def component (P : Matrix κ κ ℤ) (g e : κ → ℤ) :=
  ∑ j, (∑ t, (g t:ℝ) * (P.map (Int.cast : ℤ → ℝ))⁻¹ t j) * (e j:ℝ)

structure Shared (κ : Type) [Fintype κ] [DecidableEq κ]
    (F : ∀ i, Fin (m i) → Fin (q i) → ℝ) (L : ℕ) where
  P : Matrix κ κ ℤ
  unit : IsUnit (P.map (Int.cast : ℤ → ℝ))
  label : ι → ℕ
  unique : Function.Injective label
  G : ∀ i, Fin (m i) → κ → ℤ
  E : ∀ i, Fin (q i) → κ → ℤ
  R : ∀ i, Fin (m i) → Fin (q i) → ℤ
  bp : ∀ i j, (P i j).natAbs ≤ L
  bg : ∀ i j a, (G i j a).natAbs ≤ L
  be : ∀ i k a, (E i k a).natAbs ≤ L
  br : ∀ i j k, (R i j k).natAbs ≤ L
  entry : ∀ i j k, F i j k = (R i j k:ℝ) + component P (G i j) (E i k)
  upper : ∀ i h, label i < label h → ∀ j k, component P (G i j) (E h k) = 0

namespace Shared
variable {F : ∀ i, Fin (m i) → Fin (q i) → ℝ} {L : ℕ}
    (A : Shared κ F L) {r : ι → ℕ}
    (f : ∀ i, Fin (r i) → Fin (m i)) (c : ∀ i, Fin (r i) → Fin (q i))
abbrev Index (r : ι → ℕ) := Σ i, Fin (r i)

def left : Matrix (Index r) κ ℤ := Matrix.of fun x => A.G x.1 (f x.1 x.2)

def top : Matrix κ (Index r) ℤ := Matrix.of fun t x => - A.E x.1 (c x.1 x.2) t

variable [DecidableEq ι]
def localPart : Matrix (Index r) (Index r) ℤ :=
  Matrix.of fun x y => if h : x.1 = y.1 then
    A.R x.1 (f x.1 x.2) (h.symm ▸ (c y.1 y.2)) else 0

def augmented : Matrix (κ ⊕ Index r) (κ ⊕ Index r) ℤ :=
  fromBlocks A.P (A.top c) (A.left f) (A.localPart f c)

theorem augmented_bound (x y : κ ⊕ Index r) : (A.augmented f c x y).natAbs ≤ L := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact A.bp x y
    | inr y =>
      change (-A.E y.1 (c y.1 y.2) x).natAbs ≤ L
      rw [Int.natAbs_neg]
      exact A.be _ _ _
  | inr x =>
    cases y with
    | inl y => exact A.bg _ _ _
    | inr y =>
      change (A.localPart f c x y).natAbs ≤ L
      rw [localPart,of_apply]
      split
      · exact A.br _ _ _
      · exact Nat.zero_le _

omit [DecidableEq ι] in
theorem mul_entry (i h : ι) (j : Fin (r i)) (k : Fin (r h)) :
    (((A.left f).map (Int.cast : ℤ → ℝ) * (A.P.map (Int.cast : ℤ → ℝ))⁻¹) *
      (A.top c).map (Int.cast : ℤ → ℝ)) ⟨i,j⟩ ⟨h,k⟩ =
      -component A.P (A.G i (f i j)) (A.E h (c h k)) := by
  simp only [Matrix.mul_apply,left,top,Matrix.map_apply,of_apply,
    Int.cast_neg,mul_neg,sum_neg_distrib,component]

end Shared
end XYSort.Claim55
end

-- Solutions.SharedPivot
section
namespace XYSort.Claim55
open Matrix Finset
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {r : ι → ℕ}
noncomputable def schur {μ : Type} (P : Matrix κ κ ℤ)
    (E : Matrix κ μ ℤ) (G : Matrix μ κ ℤ) (R : Matrix μ μ ℤ) : Matrix μ μ ℝ :=
  R.map (Int.cast : ℤ → ℝ) - G.map (Int.cast : ℤ → ℝ) *
    (P.map (Int.cast : ℤ → ℝ))⁻¹ * E.map (Int.cast : ℤ → ℝ)

private def fiberEquiv (r : ι → ℕ) (i : ι) :
    Fin (r i) ≃ {a : Σ i, Fin (r i) // a.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun a := Fin.cast (congrArg r a.2) a.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    change j = i at h
    subst j
    rfl

/-- A lower triangular family indexed by arbitrary injective block labels.
The determinant formula includes empty diagonal blocks. -/
theorem blocks_det (S : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ)
    (label : ι → ℕ) (inj : Function.Injective label)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (diag : ∀ i x y, S ⟨i,x⟩ ⟨i,y⟩ = B i x y)
    (tri : ∀ i j, label i < label j → ∀ x y, S ⟨i,x⟩ ⟨j,y⟩ = 0) :
    S.det = ∏ i, (B i).det := by
  let : LinearOrder ι := LinearOrder.lift' (fun i => OrderDual.toDual (label i)) inj
  have upper : S.BlockTriangular Sigma.fst := by
    intro i j h
    exact tri i.1 j.1 h i.2 j.2
  refine upper.det_fintype.trans (prod_congr rfl ?_)
  intro i _
  rw [← det_submatrix_equiv_self (fiberEquiv r i)]
  congr 1
  ext x y
  exact diag i x y

/-- One Schur complement accounts for the pivot matrix common to all
blocks. In particular there is only one factor of det P in the identity. -/
theorem shared_det (P : Matrix κ κ ℤ) (u : IsUnit (P.map (Int.cast : ℤ → ℝ)))
    (E : Matrix κ (Σ i, Fin (r i)) ℤ) (G : Matrix (Σ i, Fin (r i)) κ ℤ)
    (R : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℤ)
    (label : ι → ℕ) (inj : Function.Injective label)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (diag : ∀ i x y, schur P E G R ⟨i,x⟩ ⟨i,y⟩ = B i x y)
    (tri : ∀ i j, label i < label j → ∀ x y, schur P E G R ⟨i,x⟩ ⟨j,y⟩ = 0) :
    ((Matrix.fromBlocks P E G R).det:ℝ) = (P.det:ℝ) * ∏ i, (B i).det := by
  let f := (Int.cast : ℤ → ℝ)
  let : Invertible (P.map f) := u.invertible
  have cast : (Matrix.fromBlocks P E G R).map f =
      Matrix.fromBlocks (P.map f) (E.map f) (G.map f) (R.map f) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [Int.cast_det, Int.cast_det, cast, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact congrArg (fun d => (P.map f).det * d) (blocks_det _ label inj B diag tri)

end XYSort.Claim55
end

-- Solutions.MinorWitness
section
namespace XYSort
open Matrix Finset
variable {m q : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
namespace NormalSolve
variable {n : ℕ} {H : ℝ}
theorem minorBits_iff (n t : ℕ) (D : ℝ) :
    minorBits n D ≤ ell n + t ↔ D ≤ 2^t := by
  rw [minorBits,Nat.add_le_add_iff_left,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
  simp

end NormalSolve
end XYSort
end

-- Solutions.MinorBitSum
section
namespace XYSort.Claim55
open Finset Matrix NormalSolve
theorem det_nat_bound {J : Type} [Fintype J] [DecidableEq J] {n w b : ℕ}
    (_hn : 2 ≤ n) (size : Fintype.card J ≤ n^w) (A : Matrix J J ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ n^b) : A.det.natAbs ≤ n^((w+b)*Fintype.card J) := by
  let N := Fintype.card J
  let absHom : ℤ →* ℕ :=
    { toFun := Int.natAbs, map_one' := Int.natAbs_one, map_mul' := Int.natAbs_mul }
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm J, ∏ _ : J, n^b := by
      apply sum_le_sum
      intro σ _
      rw [Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul]
      exact (map_prod absHom (fun i => A (σ i) i) univ).le.trans
        (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => ha (σ i) i))
    _ = N.factorial * (n^b)^N := by simp [Fintype.card_perm,N]
    _ ≤ (n^w)^N * (n^b)^N :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left size N))
    _ = _ := by rw [← mul_pow,← pow_add,← pow_mul]

variable {ι : Type} [Fintype ι]
/-- Rounding the logarithm up costs less than one extra bit per block. -/
private theorem factor_bound (x : ℝ) (hx : 1 ≤ x) :
    (2:ℝ)^(Nat.clog 2 ⌈x⌉₊) ≤ 2*x := by
  cases eq : Nat.clog 2 ⌈x⌉₊ with
  | zero => rw [pow_zero]; linarith
  | succ k =>
    have h : (2:ℝ)^k < x := by
      by_contra! le
      have t := (minorBits_iff 1 k x).mpr le
      rw [minorBits,eq] at t
      omega
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h.le (by norm_num)

theorem bit_sum (D : ι → ℝ) (n a : ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 1 ≤ D i) (h : ∏ i, D i ≤ (n:ℝ)^a) :
    ∑ i, minorBits n (D i) ≤ (2*Fintype.card ι + a)*ell n := by
  let N := Fintype.card ι
  have he : 1 ≤ ell n := (show 1 ≤ 2 by omega).trans (parameter_bounds hn).1
  have hn' : (n:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have hlog : (∑ i, Nat.clog 2 ⌈D i⌉₊) ≤ N + a*ell n := by
    apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
    calc
      _ = ∏ i, (2:ℝ)^Nat.clog 2 ⌈D i⌉₊ := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ i, 2 * D i := prod_le_prod (fun _ _ => by positivity) (fun i _ => factor_bound _ (hd i))
      _ = (2:ℝ)^N * ∏ i, D i := by rw [prod_mul_distrib,prod_const,card_univ]
      _ ≤ (2:ℝ)^N * (2^(ell n))^a :=
        mul_le_mul_of_nonneg_left (h.trans (pow_le_pow_left₀ (by positivity) hn' _)) (by positivity)
      _ = (2:ℝ)^(N+a*ell n) := by rw [← pow_mul,Nat.mul_comm (ell n),pow_add]
  simp only [minorBits,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  have : N ≤ N * ell n := Nat.le_mul_of_pos_right N he
  change N * ell n + _ ≤ (2*N+a)*ell n
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end XYSort.Claim55
end

-- Solutions.MinorProduct
section
namespace XYSort.Claim55
open Finset
theorem minor_product {ι : Type} [Fintype ι] [DecidableEq ι] {m q : ι → ℕ}
    (F : ∀ i, Fin (m i) → Fin (q i) → ℝ) (p : ℝ) (hp : p ≠ 0) (U : ℕ)
    (lift : ∀ (r : ι → ℕ) (f : ∀ i, Fin (r i) → Fin (m i))
        (c : ∀ i, Fin (r i) → Fin (q i)),
      (∀ i, Function.Injective (f i)) → (∀ i, Function.Injective (c i)) →
      ∃ z : ℤ, (z:ℝ) = p * ∏ i, (Matrix.of (fun j k => F i (f i j) (c i k))).det ∧
        z.natAbs ≤ U) :
    ∏ i, minorRatio (F i) ≤ (U:ℝ) := by
  choose r t f c g b h using fun i => minorRatio_attained (F i)
  let num := fun i => (Matrix.of (fun j k => F i (f i j) (c i k))).det
  let den := fun i => (Matrix.of (fun j k => F i (g i j) (b i k))).det
  obtain ⟨x,ex,hx⟩ := lift r f c (fun i => (h i).1) (fun i => (h i).2.1)
  obtain ⟨y,ey,_⟩ := lift t g b (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1)
  change (x:ℝ) = p * ∏ i, num i at ex
  change (y:ℝ) = p * ∏ i, den i at ey
  have ny : (y:ℝ) ≠ 0 := by
    rw [ey]
    exact mul_ne_zero hp (prod_ne_zero_iff.mpr fun i _ => (h i).2.2.2.2.1)
  have yr : (1:ℝ) ≤ |(y:ℝ)| := by
    have nz : y ≠ 0 := by exact_mod_cast ny
    have lb : 1 ≤ y.natAbs := Int.natAbs_pos.mpr nz
    have cast := Nat.cast_le (α := ℝ) |>.mpr lb
    rwa [Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] at cast
  have xr : |(x:ℝ)| ≤ (U:ℝ) := by
    have cast := Nat.cast_le (α := ℝ) |>.mpr hx
    rwa [Nat.cast_natAbs,Int.cast_abs] at cast
  calc
    ∏ i, minorRatio (F i) = ∏ i, |num i| / |den i| :=
      prod_congr rfl fun i _ => (h i).2.2.2.2.2
    _ = |(x:ℝ)| / |(y:ℝ)| := by
      rw [prod_div_distrib,← abs_prod,← abs_prod,ex,ey,abs_mul,abs_mul,
        mul_div_mul_left _ _ (abs_pos.mpr hp).ne']
    _ ≤ (U:ℝ) := (div_le_self (abs_nonneg _) yr).trans xr

end XYSort.Claim55
end

-- Solutions.SharedDeterminant
section
namespace XYSort.Claim55
open Matrix Finset NormalSolve
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m q : ι → ℕ} {F : ∀ i, Fin (m i) → Fin (q i) → ℝ} {n b w : ℕ}
namespace Shared
theorem sum_bound (A : Shared κ F (n^b)) (hn : 2 ≤ n)
    (size : Fintype.card κ + ∑ i, q i ≤ n^w) :
    (∑ i, minorBits n (minorRatio (F i))) ≤
      (2*Fintype.card ι+(w+b)*(Fintype.card κ+∑i, q i))*ell n := by
  apply bit_sum (fun i => minorRatio (F i)) n _ hn (fun i => one_le_minorRatio _)
  have hp : (A.P.det : ℝ) ≠ 0 := by
    rw [Int.cast_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp A.unit).ne_zero
  rw [← Nat.cast_pow]
  apply minor_product F (A.P.det:ℝ) hp
  intro r f c _ hf
  refine ⟨(A.augmented f c).det, ?_, ?_⟩
  · apply shared_det A.P A.unit (A.top c) (A.left f) (A.localPart f c)
      A.label A.unique (fun i => Matrix.of fun x y => F i (f i x) (c i y))
    · intro i x y
      rw [schur, Matrix.sub_apply, A.mul_entry f c]
      simp [localPart, A.entry]
    · intro i j lt x y
      have ne : i ≠ j := ne_of_apply_ne A.label lt.ne
      rw [schur, Matrix.sub_apply, A.mul_entry f c, A.upper i j lt]
      simp [localPart, ne]
  · have bound : Fintype.card (κ ⊕ Index r) ≤ Fintype.card κ + ∑ i, q i := by
      simp only [Index,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
      exact Nat.add_le_add_left (sum_le_sum fun i _ => by
        simpa using Fintype.card_le_of_injective (c i) (hf i)) _
    exact (det_nat_bound hn (bound.trans size) (A.augmented f c)
      (A.augmented_bound f c)).trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ bound))

end Shared
end XYSort.Claim55
end

-- Solutions.BlockEntries
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
variable {M q H n k a : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {t : Fin M} {j : A.P}
/-- On a diagonal block the pivot column agrees with the original
chronological expansion, including zero entries at later pivots. -/
theorem pivot_entry (h : Valid A n H k a good time g c)
    (he : A.block H t = A.coordBlock H (.inl j)) :
    (A.coeff H a c t (.inl j) : ℝ) = (A.α t j : ℝ) := by
  simp only [coeff, chosen, repCol, reduceCtorEq, ↓reduceIte, sum_const_zero,
    add_zero, Sum.inl.injEq, sum_ite_eq']
  split
  · rfl
  · rename_i hj
    have hlt : t < j.val := by
      by_contra! hle
      exact hj (mem_filter.mpr ⟨mem_univ _, (blockNo_eq (h.mono hle)).mp he.symm⟩)
    rw [h.basis.causal _ _ (.inr hlt)]

/-- No pivot from a strictly later block can contribute. -/
theorem pivot_zero (h : Valid A n H k a good time g c)
    (hlt : A.block H t < A.coordBlock H (.inl j)) :
    A.α t j = 0 := by
  apply h.basis.causal _ _ ∘ Or.inr
  exact lt_of_not_ge (fun hle => hlt.not_ge (blockNo_mono _ (h.mono hle)))

/-- Representative columns aggregate integer gap coefficients. Each gap
can contribute at most once in each round. -/
theorem nonpivot_entry (A : Plan M G) {x : A.Coord}
    (hx : ∀ j : A.P, x ≠ Sum.inl j) (hc : Forest.mass (c t) ≤ n^4) :
    ∃ z : ℤ, (A.coeff H a c t x : ℝ) = z ∧ z.natAbs ≤ a*n^4 := by
  refine ⟨∑ i ∈ A.gapTerms H t, ∑ r ∈ range a,
    if A.chosen i r = x then c t (A.e i) else 0, ?_, ?_⟩
  · have hne (j : A.P) : Sum.inl j ≠ x := (hx j).symm
    simp only [coeff, hne, ↓reduceIte, sum_const_zero, zero_add, Rat.cast_sum,
      apply_ite Rat.cast, Rat.cast_intCast, Rat.cast_zero, Int.cast_sum,
      apply_ite Int.cast, Int.cast_zero]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ A.gapTerms H t, ∑ _r ∈ range a, (c t (A.e i)).natAbs := by
      refine sum_le_sum fun i _ => (Int.natAbs_sum_le _ _).trans ?_
      refine sum_le_sum fun r _ => ?_
      split <;> simp
    _ = a * ∑ i ∈ A.gapTerms H t, (c t (A.e i)).natAbs := by simp [mul_sum]
    _ ≤ a * ∑ i, (c t (A.e i)).natAbs :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    _ ≤ a * n^4 := by
      rw [A.e.sum_comp (fun i => (c t i).natAbs)]
      exact Nat.mul_le_mul_left _ hc

end XYSort.Blocks.Plan
end

-- Solutions.IntegerPivot
section
namespace XYSort.Blocks
open Matrix Finset
/-- The pivot matrix uses the same selected columns at every time.
Multiplying the restricted row by its inverse gives the coefficients α. -/
theorem pivot_inverse {m q : ℕ} {P : Finset (Fin m)} {good : Finset (Fin m)}
    {g : Fin m → Fin q → ℤ} {α : Fin m → Fin m → ℚ}
    (h : PivotBasis (ratRows g) good P α) :
    ∃ c : P → Fin q,
      let U := Matrix.of (fun i j : P => (g i (c j):ℝ))
      IsUnit U ∧ ∀ t ∈ good, ∀ j : P,
        (∑ k : P, (g t (c k):ℝ) * U⁻¹ k j) = (α t j:ℝ) := by
  obtain ⟨C,hC,T,applyT,applyGood⟩ := h.square_columns
  let e : P ≃ C := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hC.symm)
  let c : P → Fin q := fun k => e k
  let U := Matrix.of (fun i j : P => (g i (c j):ℝ))
  let b (j : P) : P → ℚ := Pi.single j 1
  let V : Matrix P P ℝ := Matrix.of fun k j => (T (b j) (e k):ℝ)
  have move (t : Fin m) (j : P) :
      (∑ k : P, (g t (c k):ℝ) * V k j) =
        ((∑ i : C, ratRows g t i * T (b j) i : ℚ):ℝ) := by
    rw [Rat.cast_sum]
    simpa only [Rat.cast_mul,ratRows,Rat.cast_intCast,c,V,of_apply] using
      e.sum_comp (fun i : C => (g t i:ℝ) * (T (b j) i:ℝ))
  have right : U * V = 1 := by
    ext i j
    rw [mul_apply,one_apply]
    change (∑ k : P, (g i (c k):ℝ) * V k j) = _
    rw [move,applyT]
    by_cases hij : i = j <;> simp [b,hij]
  refine ⟨c,(isUnit_iff_isUnit_det U).mpr (isUnit_det_of_right_inverse right),?_⟩
  intro t ht j
  change (∑ k : P, (g t (c k):ℝ) * U⁻¹ k j) = _
  rw [inv_eq_right_inv right,move,applyGood _ _ ht]
  simp [b,Pi.single_apply]

end XYSort.Blocks
end

-- Solutions.PlanMinorBound
section
namespace XYSort.Blocks
open Finset Matrix NormalSolve Claim55
open scoped Classical
variable {M q H n k a b w : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
noncomputable def Plan.sampleMatrix (A : Plan M G) (H a : ℕ) (L : ι → ℕ)
    (c : Fin M → G → ℤ) (rows : ∀ i, Fin (m i) → Fin M) (i : ι) (x : Fin (m i))
    (y : Fin (A.cols H a (L i)).card) : ℝ :=
  A.matrix H a (L i) c (rows i x) y

theorem Valid.minor_bound (h : Valid A n H k a good time g c)
    (hn : 2 ≤ n) (L : ι → ℕ) (inj : Function.Injective L)
    (rows : ∀ i, Fin (m i) → Fin M) (hr : ∀ i j, rows i j ∈ good)
    (lab : ∀ i j, A.block H (rows i j) = L i)
    (hg : ∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^b)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (ha : a*n^4 ≤ n^b)
    (size : A.P.card + ∑ i, (A.cols H a (L i)).card ≤ n^w) :
    (∑ i, minorBits n (minorRatio (A.sampleMatrix H a L c rows i))) ≤
      (2*Fintype.card ι+(w+b)*(A.P.card+∑ i, (A.cols H a (L i)).card))*ell n := by
  obtain ⟨d,u,eval⟩ := pivot_inverse h.basis
  let P := Matrix.of fun j t : A.P => g j (d t)
  let raw := fun t (j : A.P) => g t (d j)
  let col (i : ι) (y : Fin (A.cols H a (L i)).card) :=
    ((A.index H a (L i)).symm y).val
  have loc (i y) : A.coordBlock H (col i y) = L i :=
    A.coordBlock_eq ((A.index H a (L i)).symm y).property
  let sel (x : A.Coord) (j : A.P) : ℤ := if x = Sum.inl j then 1 else 0
  have pivot (t) (ht : t ∈ good) (p : A.P) :
      component P (raw t) (sel (.inl p)) = (A.α t p : ℝ) := by
    unfold component
    simp only [sel, Sum.inl.injEq, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    exact eval t ht p
  have empty (t) (x : A.Coord) (hx : ∀ p, x ≠ Sum.inl p) :
      component P (raw t) (sel x) = 0 := by
    simp [component,sel,hx]
  have localZ (i x y) : ∃ z : ℤ, z.natAbs ≤ n^b ∧
      A.sampleMatrix H a L c rows i x y =
        (z:ℝ) + component P (raw (rows i x)) (sel (col i y)) := by
    change (∃ z : ℤ, z.natAbs ≤ n^b ∧
      (A.coeff H a c (rows i x) (col i y):ℝ) = _)
    by_cases hh : ∃ p, col i y = Sum.inl p
    · obtain ⟨p,he⟩ := hh
      refine ⟨0,Nat.zero_le _,?_⟩
      rw [he,Int.cast_zero,zero_add,pivot _ (hr i x)]
      apply Plan.pivot_entry h
      rw [← he,loc,lab]
    · have hx := not_exists.mp hh
      obtain ⟨z,eq,hz⟩ := A.nonpivot_entry (H:=H) (a:=a) hx (hc _ (hr i x))
      exact ⟨z,hz.trans ha,by rw [empty _ _ hx,add_zero,eq]⟩
  choose R br e using localZ
  have upper (i j) (lt : L i < L j) (x y) :
      component P (raw (rows i x)) (sel (col j y)) = 0 := by
    by_cases hh : ∃ p, col j y = Sum.inl p
    · obtain ⟨p,he⟩ := hh
      have hh : A.block H (rows i x) < A.coordBlock H (.inl p) := by
        rw [← he,loc,lab]
        exact lt
      rw [he,pivot _ (hr i x),Plan.pivot_zero h hh,Rat.cast_zero]
    · exact empty _ _ (not_exists.mp hh)
  let D : Shared A.P (A.sampleMatrix H a L c rows) (n^b) := {
    P := P
    unit := u
    label := L
    unique := inj
    G := fun i x => raw (rows i x)
    E := fun i y => sel (col i y)
    R := R
    bp := fun i j => hg _ (h.basis.subset i.property) (d j)
    bg := fun i x j => hg _ (hr i x) (d j)
    be := by
      intro i y j
      unfold sel
      split
      · exact Nat.one_le_pow _ _ (by omega)
      · exact Nat.zero_le _
    br := br
    entry := e
    upper := upper }
  simpa only [Fintype.card_coe] using D.sum_bound (w:=w) hn (by
    rw [Fintype.card_coe]; exact size)

end XYSort.Blocks
end

-- Solutions.TotalCols
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
theorem total_cols {M : ℕ} {G : Type} [Fintype G] (A : Plan M G) (H a : ℕ)
    {ι : Type*} [Fintype ι] (L : ι → ℕ) (inj : Function.Injective L) :
    (∑ i, (A.cols H a (L i)).card) ≤ A.P.card + a * Fintype.card G := by
  have hdisj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => A.cols H a (L i)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (inj ((A.coordBlock_eq hi).symm.trans (A.coordBlock_eq hj)))
  let piv : Finset A.Coord := (univ : Finset A.P).image Sum.inl
  let gaps (r : ℕ) := (univ : Finset (Listed A.m)).image (fun x => A.repCol x.1 r x.2)
  have sub : (univ.biUnion fun i => A.cols H a (L i)) ⊆ piv ∪ (range a).biUnion gaps := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hx with hp | hg
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ j))
    obtain ⟨b,_,hg⟩ := mem_biUnion.mp hg
    obtain ⟨r,hr,hg⟩ := mem_biUnion.mp hg
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨⟨b,j⟩,mem_univ _,rfl⟩⟩)
  rw [← card_biUnion hdisj]
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  refine Nat.add_le_add (card_image_le.trans ?_) (card_biUnion_le.trans ?_)
  · rw [card_univ,Fintype.card_coe]
  calc
    _ ≤ ∑ _r ∈ range a, Fintype.card G := by
      refine sum_le_sum fun r _ => card_image_le.trans ?_
      rw [card_univ,Fintype.card_congr A.e]
    _ = _ := by simp

end XYSort.Blocks.Plan
end

-- Solutions.MixedCompress
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ}
variable (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M))
/-- Integer evaluation of each expression on the two sets of retained coordinates. -/
noncomputable def raw (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ)
    (p : Input n) : ℤ :=
  (∑ j, Φ p (.inl (coordOf U j)) * u j) + ∑ j : G, Φ p (.inr j.val) * d j

theorem raw_difference (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ)
    (i : Fin M) :
    let x := fun j => raw Φ U G u d (false,j)
    let y := fun j => raw Φ U G u d (true,j)
    Forest.eval (fun j => (u j:ℝ)) (compactInputs P Q Φ U i) +
      Forest.eval (fun j => (d j:ℝ)) (compactGaps P Q Φ G i) =
      (val x y (P i) : ℝ) - (val x y (Q i) : ℝ) := by
  simp only [Forest.eval,compactInputs,compactGaps,row,Pi.add_apply,Pi.sub_apply,
    val,raw,Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_mul,
    sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  ring

end XYSort.Cross
end

-- Solutions.SolverSize
section
namespace XYSort.Family
open NormalSolve
variable {M n w : ℕ}
theorem solverSize_log (D : Family M) (i : Fin D.ℓ)
    (hn : 32 ≤ n) (hq : D.q i ≤ n^w) :
    ell (D.solverSize n i) ≤ (w+4)*ell n := by
  let K := 2^ell n
  have hnK : n ≤ K :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have hell : ell n ≤ K := (Nat.lt_two_pow_self).le
  obtain ⟨hp,_,_,h4⟩ := rootCeil_bounds (n := n) (p := 1000) (by omega) (by decide)
  have hK : Hpar n ≤ K :=
    (show rootCeil n 1000 ≤ rootCeil n 1000 ^ 4 by
      simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 4)).trans (h4.trans hnK)
  have hbase : K ≤ K^(w+3) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < K) (by omega : 1 ≤ w+3)
  have hsample : blockSampleCount n (D.q i) (Hpar n) ≤ K^(w+3) := by
    calc
      _ ≤ K^w * K * K^2 := Nat.mul_le_mul
        (Nat.mul_le_mul (hq.trans (Nat.pow_le_pow_left hnK w)) hK) (Nat.pow_le_pow_left hell 2)
      _ = _ := by rw [← pow_succ,← pow_add]
  have hs : D.solverSize n i ≤ K^(w+3) := by
    unfold solverSize
    omega
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  calc
    _ ≤ K*K^(w+3) := Nat.mul_le_mul (by omega) hs
    _ = K^(w+4) := by rw [pow_succ' K (w+3)]
    _ = _ := by rw [Nat.mul_comm (w+4),pow_mul]

theorem solverBits_le (D : Family M) (y : D.Tape n) (i : Fin D.ℓ)
    (hn : 32 ≤ n) (hq : D.q i ≤ n^w) :
    D.solverBits y i ≤ minorBits n (minorRatio (D.sampled y i)) + (w+3)*ell n := by
  have hs := D.solverSize_log i hn hq
  rw [show w+4 = w+3+1 by omega,Nat.add_mul,one_mul] at hs
  unfold solverBits minorBits
  omega

end XYSort.Family
end

-- Solutions.FamilyMinors
section
namespace XYSort.Family
open Finset Blocks NormalSolve
variable {M q n H k a b w : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {D : Family M}
theorem OfPlan.count (plan : D.OfPlan A n H a good c) :
    (∑ i, D.q i) ≤ A.P.card + a * Fintype.card G := by
  obtain ⟨l,R,rfl⟩ := plan
  exact A.total_cols H a R.id R.inj

theorem OfPlan.precision (plan : D.OfPlan A n H a good c)
    (h : Valid A n H k a good time g c)
    (hn : 32 ≤ n) (hg : ∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^b)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4) (ha : a*n^4 ≤ n^b)
    (size : 2*q + a * Fintype.card G ≤ n^w) (y : D.Tape n) :
    (∑ i, D.solverBits y i) ≤
      ((w+5)*D.ℓ + (w+b)*(A.P.card + ∑ i, D.q i))*ell n := by
  have total : A.P.card + ∑ i, D.q i ≤ n^w := by
    have := plan.count
    have := h.basis.size
    omega
  have minor : (∑ i, minorBits n (minorRatio (D.sampled y i))) ≤
      (2*D.ℓ + (w+b)*(A.P.card + ∑ i, D.q i))*ell n := by
    obtain ⟨l,R,rfl⟩ := plan
    let rows := fun (i : Fin l) (x : Fin (blockSampleCount n (A.cols H a (R.id i)).card (Hpar n))) =>
      R.row i (y i x)
    have hr : ∀ i j, rows i j ∈ good := fun i j => (mem_sdiff.mp (R.mem i (y i j))).1
    have lab : ∀ i j, A.block H (rows i j) = R.id i := fun i j => R.label i (y i j)
    have z := h.minor_bound (by omega) R.id R.inj rows hr lab hg hc ha total
    rw [Fintype.card_fin] at z
    exact z
  calc
    _ ≤ ∑ i, (minorBits n (minorRatio (D.sampled y i)) + (w+3)*ell n) := by
      refine sum_le_sum fun i _ => D.solverBits_le y i hn ?_
      have elem : D.q i ≤ ∑ j, D.q j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      apply (Nat.add_le_add_right minor _).trans_eq
      ring

end XYSort.Family
end

-- Solutions.PlanSizes
section
namespace XYSort
open Finset
/-- Coefficient and dimension bounds for the original integer rows of a
comparison plan. The last bound counts the pivot columns twice, once in
the common pivot matrix and once among the block columns. -/
theorem plan_sizes {n M q : ℕ} {G : Type} [Fintype G]
    {good : Finset (Fin M)} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
    (hn : 4096 ≤ n) (size : q + Fintype.card G < n^50)
    (mass : ∀ i ∈ good, Forest.mass (g i) + Forest.mass (c i) ≤ n^4) :
    (∀ i ∈ good, ∀ j, (g i j).natAbs ≤ n^50) ∧
    (∀ i ∈ good, Forest.mass (c i) ≤ n^4) ∧
    digitRounds*n^4 ≤ n^50 ∧
    2*q + digitRounds*Fintype.card G ≤ n^51 := by
  have hpos : 0 < n := by omega
  have ha : digitRounds ≤ n := (by decide : digitRounds ≤ 4096).trans hn
  refine ⟨?_,fun i hi => (Nat.le_add_left _ _).trans (mass i hi),?_,?_⟩
  · intro i hi j
    have he : (g i j).natAbs ≤ Forest.mass (g i) :=
      single_le_sum (f := fun k => (g i k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact he.trans (((Nat.le_add_right _ _).trans (mass i hi)).trans
      (Nat.pow_le_pow_right hpos (by decide : 4 ≤ 50)))
  · calc
      digitRounds*n^4 ≤ n*n^4 := Nat.mul_le_mul_right _ ha
      _ = n^5 := (pow_succ' n 4).symm
      _ ≤ n^50 := Nat.pow_le_pow_right hpos (by decide)
  · calc
      2*q + digitRounds*Fintype.card G ≤ n*q + n*Fintype.card G :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ ha)
      _ = n*(q + Fintype.card G) := (Nat.mul_add _ _ _).symm
      _ ≤ n*n^50 := Nat.mul_le_mul_left _ size.le
      _ = n^51 := (pow_succ' n 50).symm

end XYSort
end

-- Solutions.SourceLinear
section
namespace XYSort.Cross
open Filter
private theorem root_eighth {n p : ℕ} (hn : 256 ≤ n) (hp : 16 ≤ p) :
    rootCeil n p ^ 8 ≤ n := by
  have ht := (rootCeil_bounds (by omega : 16 ≤ n) (by omega : 8 ≤ p)).2.2.1
  by_cases u : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left u 8).trans hn
  have e : 2 ≤ rootCeil n p - 1 := by omega
  calc
    _ ≤ (2*(rootCeil n p-1))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((rootCeil n p-1)*(rootCeil n p-1))^8 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
    _ = (rootCeil n p-1)^16 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans ht.le

/-- The light and heavy contributions to the source budget are each at most
    n for all sufficiently large n. -/
theorem source_two_le : ∀ᶠ n : ℕ in atTop, sourceLimit n ≤ 2*n := by
  filter_upwards [eventually_ge_atTop 256, eventually_polylog (160^4*16) 8 (by positivity),
    eventually_polylog 256 2 (by positivity)] with n hn hp hs
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl := Nat.log_le_clog 2 (4*n)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount; omega
  obtain ⟨hr1, _, hr2⟩ := lightR_range (show 0 < n by omega)
  have hh : Hpar n ^ 8 ≤ n := root_eighth hn (by decide : 16 ≤ 1000)
  have vol : volumeLimit n ≤ n := by
    unfold volumeLimit
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ ≤ (32*(5*ell n)*ell n*lightR n*(Hpar n)^2)^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)))) _
      _ = (160^4*(ell n)^8)*((lightR n)^2)^2*(Hpar n)^8 := by ring
      _ ≤ (160^4*(ell n)^8)*(4*n)^2*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 _)) hh
      _ = ((160^4*16)*(ell n)^8)*n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hp
      _ = n^4 := by ring
  have sm : 8 * Nat.log 2 (4*n) ≤ lightR n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ (16*ell n)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 256*(ell n)^2 := by ring
      _ ≤ n := hs
      _ ≤ _ := hr1
  have hdiv : 8*n*Nat.log 2 (4*n) / lightR n ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < lightR n from Nat.succ_pos _)
    exact (Nat.div_mul_le_self _ _).trans (by
      rw [Nat.mul_comm 8, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ sm)
  unfold sourceLimit
  omega

end XYSort.Cross
end

-- Solutions.EncodedSize
section
namespace XYSort.Cross
open Finset Filter Signed Blocks
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
  {D : HeavyData n M K} {X : RoundTape n} {F : Family M}
theorem Encoded.precision (enc : Encoded P Q X D F)
    (hn : 4096 ≤ n) (hs : sourceLimit n ≤ 2*n) (red : F.Reduces P Q) :
    (∑ i, F.q i) ≤ 30002*n ∧ F.ℓ ≤ 30002*n ∧
    ∀ y : F.Tape n, (∑ i, F.solverBits y i) ≤ 5000000*n*ell n := by
  obtain ⟨good,G,Φ,sys,A,h,plan⟩ := enc
  have p : A.P.card ≤ 2*n := h.basis.size.trans (sys.inputCount.le.trans hs)
  have v : (∑ i, F.q i) ≤ 30002*n := by
    apply plan.count.trans
    rw [Fintype.card_coe,digitRounds]
    have := sys.gapCount
    omega
  have count : F.ℓ ≤ ∑ i, F.q i := by
    simpa using (sum_le_sum (s := univ) (f := fun _ => (1 : ℕ)) (g := F.q) (fun i _ => red.colpos i))
  refine ⟨v,count.trans v,?_⟩
  intro y
  obtain ⟨hg,hc,ha,hw⟩ := plan_sizes hn sys.size sys.mass
  apply (plan.precision h (by omega) hg hc ha hw y).trans
  apply Nat.mul_le_mul_right
  omega

end XYSort.Cross
end

-- Solutions.BoundedModel
section
namespace XYSort.Cross
open Finset Signed
variable {n M K L : ℕ}
/-- The unshifted expressions are sums over fewer than n^50 retained
coordinates, with coefficients bounded by their row mass. -/
theorem raw_bound (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M)) (u : Fin U.card → ℤ) (d : G → ℤ)
    (hm : ∀ i, Forest.mass (Φ i) ≤ n^4) (hs : U.card + Fintype.card G < n^50)
    (hu : ∀ i, (u i).natAbs ≤ 2^L) (hd : ∀ i, (d i).natAbs ≤ 2^L) (p : Input n) :
    (raw Φ U G u d p).natAbs ≤ n^54 * 2^L := by
  have coeff (x) : (Φ p x).natAbs ≤ n^4 :=
    (single_le_sum (f := fun k => (Φ p k).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_univ x)).trans (hm p)
  have sum_bound {I : Type} [Fintype I] (f : I → MixedCoord n M K) (r : I → ℤ)
      (hr : ∀ i, (r i).natAbs ≤ 2^L) :
      (∑ i, Φ p (f i) * r i).natAbs ≤ Fintype.card I * (n^4 * 2^L) := by
    apply (Int.natAbs_sum_le _ _).trans
    have h (i : I) (_ : i ∈ univ) : (Φ p (f i) * r i).natAbs ≤ n^4 * 2^L := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (coeff _) (hr _)
    simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum h
  have h := sum_bound (fun i => .inl (coordOf U i)) u hu
  rw [Fintype.card_fin] at h
  unfold raw
  apply (Int.natAbs_add_le _ _).trans
  apply (Nat.add_le_add h (sum_bound (fun i => .inr i.val) d hd)).trans
  rw [← Nat.add_mul]
  calc
    _ ≤ n^50 * (n^4 * 2^L) := Nat.mul_le_mul_right _ hs.le
    _ = _ := by rw [← Nat.mul_assoc,← pow_add]

private theorem model_size (hn : 16 ≤ n) (x y : Fin n → ℤ)
    (hx : ∀ j, (x j).natAbs ≤ n^54 * 2^L) (hy : ∀ j, (y j).natAbs ≤ n^54 * 2^L)
    (p : Cell n) :
    (val (modelA x) (modelB y) p).natAbs < 2^(L + 100*ell n) := by
  let B := n^54 * 2^L
  have off (z : Fin n → ℤ) (hz : ∀ j, (z j).natAbs ≤ B) :
      (offset z).natAbs ≤ B := by
    rw [offset,Int.natAbs_natCast]
    exact Finset.sup_le (fun j _ => hz j)
  have trans : (val x y p + offset x + offset y).natAbs ≤ 4*B := by
    have h := (Int.natAbs_add_le (x p.1) (y p.2)).trans
      (Nat.add_le_add (hx p.1) (hy p.2))
    have hh := (Int.natAbs_add_le (val x y p) (offset x)).trans (Nat.add_le_add h (off x hx))
    apply ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hh (off y hy))).trans
    change B+B+B+B ≤ 4*B
    omega
  have hn' : 0 < n := by omega
  have hb : 0 < B := by unfold B; positivity
  have hs : ((n:ℤ)^2+1).natAbs ≤ n^2+n^2 := by
    rw [show (n:ℤ)^2+1 = ((n^2+1 : ℕ) : ℤ) by push_cast; rfl,Int.natAbs_natCast]
    exact Nat.add_le_add_left (Nat.one_le_pow 2 n hn') _
  have hpow : n ≤ 2^ell n :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  rw [model_val]
  apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul trans hs) (lexCode_bound p))
  calc
    4*B*(n^2+n^2) + n^2 ≤ 4*B*(n^2+n^2) + B*n^2 :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hb) _
    _ = 9*(B*n^2) := by ring
    _ < n*(B*n^2) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = 2^L * n^57 := by unfold B; ring
    _ ≤ 2^L * n^100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn' (by decide))
    _ ≤ 2^L * (2^ell n)^100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow _)
    _ = _ := by rw [← pow_mul,Nat.mul_comm (ell n),pow_add]

/-- Integer assignments yield nonnegative model lists with distinct sums,
retaining every satisfied comparison. Translation, scaling and lexicographic
tie-breaking together cost at most 100 ell n additional bits. -/
theorem model_lists_bounded (P Q : Fin M → IndexPair n)
    (Φ : Input n → MixedCoord n M K → ℤ) (U : Finset (Source n K)) (G : Finset (Fin M))
    (u : Fin U.card → ℤ) (d : G → ℤ) (hn : 16 ≤ n)
    (hm : ∀ i, Forest.mass (Φ i) ≤ n^4) (hs : U.card + Fintype.card G < n^50)
    (hu : ∀ i, (u i).natAbs ≤ 2^L) (hd : ∀ i, (d i).natAbs ≤ 2^L) :
    ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
      (∀ p, (val A B p).natAbs < 2^(L+100*ell n)) ∧
      ∀ i, 0 < Forest.eval (fun j => (u j:ℝ)) (compactInputs P Q Φ U i) +
        Forest.eval (fun j => (d j:ℝ)) (compactGaps P Q Φ G i) →
        sumRank A B (Q i) < sumRank A B (P i) := by
  let x := fun j => raw Φ U G u d (false,j)
  let y := fun j => raw Φ U G u d (true,j)
  have h := raw_bound Φ U G u d hm hs hu hd
  refine ⟨modelA x,modelB y,model_nonneg x y,model_injective x y,
    model_size hn x y (fun j => h (false,j)) (fun j => h (true,j)),?_⟩
  intro i hi
  rw [raw_difference,sub_pos] at hi
  apply (sumRank_lt_iff _ _ _ _).mpr
  left
  apply model_strict
  apply (sumRank_lt_iff _ _ _ _).mpr
  exact .inl (Int.cast_lt.mp hi)

end XYSort.Cross
end

-- Solutions.PivotHeight
section
namespace XYSort.Blocks
open Matrix
/-- Bit bound for the common denominator and all numerator entries of
the pivot inverse. Replacing a row by a unit vector preserves the entry
bound, so the same determinant estimate applies to every cofactor. -/
theorem pivot_height {κ : Type} [Fintype κ] [DecidableEq κ] {n q : ℕ}
    (hn : 2 ≤ n) (hκ : Fintype.card κ ≤ q) (hq : q ≤ n^50)
    (U : Matrix κ κ ℤ) (hu : ∀ i j, (U i j).natAbs ≤ n^50) :
    U.det.natAbs ≤ 2^(100*q*ell n) ∧
    ∀ i j, (U.adjugate i j).natAbs ≤ 2^(100*q*ell n) := by
  have hpow : n ≤ 2^ell n :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have bound (A : Matrix κ κ ℤ) (hA : ∀ i j, (A i j).natAbs ≤ n^50) :
      A.det.natAbs ≤ 2^(100*q*ell n) := by
    calc
      A.det.natAbs ≤ n^(100*Fintype.card κ) :=
        Claim55.det_nat_bound hn (hκ.trans hq) A hA
      _ ≤ n^(100*q) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 100 hκ)
      _ ≤ (2^ell n)^(100*q) := Nat.pow_le_pow_left hpow _
      _ = _ := by rw [← pow_mul,Nat.mul_comm (ell n)]
  refine ⟨bound U hu,?_⟩
  intro i j
  rw [adjugate_apply]
  apply bound
  intro k l
  rw [updateRow_apply,Pi.single_apply]
  split
  · split
    · exact Nat.one_le_pow _ _ (by omega)
    · exact Nat.zero_le _
  · exact hu k l

end XYSort.Blocks
end

-- Solutions.BoundedPivot
section
namespace XYSort.Blocks
open Finset Matrix
private theorem signed_adjugate {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ ℤ) (hu : IsUnit (U.map (Int.cast : ℤ → ℝ))) (i j : κ) :
    ((U.det.sign * U.adjugate i j : ℤ) : ℝ) =
      (U.det.natAbs : ℝ) * (U.map (Int.cast : ℤ → ℝ))⁻¹ i j := by
  let A := U.map (Int.cast : ℤ → ℝ)
  have hd : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hu
  have he : A.adjugate = A.det • A⁻¹ := by
    rw [A.nonsing_inv_apply hd, smul_smul, hd.mul_val_inv, one_smul]
  have ha : (U.adjugate i j : ℝ) = A.det * A⁻¹ i j := by
    have e : (U.adjugate i j : ℝ) = A.adjugate i j :=
      congrArg (fun X : Matrix κ κ ℝ => X i j) ((Int.castRingHom ℝ).map_adjugate U)
    rw [e, he, Matrix.smul_apply, smul_eq_mul]
  rw [Int.cast_mul, ha, ← mul_assoc, show A.det = (U.det : ℝ) from (Int.cast_det U).symm,
    ← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]

private theorem lift_size {n q p L : ℕ} (hp : p ≤ q) (hq : q ≤ n^50) :
    p * (p * (2^(100*q*ell n) * 2^L)) ≤ 2^(L+200*(q+1)*ell n) := by
  have hn : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have h : p ≤ 2^(50*ell n) := by
    rw [Nat.mul_comm, pow_mul]
    exact (hp.trans hq).trans (Nat.pow_le_pow_left hn _)
  apply (Nat.mul_le_mul h (Nat.mul_le_mul_right _ h)).trans
  rw [← pow_add, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [Nat.add_comm q 1, Nat.mul_add, Nat.add_mul, Nat.mul_assoc 100 q, Nat.mul_assoc 200 q]
  omega

theorem lift_bounded {M q n L : ℕ} {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
    (h : PivotBasis (ratRows g) good P α) (hn : 2 ≤ n) (hq : q ≤ n^50)
    (hg : ∀ i ∈ good, ∀ j, (g i j).natAbs ≤ n^50)
    (v : P → ℤ) (hv : ∀ i, (v i).natAbs ≤ 2^L) :
    ∃ (s : ℤ) (u : Fin q → ℤ), 0 < s ∧ s.natAbs ≤ 2^(200*(q+1)*ell n) ∧
      (∀ i, (u i).natAbs ≤ 2^(L+200*(q+1)*ell n)) ∧ ∀ t ∈ good,
      Forest.eval (fun i => (u i : ℝ)) (g t) =
        (s:ℝ) * ∑ j : P, (α t j : ℝ) * (v j : ℝ) := by
  obtain ⟨c,hu,eval⟩ := pivot_inverse h
  let U := Matrix.of (fun i j : P => g i (c j))
  let A := U.map (Int.cast : ℤ → ℝ)
  have unit : IsUnit A := hu
  have nz : U.det ≠ 0 := by
    have nz' : (U.det : ℝ) ≠ 0 := by
      rw [Int.cast_det]
      exact ((isUnit_iff_isUnit_det A).mp unit).ne_zero
    exact fun e => nz' (by rw [e,Int.cast_zero])
  have hp : Fintype.card P ≤ q := by rw [Fintype.card_coe]; exact h.size
  obtain ⟨det,cof⟩ := pivot_height hn hp hq U (fun i j => hg _ (h.subset i.property) (c j))
  let z (k : P) := ∑ j : P, U.det.sign * U.adjugate k j * v j
  let u (i : Fin q) := ∑ k : P, if c k = i then z k else 0
  refine ⟨U.det.natAbs,u,Nat.cast_pos.mpr (Int.natAbs_pos.mpr nz),?_,?_,?_⟩
  · rw [Int.natAbs_natCast]
    exact det.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
  · have hz (k : P) : (z k).natAbs ≤ Fintype.card P * (2^(100*q*ell n) * 2^L) := by
      apply (Int.natAbs_sum_le _ _).trans
      calc
        _ ≤ ∑ _j : P, 2^(100*q*ell n) * 2^L := by
          refine sum_le_sum fun j _ => ?_
          rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_sign_of_ne_zero nz,one_mul]
          exact Nat.mul_le_mul (cof k j) (hv j)
        _ = _ := by rw [sum_const,card_univ,smul_eq_mul]
    intro i
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _k : P, Fintype.card P * (2^(100*q*ell n) * 2^L) := by
        refine sum_le_sum fun k _ => ?_
        split
        · exact hz k
        · exact Nat.zero_le _
      _ ≤ _ := by
        rw [sum_const,card_univ,smul_eq_mul]
        exact lift_size hp hq
  · intro t ht
    have hz (k : P) : (z k : ℝ) = (U.det.natAbs : ℝ) * ∑ j : P, A⁻¹ k j * (v j : ℝ) := by
      unfold z
      rw [Int.cast_sum,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [Int.cast_mul,signed_adjugate U unit,mul_assoc]
    rw [Int.cast_natCast]
    calc
      _ = ∑ k : P, (g t (c k):ℝ) * (z k:ℝ) := by
        simp only [Forest.eval,u,Int.cast_sum,apply_ite Int.cast,Int.cast_zero,mul_sum,
          mul_ite,mul_zero]
        rw [sum_comm]
        simp
      _ = (U.det.natAbs:ℝ) * ∑ j : P, (∑ k : P, (g t (c k):ℝ) * A⁻¹ k j) * (v j:ℝ) := by
        simp_rw [hz, mul_left_comm (g t _:ℝ) (U.det.natAbs:ℝ), ← mul_sum]
        congr 1
        simp only [mul_sum,sum_mul,mul_assoc]
        rw [sum_comm]
      _ = _ := by
        congr 1
        exact sum_congr rfl fun j _ => congrArg (fun a : ℝ => a * (v j:ℝ)) (eval t ht j)

end XYSort.Blocks
end

-- Solutions.ExtendBound
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
variable {M n H a l : ℕ} {G : Type} {good : Finset (Fin M)}
/-- Place the integer solutions in their own blocks and use zero elsewhere.
Summing representative values over at most 4096 rounds adds at most twelve
bits to the bound for each block. -/
theorem extend_bound (A : Plan M G) (ha : a ≤ 4096)
    (R : RowPartition (A.kept n H good) (A.block H) l)
    (x : ∀ i, Fin (A.cols H a (R.id i)).card → ℤ) (L : Fin l → ℕ)
    (hx : ∀ i j, (x i j).natAbs ≤ 2^(L i)) :
    ∃ (r : ℕ → ℕ) (V : A.Coord → ℤ),
      (∑ k ∈ range ((A.cuts H).card+1), r k) ≤ (∑ i, L i) + 12*((A.cuts H).card+1) ∧
      (∀ j : A.P, (V (.inl j)).natAbs ≤ 2^(r (A.block H j))) ∧
      (∀ j : Listed A.m, (∑ t ∈ range a, V (A.repCol j.1 t (A.rep j.1 t j.2))).natAbs ≤
        2^(r (blockNo (A.cuts H) (gapBin j)))) ∧
      ∀ (c : Fin M → G → ℤ) i j,
        (∑ p, (A.matrix H a (R.id i) c (R.row i j) p : ℝ) * (x i p : ℝ)) =
          A.form H a c (R.row i j) (fun j => (V (.inl j) : ℝ))
            (fun i t j => (V (A.repCol i t j) : ℝ)) := by
  let B := fun k => ∑ i with R.id i = k, L i
  let y := fun i (j : A.Coord) =>
    if hj : j ∈ A.cols H a (R.id i) then x i (A.index H a (R.id i) ⟨j,hj⟩) else 0
  let z := Function.extend R.id y (fun _ _ => 0)
  let V := fun j : A.Coord => z (A.coordBlock H j) j
  have hz (k : ℕ) (j : A.Coord) : (z k j).natAbs ≤ 2^(B k) := by
    unfold z
    by_cases hk : ∃ i, R.id i = k
    · obtain ⟨i,rfl⟩ := hk
      rw [R.inj.extend_apply]
      unfold y
      split
      · exact (hx i _).trans (Nat.pow_le_pow_right (by decide)
          (single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ i,rfl⟩)))
      · exact Nat.zero_le _
    · rw [Function.extend_apply' _ _ _ hk]
      exact Nat.zero_le _
  refine ⟨fun k => 12 + B k, V, ?_, ?_, ?_, ?_⟩
  · have hid : ∀ i ∈ univ, R.id i ∈ range ((A.cuts H).card+1) := by
      intro i _
      rw [← R.label i ⟨0,R.pos i⟩,mem_range]
      exact Nat.lt_succ_of_le (blockNo_le _ _)
    have hsum : (∑ k ∈ range ((A.cuts H).card+1), B k) = ∑ i, L i :=
      sum_fiberwise_of_maps_to hid L
    rw [sum_add_distrib,hsum,sum_const,card_range,smul_eq_mul,mul_comm,add_comm]
  · intro j
    exact (hz _ (.inl j)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  · intro j
    let k := blockNo (A.cuts H) (gapBin j)
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _t ∈ range a, 2^(B k) := sum_le_sum fun t _ => hz k _
      _ = a * 2^(B k) := by simp
      _ ≤ 2^(12 + B k) := by
        rw [pow_add]
        exact Nat.mul_le_mul_right _ ha
  · intro c i j
    apply A.eval_of_coord (H := H) (a := a) c (R.label i j) (fun p => (x i p : ℝ))
      (fun u => (V u : ℝ))
    intro u
    unfold V z
    rw [A.coordBlock_eq u.property, R.inj.extend_apply]
    unfold y
    rw [dif_pos u.property]

end XYSort.Blocks.Plan
end

-- Solutions.RestoreBound
section
namespace XYSort.Blocks
open Finset
variable {n M H k a q l : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
omit [Fintype G] in
theorem Plan.cuts_card (A : Plan M G) (H : ℕ) : (A.cuts H).card ≤ A.N := by
  have h : A.cuts H ⊆ range A.N := by
    intro i hi
    exact mem_range.mpr ((Nat.lt_succ_self i).trans (mem_allowedCuts.mp (mem_filter.mp hi).1).1)
  exact (card_le_card h).trans_eq (card_range _)

private theorem real_bound {x : ℤ} {e : ℕ} (h : x.natAbs ≤ 2^e) :
    |(x:ℝ)| ≤ 2^e := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast h

def liftBits (n q u B : ℕ) := B + 12*(q+u+1) + 2*(q*(5*ell n+3)) +
  (q+u+1)*(100*ell n) + 200*(q+1)*ell n

theorem Valid.restore_bounded (h : Valid A n H k a good time g c)
    (hn2 : 2 ≤ n) (hcount : q + Fintype.card G < n^50)
    (hg : ∀ t ∈ good, ∀ i, (g t i).natAbs ≤ n^50)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (hs : ∀ t ∈ good, ∀ i, c t i ≠ 0 → time i ≤ t)
    (ha : a ≤ 4096)
    (R : RowPartition (A.kept n H good) (A.block H) l)
    (x : ∀ i, Fin (A.cols H a (R.id i)).card → ℤ) (L : Fin l → ℕ)
    (hx : ∀ i j, (x i j).natAbs ≤ 2^(L i)) :
    let B := liftBits n q (Fintype.card G) (∑ i, L i)
    ∃ (u : Fin q → ℤ) (d : G → ℤ), (∀ i, (u i).natAbs ≤ 2^B) ∧
      (∀ i, (d i).natAbs ≤ 2^B) ∧ ∀ i j,
      1 ≤ ∑ r, (A.matrix H a (R.id i) c (R.row i j) r : ℝ) * (x i r : ℝ) →
      0 < Forest.eval (fun t => (u t : ℝ)) (g (R.row i j)) +
        Forest.eval (fun t => (d t : ℝ)) (c (R.row i j)) := by
  intro B
  have hn : 0 < n := by omega
  obtain ⟨r,vals,total,vbd,dbd,eq⟩ := A.extend_bound ha R x L hx
  let v := fun j : A.P => vals (.inl j)
  let z := fun i r j => vals (A.repCol i r j)
  let D := fun j : Listed A.m => ∑ r ∈ range a, z j.1 r (A.rep j.1 r j.2)
  let p := fun j : A.P => A.bin j
  let b := blockNo (A.cuts H)
  let f := binShift (ell n) A.N (A.cuts H) r A.W
  let V := fun j => (2:ℤ)^(f (p j)) * v j
  let d' := fun i => (2:ℤ)^(f (gapBin i)) * D i
  let cap := (∑ i, L i) + 12*(q+Fintype.card G+1) + 2*(q*(5*ell n+3)) +
    (q+Fintype.card G+1)*(100*ell n)
  have lim (j : ℕ) : f j + r (b j) ≤ cap := by
    have cnt := Nat.add_le_add_right ((A.cuts_card H).trans h.bins) 1
    apply (block_shift_bound (ell n) A.N (A.cuts H) r A.W j).trans
    exact Nat.add_le_add (Nat.add_le_add
      (total.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cnt) _))
      (Nat.mul_le_mul_left _ h.weights)) (Nat.mul_le_mul_right _ cnt)
  have shifted (j : ℕ) (x : ℤ) (h : x.natAbs ≤ 2^(r (b j))) :
      ((2:ℤ)^f j * x).natAbs ≤ 2^cap := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul_left (2^f j) h).trans
      ((pow_add (2:ℕ) (f j) _).symm.le.trans (Nat.pow_le_pow_right (by decide) (lim j)))
  have hv : ∀ i, (V i).natAbs ≤ 2^cap := fun i => shifted _ _ (vbd i)
  obtain ⟨s,u,spos,small,ub,hu⟩ := lift_bounded h.basis hn2 (by omega) hg V hv
  let d := fun i : G => s * d' (A.e.symm i)
  have hd (j : G) : (d j).natAbs ≤ 2^B := by
    change (s * d' (A.e.symm j)).natAbs ≤ 2^(cap + 200*(q+1)*ell n)
    rw [Int.natAbs_mul,pow_add,mul_comm]
    exact Nat.mul_le_mul (shifted _ _ (dbd _)) small
  refine ⟨u,d,ub,hd,?_⟩
  intro idx j hj
  let t := R.row idx j
  have ht : t ∈ good := (mem_sdiff.mp (R.mem idx j)).1
  have margin := hj.trans_eq (eq c idx j)
  have size : Fintype.card A.P + Fintype.card (Listed A.m) < n^50 := by
    rw [Fintype.card_coe,Fintype.card_congr A.e]
    exact (Nat.add_le_add_right h.basis.size _).trans_lt hcount
  have caus (j : A.P) (ne : (A.α t j : ℝ) ≠ 0) : j.val ≤ t := by
    by_contra! hj
    exact ne (by rw [h.basis.causal t j (Or.inr hj),Rat.cast_zero])
  have vold (j : A.P) : |(v j : ℝ)| ≤ 2^(r (b (p j))) :=
    real_bound (vbd j)
  have dold (i : Listed A.m) : |(D i : ℝ)| ≤ 2^(r (b (gapBin i))) :=
    real_bound (dbd i)
  have heq : (fun i => (D i : ℝ)) =
      represented A.rep a (fun i r j => (z i r j : ℝ)) := by
    funext j
    simp [D,represented]
  have he : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have sh := shifted_row (C := A.cuts H) (W := A.W) (r := r) hn he (h.rowBin t ht) size
    p gapBin (fun j => (A.α t j : ℝ)) (c t ∘ A.e) (fun j => (v j : ℝ)) (fun i => (D i : ℝ))
    (fun j hj => h.mono (caus j hj))
    (fun j hj => h.coeff t ht j (mem_filter.mpr ⟨j.property,caus j hj⟩))
    ((mass_reindex A.e (c t)).le.trans (hc t ht))
    (fun i hi => (h.gapBin_eq i).le.trans (h.mono (hs t ht (A.e i) hi)))
    (fun j _ => vold j) (fun i _ => dold i) (by rw [heq]; exact margin)
  have hD : Forest.eval (fun j => (d j : ℝ)) (c t) =
      (s:ℝ) * ∑ i, (c t (A.e i):ℝ) * (d' i : ℝ) := by
    rw [← eval_reindex A.e,Forest.eval,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Function.comp_apply,d,Equiv.symm_apply_apply,Int.cast_mul,mul_left_comm]
  change 0 < Forest.eval (fun i => (u i:ℝ)) (g t) + Forest.eval (fun i => (d i:ℝ)) (c t)
  rw [hu t ht,hD,← mul_add]
  apply mul_pos (Int.cast_pos.mpr spos)
  simpa only [V,d',Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Function.comp_apply,f] using sh

end XYSort.Blocks
end

-- Solutions.LiftBudget
section
namespace XYSort.Blocks
open Finset
/-- The total bit budget covers the block solutions, shifts, common
denominator, and an additional 100 log-sized bits for reconstruction. -/
theorem lift_budget {n q u l : ℕ} (hn : 4096 ≤ n) (hq : q ≤ 2*n)
    (hu : u ≤ 12*n) (hl : l ≤ 30002*n) (B : Fin l → ℕ)
    (hb : (∑ i, B i) ≤ 5000000*n*ell n) :
    liftBits n q u (∑ i, (22 * B i + 1)) + 100*ell n ≤ 120000000*n*ell n := by
  have hp : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hne : n ≤ n * ell n := Nat.le_mul_of_pos_right _ hp
  have hen : ell n ≤ n * ell n := Nat.le_mul_of_pos_left _ (by omega)
  simp only [liftBits,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]
  linarith only [hb,hl,hn,hq,hu,hne,hen,Nat.mul_le_mul_right (ell n) hq,
    Nat.mul_le_mul_right (ell n) hu]

end XYSort.Blocks
end

-- Solutions.Reconstructed
section
namespace XYSort.Cross
open Finset Filter Signed Blocks
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
  {D : HeavyData n M K} {X : RoundTape n} {F : Family M}
theorem Encoded.reconstruct (enc : Encoded P Q X D F)
    (hn : 120000000 ≤ n) (hs : sourceLimit n ≤ 2*n) (red : F.Reduces P Q)
    (y : F.Tape n) (x : F.Assignment)
    (height : ∀ i j, (x i j).natAbs ≤ 2^(22*F.solverBits y i+1))
    (le : (∑ i, (F.errors x i).card) ≤ M/Hpar n) :
    ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
      (∀ p, intVals A B p < 2^(modelBits n)) ∧
      (∀ i j, j ∉ F.errors x i → sumRank A B (Q (F.row i j)) < sumRank A B (P (F.row i j))) ∧
      (univ.filter fun t => ¬ sumRank A B (Q t) < sumRank A B (P t)).card ≤ lossLimit n M := by
  have hn4 : 4096 ≤ n := by omega
  obtain ⟨_,cnt,prec⟩ := enc.precision hn4 hs red
  obtain ⟨good,G,Φ,sys,T,h,plan⟩ := enc
  let U := sources D X
  have hu : U.card ≤ 2*n := sys.inputCount.le.trans hs
  have hcG : Fintype.card G ≤ 12*n := by rw [Fintype.card_coe]; exact sys.gapCount
  have bound := lift_budget hn4 hu hcG cnt (F.solverBits y) (prec y)
  obtain ⟨hg,hc,_,_⟩ := plan_sizes hn4 sys.size sys.mass
  obtain ⟨l,R,rfl⟩ := plan
  let F : Family M := ⟨l,R.m,fun i => (T.cols (Hpar n) digitRounds (R.id i)).card,
    R.row,fun i j => T.matrix (Hpar n) digitRounds (R.id i) (compactGaps P Q Φ G) (R.row i j)⟩
  obtain ⟨u,d,ub,db,lift⟩ := h.restore_bounded (by omega) sys.size hg hc sys.causal
    (by decide) R x (fun i => 22*F.solverBits y i+1) height
  obtain ⟨A,B,nonneg,inj,bits,realize⟩ := model_lists_bounded P Q Φ U G u d
    (by omega) sys.formulaMass sys.size ub db
  have ok : ∀ i j, j ∉ F.errors x i → sumRank A B (Q (R.row i j)) <
        sumRank A B (P (R.row i j)) := by
    intro i j hj
    apply realize
    apply lift i j
    exact le_of_not_gt (fun lt => hj (mem_filter.mpr ⟨mem_univ j,lt⟩))
  refine ⟨A,B,nonneg,inj,?_,ok,?_⟩
  · intro p
    have size := (bits p).trans_le (Nat.pow_le_pow_right (by decide) bound)
    rw [modelBits,if_pos hn,intVals]
    exact (show (val A B p).toNat ≤ (val A B p).natAbs by omega).trans_lt
      (size.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  let S := T.kept n (Hpar n) good
  let wrong := fun t => ¬ sumRank A B (Q t) < sumRank A B (P t)
  have cover : univ.filter wrong ⊆ (univ \ good) ∪ T.lost n (Hpar n) good ∪ S.filter wrong := by
    intro t ht
    by_cases f : t ∈ good
    · by_cases cut : t ∈ T.lost n (Hpar n) good
      · exact mem_union_left _ (mem_union_right _ cut)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨f,cut⟩,(mem_filter.mp ht).2⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,f⟩))
  have few : good.card ≤ M := by simpa using card_le_univ good
  apply (cover_loss _ _ _ cover).trans
  refine Nat.add_le_add (Nat.add_le_add sys.loss
    (h.loss.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ few)))) (le_trans ?_ le)
  rw [R.count wrong]
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro j hj
  by_contra e
  exact (mem_filter.mp hj).2 (ok i j e)

end XYSort.Cross
end

-- Solutions.Chronology
section
namespace XYSort
open Finset
/-- Flatten the query matchings, taking P to be the larger cell in each
comparison. Sort by the perturbed gaps and retain the matching labels.
Every violation count is unchanged by this reindexing. -/
theorem chronology {n s b q : ℕ} {X Y : Fin n → ℝ} {ε : ℝ} {C : ℕ}
    {E : Fin s → Cell n} {y : Fin s → Query b} {R : Fin q → Finset (Cell n × Cell n)}
    (h : QueryPartition (trueRank X Y) E y R) (hε : Perturbation X Y C ε) :
    let M := ∑ t, (R t).card
    let a := fun p : Signed.Input n => if p.1 then perturbY Y ε p.2 else perturbX X ε p.2
    ∃ (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n),
      (∀ i j, tag i = tag j → P i = P j → i = j) ∧
      (∀ i j, tag i = tag j → Q i = Q j → i = j) ∧
      (∀ i, 0 < Signed.gap P Q a i) ∧ Monotone (Signed.gap P Q a) ∧
      ∀ r : Cell n → ℕ, (∑ t, ((R t).filter fun e => r e.2 < r e.1).card) =
        (univ.filter fun i => r (P i) < r (Q i)).card := by
  intro M a
  let T := Σ t : Fin q, ↥(R t)
  have card : Fintype.card T = M := by simp only [T,Fintype.card_sigma,Fintype.card_coe,M]
  let e : Fin M ≃ T := (Fintype.equivFinOfCardEq card).symm
  let δ := Signed.gap (fun i => (e i).2.val.2) (fun i => (e i).2.val.1) a
  let idx := (Tuple.sort δ).trans e
  have same (u v : T) (ht : u.1 = v.1)
      (he : u.2.val.2 = v.2.val.2 ∨ u.2.val.1 = v.2.val.1) : u = v := by
    rcases u with ⟨t,x⟩
    rcases v with ⟨s,z⟩
    change t = s at ht
    subst s
    have eq : x.val = z.val := by
      by_contra hne
      obtain ⟨h₁,_,_,h₂⟩ := (h.matching t).2 _ x.property _ z.property hne
      exact he.elim h₂ h₁
    rw [Subtype.ext eq]
  refine ⟨fun i => (idx i).1,fun i => (idx i).2.val.2,fun i => (idx i).2.val.1,
    fun i j ht hp => idx.injective (same _ _ ht (Or.inl hp)),
    fun i j ht hq => idx.injective (same _ _ ht (Or.inr hq)),?_,Tuple.monotone_sort δ,?_⟩
  · intro i
    exact hε.selected_gap_pos h _ _ (idx i).2.property
  · intro r
    let f := fun x : Cell n × Cell n => if r x.2 < r x.1 then 1 else 0
    rw [card_filter]
    change _ = ∑ i, f (idx i).2.val
    rw [Equiv.sum_comp idx (fun u => f u.2.val),Fintype.sum_sigma]
    refine sum_congr rfl fun t _ => ?_
    rw [card_filter]
    exact (sum_coe_sort (R t) f).symm

end XYSort
end

-- Solutions.ApproxOrder
section
namespace XYSort
open Finset Filter Signed Cross
/-- All integer responses meeting the sampled-row condition have a reconstruction
which preserves their margin-one rows and gives the approximate true order. -/
def ModelGuarantee {n M : ℕ} (X Y : Fin n → ℝ) (P Q : Fin M → IndexPair n) (F : Family M) :=
  F.Reduces P Q ∧
  (∀ y : F.Tape n, ∃ x : F.Assignment, F.meets n x y) ∧
  ∃ bad : Finset (F.Tape n), (bad.card : ℝ) / Fintype.card (F.Tape n) ≤ 1/(n:ℝ)^8 ∧
    ∀ y ∉ bad, ∀ x, F.meets n x y →
      ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
        (∀ i j, j ∉ F.errors x i → sumRank A B (Q (F.row i j)) < sumRank A B (P (F.row i j))) ∧
        CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10)

/-- Apply the shifted block reconstruction with its proved precision bound. -/
def DirectModelGuarantee {n M : ℕ} (X Y : Fin n → ℝ) (P Q : Fin M → IndexPair n) (F : Family M) :=
  F.Reduces P Q ∧
  (∀ y : F.Tape n, ∃ x : F.Assignment, F.meets n x y) ∧
  ∃ bad : Finset (F.Tape n), (bad.card : ℝ) / Fintype.card (F.Tape n) ≤ 1/(n:ℝ)^8 ∧
    ∀ y ∉ bad, ∀ x, F.meets n x y →
      (∀ i j, (x i j).natAbs ≤ 2^(22*F.solverBits y i+1)) →
      ∃ A B : Fin n → ℤ, (∀ j, 0 ≤ A j ∧ 0 ≤ B j) ∧ Function.Injective (val A B) ∧
        (∀ p, intVals A B p < 2^(modelBits n)) ∧
        (∀ i j, j ∉ F.errors x i → sumRank A B (Q (F.row i j)) < sumRank A B (P (F.row i j))) ∧
        CloseOrder (trueRank X Y) (sumRank A B) (n^2 / (Lpar n)^10)

/-- End of Section 5, including the comparisons from Section 3. The three
bad sets correspond to initial sampling and queries, vertex sampling,
and sampling the inequalities in the nonempty blocks. The matrices of
the final family are those computed by the partition of the forest rows.
This is a finite probability and correctness result, without a time bound. -/
theorem approximate_order (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ X Y : Fin n → ℝ,
      ∃ ε, Perturbation X Y C ε ∧
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤
        1/(n:ℝ)^9 + 1/(n:ℝ)^10 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad →
        ∃ R : Fin (matchingCount n) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) (E x) y R ∧ AcceptsModel X Y R ∧
          let M := ∑ t, (R t).card
          let a := fun p : Input n => if p.1 then perturbY Y ε p.2 else perturbX X ε p.2
          ∃ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
            (∀ i, 0 < gap P Q a i) ∧ Monotone (gap P Q a) ∧
            (∀ r : Cell n → ℕ, (∑ t, ((R t).filter fun e => r e.2 < r e.1).card) =
              (univ.filter fun i => r (P i) < r (Q i)).card) ∧
            ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
            ∃ B : Finset (RoundTape n),
              (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
              ∀ T ∉ B, ∃ F : Family M, Encoded P Q T D F ∧
                ModelGuarantee X Y P Q F ∧ DirectModelGuarantee X Y P Q F := by
  filter_upwards [model_order,mixed_reduction,eventually_ge_atTop 120000000,
    all_block_samples,source_two_le] with n order mixed hn0 samples_ok slim
  have hn : 2 ≤ n := by omega
  obtain ⟨inst,pos,first⟩ := order
  refine ⟨inst,pos,?_⟩
  intro X Y
  obtain ⟨ε,hε⟩ := perturbation X Y C
  obtain ⟨E,enum,bad,prob,chosen⟩ := first X Y
  refine ⟨ε,hε,E,enum,bad,prob,?_⟩
  intro x hx y hy
  obtain ⟨R,partition,ok⟩ := chosen x hx y hy
  refine ⟨R,partition,ok,?_⟩
  intro M a
  obtain ⟨tag,P,Q,hP,hQ,oriented,mono,count⟩ := chronology partition hε
  obtain ⟨K,D,hd,B,hb,next⟩ := mixed M (partition.size.trans (sampleLength_le hn)) tag P Q hP hQ
  refine ⟨tag,P,Q,oriented,mono,count,K,D,hd,B,hb,?_⟩
  intro T ht
  obtain ⟨F,encoded,hF,existsX,bad',prob',last⟩ := next T ht a oriented mono
  refine ⟨F,encoded,⟨hF,existsX,bad',prob',?_⟩,hF,existsX,?_⟩
  · intro z hz w hw
    obtain ⟨A,B,nonneg,inj,preserved,few⟩ := last z hz w hw
    refine ⟨A,B,nonneg,inj,preserved,ok A B ?_⟩
    rw [count]
    apply le_trans _ few
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.asymm⟩
  have hM : M ≤ n^2 := partition.size.trans (sampleLength_le hn)
  have hH := (digit_params (show 16 ≤ n by omega)).1
  obtain ⟨exc,pr,ho⟩ := samples_ok F.ℓ (Hpar n) (hF.number.trans hM) hH F.m F.q
    hF.positive (hF.size.trans hM) hF.colpos F.mat
  refine ⟨exc,pr,?_⟩
  intro z hz w hw small
  have le : Hpar n * (∑ i, (F.errors w i).card) ≤ M :=
    (ho z hz (fun i j => (w i j : ℝ)) hw).trans hF.size
  rw [Nat.mul_comm] at le
  obtain ⟨A,B,nonneg,inj,sz,preserved,few⟩ :=
    encoded.reconstruct hn0 slim hF z w small ((Nat.le_div_iff_mul_le hH).mpr le)
  refine ⟨A,B,nonneg,inj,sz,preserved,ok A B ?_⟩
  rw [count]
  apply le_trans _ few
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.asymm⟩

end XYSort
end

-- Solutions.PrefixHash
section
namespace XYSort.PrefixHash
open Finset Filter
variable {D M n : ℕ} {P : Finset ℕ}
/-- Failure simultaneously over all pairs, without fixing a query order. -/
def collisions {ι : Type} [Fintype ι] (P : Finset ℕ) (f : ι → ℕ) : Finset (Tape P) :=
  univ.filter fun x => ∃ i j, f i ≠ f j ∧ key x (f i) = key x (f j)

theorem no_collision {ι : Type} [Fintype ι] {f : ι → ℕ} {x : Tape P}
    (hx : x ∉ collisions P f) (i j : ι) :
    key x (f i) = key x (f j) ↔ f i = f j := by
  refine ⟨fun he => by_contra fun h => hx (mem_filter.mpr ⟨mem_univ _,i,j,h,he⟩),congrArg _⟩

/-- Distinct prime factors of a nonzero D-bit number contribute at least
a factor of two each. -/
theorem prime_factor_count {v : ℕ} (hv : 0 < v) (hd : v < 2^D) :
    v.primeFactors.card ≤ D := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _ ∈ v.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ v.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ v := Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
    _ ≤ _ := hd.le

theorem colliding_primes {a b : ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : a < 2^D) (hb : b < 2^D) (hne : a ≠ b) :
    ((univ : Finset P).filter fun p => a % p.val = b % p.val).card ≤ D := by
  have bound (u v : ℕ) (hlt : u < v) (hv : v < 2^D) :
      ((univ : Finset P).filter fun p => u % p.val = v % p.val).card ≤ D := by
    have hd := Nat.sub_pos_of_lt hlt
    refine le_trans ?_ (prime_factor_count hd ((Nat.sub_le v u).trans_lt hv))
    apply card_le_card_of_injOn Subtype.val
    · intro p h
      exact Nat.mem_primeFactors.mpr
        ⟨hp _ p.property,(Nat.modEq_iff_dvd' hlt.le).mp (mem_filter.mp h).2,hd.ne'⟩
    · exact fun _ _ _ _ h => Subtype.ext h
  rcases lt_or_gt_of_ne hne with h | h
  · exact bound a b h hb
  · simpa only [eq_comm] using bound b a h ha

/-- A union bound over all ordered pairs of keys. -/
theorem collision_count {ι : Type} [Fintype ι] (f : ι → ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hf : ∀ i, f i < 2^D) :
    (collisions P f).card ≤ (Fintype.card ι)^2 * D^40 := by
  classical
  let bad := fun i j => univ.filter fun x : Tape P => f i ≠ f j ∧ key x (f i) = key x (f j)
  have one (i j) : (bad i j).card ≤ D^40 := by
    by_cases he : f i = f j
    · simp [bad,he]
    let S := (univ : Finset P).filter fun p => f i % p.val = f j % p.val
    have sub : bad i j ⊆ Fintype.piFinset (fun _ : Fin 40 => S) := by
      intro x hx
      exact Fintype.mem_piFinset.mpr fun k =>
        mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp hx).2.2 k⟩
    apply (card_le_card sub).trans
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left (colliding_primes hp (hf i) (hf j) he) _
  have sub : collisions P f ⊆ univ.biUnion (fun i => univ.biUnion (bad i)) := by
    intro x hx
    obtain ⟨hu,i,j,hne,he⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨j,mem_univ _,mem_filter.mpr ⟨hu,hne,he⟩⟩⟩
  calc
    _ ≤ ∑ i, ∑ j, (bad i j).card := (card_le_card sub).trans
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
    _ ≤ ∑ _ : ι, ∑ _ : ι, D^40 := sum_le_sum fun i _ => sum_le_sum fun j _ => one i j
    _ = _ := by simp [pow_two,Nat.mul_assoc]

/-- The full prime power dividing the central binomial coefficient is at
most 2m for each prime. The coefficient itself is at least 2^m. -/
private theorem central_count {m L : ℕ} (hm : 4 ≤ m) (hL : 2*m ≤ 2^L) :
    m ≤ L * (Nat.centralBinom m).primeFactors.card := by
  have hm' : 0 < 2*m := by omega
  have low : 2^m ≤ Nat.centralBinom m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
    calc
      2^m * 2^m = 4^m := by rw [← mul_pow]; rfl
      _ ≤ m * Nat.centralBinom m := (Nat.four_pow_lt_mul_centralBinom m hm).le
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ _ := low
    _ = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero m)
    _ ≤ ∏ _ ∈ (Nat.centralBinom m).primeFactors, 2^L := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact (Nat.pow_factorization_choose_le hm').trans hL
    _ = _ := by rw [prod_const,pow_mul]

/-- A concrete interval lower bound, obtained from the central binomial
coefficient without a prime number theorem. Primes below n account for at
most n of its distinct factors. -/
theorem prime_list_lower (hn : 8 ≤ n) (hlarge : 144 * (ell n)^2 ≤ n) :
    n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  let u := Nat.sqrt (n^3)
  let m := u / 2
  have hn0 : 0 < n := by omega
  have hu : n ≤ u := Nat.le_sqrt.mpr
    (by rw [← sq]; exact Nat.pow_le_pow_right hn0 (by decide))
  have hm : 4 ≤ m := by unfold m; omega
  have hmu : 2*m ≤ u := Nat.mul_div_le _ _
  have htop : u ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [sq u,pow_two (n^2),← pow_add]
    exact (Nat.sqrt_le _).trans (Nat.pow_le_pow_right hn0 (by decide))
  have hell : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have hcnt : m ≤ 2*ell n * (Nat.centralBinom m).primeFactors.card := by
    apply central_count hm
    rw [Nat.mul_comm 2 (ell n),pow_mul]
    exact (hmu.trans htop).trans (Nat.pow_le_pow_left hell 2)
  have sub : (Nat.centralBinom m).primeFactors ⊆ range n ∪ primes n := by
    intro p hp
    by_cases h : p < n
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨pp,pd,hz⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ≤ 2*m := by
      by_contra! hlt
      have pos := pp.factorization_pos_of_dvd hz pd
      rw [Nat.centralBinom_eq_two_mul_choose,Nat.factorization_choose_eq_zero_of_lt hlt] at pos
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt h,hle.trans hmu⟩,pp⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  have bound : m ≤ 2*ell n*(n+(primes n).card) := hcnt.trans (Nat.mul_le_mul_left _ hc)
  have absorb : 12*ell n*n ≤ u := by
    apply Nat.le_sqrt.mpr
    calc
      _ = 144*(ell n)^2*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ hlarge
      _ = _ := by ring
  have hs : u+1 ≤ 3*m := by unfold m at *; omega
  have enough : u+1 ≤ 12 * ell n * (primes n).card := by
    linarith only [hs,absorb,bound]
  exact (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left enough _)

theorem eventually_prime_list_lower :
    ∀ᶠ n : ℕ in atTop, n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  filter_upwards [eventually_ge_atTop 8,eventually_polylog 144 2 (by decide)] with n hn he
  exact prime_list_lower hn he

private theorem collision_numeric {C L : ℕ} (hn : 0 < n) (he : 0 < ell n)
    (hD : D ≤ C*n*ell n) (hM : M ≤ n^4)
    (hp : n^3 ≤ (12 * ell n * L)^2) (hl : (12*C)^40 * (ell n)^80 ≤ n) :
    M^2 * D^40 * n^8 ≤ L^40 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (12 * ell n)^40)
  calc
    _ ≤ (12 * ell n)^40 * ((n^4)^2 * (C*n*ell n)^40 * n^8) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.pow_le_pow_left hM _) (Nat.pow_le_pow_left hD _)))
    _ = ((12*C)^40 * (ell n)^80) * n^56 := by ring
    _ ≤ n * n^56 := Nat.mul_le_mul_right _ hl
    _ = n^57 := by ring
    _ ≤ n^60 := Nat.pow_le_pow_right hn (by decide)
    _ = (n^3)^20 := by ring
    _ ≤ ((12 * ell n * L)^2)^20 := Nat.pow_le_pow_left hp _
    _ = _ := by ring

/-- The fixed family may contain every prefix of all n² values in both
representations. These bounds hold uniformly in the values of the entries. -/
theorem eventually_collision_bound (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {D : ℕ} {ι : Type} [Fintype ι] (f : ι → ℕ),
      D ≤ C*n*ell n → Fintype.card ι ≤ 2*n^2*(D+1) → (∀ i, f i < 2^D) →
      ((collisions (primes n) f).card : ℝ) / Fintype.card (Tape (primes n)) ≤
        1 / (n:ℝ)^8 := by
  filter_upwards [eventually_ge_atTop 8,eventually_prime_list_lower,
    eventually_polylog (2*(C+1)) 1 (by positivity),
    eventually_polylog ((12*C)^40) 80 (by positivity)] with n hn hp he hl
  intro D ι inst f hD hM hf
  have hn' : 0 < n := by omega
  have he' : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have hcard : 0 < (primes n).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
    exact (by positivity : 0 < n^3).not_ge hp
  have hδ : D+1 ≤ (C+1)*n*ell n := by
    have h1 : 1 ≤ n*ell n := Nat.mul_pos hn' he'
    rw [Nat.add_mul,one_mul,Nat.add_mul]
    exact Nat.add_le_add hD h1
  rw [pow_one] at he
  have hm : Fintype.card ι ≤ n^4 := by
    calc
      _ ≤ _ := hM
      _ ≤ 2*n^2*((C+1)*n*ell n) := Nat.mul_le_mul_left _ hδ
      _ = 2*(C+1)*ell n * n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have hc := Nat.mul_le_mul_right (n^8) (collision_count f (primes_prime (n := n)) hf)
  have h := hc.trans (collision_numeric hn' he' hD hm hp hl)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

theorem eventually_primes_nonempty : ∀ᶠ n : ℕ in atTop, (primes n).Nonempty := by
  filter_upwards [eventually_prime_list_lower,eventually_ge_atTop 1] with n hp hn
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
  exact (Nat.pow_pos (show 0 < n by omega)).not_ge hp

/-- Section 6.2. Once the n² integers are fixed, a single tape tests every
same-length prefix pair in both representations, hence also any adaptive
sequence of such tests, outside a set of probability at most n⁻⁸. -/
theorem eventually_prefixes (C : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ {d : ℕ} (v : Fin n × Fin n → ℕ),
      d+3 ≤ C*n*ell n → (∀ p, v p < 2^d) →
      ∃ bad : Finset (Tape (primes n)),
        (bad.card : ℝ) / Fintype.card (Tape (primes n)) ≤ 1 / (n:ℝ)^8 ∧
        ∀ x ∉ bad, ∀ (shift : Bool) (t : ℕ), t ≤ d+3 → ∀ p q,
          key x (representedPrefix (d+3) shift t (v p)) =
            key x (representedPrefix (d+3) shift t (v q)) ↔
          representedPrefix (d+3) shift t (v p) =
            representedPrefix (d+3) shift t (v q) := by
  filter_upwards [eventually_collision_bound C hC] with n h
  intro d v hD hv
  let I := Bool × (Fin n × Fin n) × Fin (d+3+1)
  let f := fun i : I => representedPrefix (d+3) i.1 i.2.2.val (v i.2.1)
  have hM : Fintype.card I ≤ 2*n^2*(d+3+1) := by
    simp [I,Fintype.card_prod,pow_two,mul_assoc]
  have hf (i : I) : f i < 2^(d+3) := by
    unfold f representedPrefix prefixBits
    refine (Nat.div_le_self _ _).trans_lt ?_
    split
    · exact shifted_fits (hv _)
    · exact (hv _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨collisions (primes n) f,h f hD hM hf,?_⟩
  intro x hx shift t ht p q
  exact no_collision hx (shift,p,⟨t,Nat.lt_succ_of_le ht⟩) (shift,q,⟨t,Nat.lt_succ_of_le ht⟩)

end XYSort.PrefixHash
end

-- Solutions.TrieHash
section
namespace XYSort.Trie
open Finset PrefixHash
variable {D d n : ℕ} {P : Finset ℕ}
private theorem read_answers {T : Finset Record} {k : ℕ × ℕ}
    {U : Finset ShortRecord} {h : ℕ × (Fin 40 → ℕ)}
    (eq : ∀ r, (h,r) ∈ U ↔ (k,r) ∈ T) :
    (let R := U.filter fun e => e.1 = h
     if b : R.Nonempty then some ((R.image Prod.snd).min' (b.image _)) else none) = read T k := by
  let L := U.filter fun e => e.1 = h
  let R := T.filter fun e => e.1 = k
  have same : L.image Prod.snd = R.image Prod.snd := by
    ext r
    simp [L,R,eq]
  have iff : L.Nonempty ↔ R.Nonempty := by
    rw [← image_nonempty (f := Prod.snd),same,image_nonempty]
  by_cases b : L.Nonempty
  · have c := iff.mp b
    rw [read]
    dsimp only
    rw [dif_pos b,dif_pos c]
    congr 1
    have aux {A B : Finset ℕ} (e : A = B) (ha : A.Nonempty) (hb : B.Nonempty) : A.min' ha = B.min' hb := by
      subst B; rfl
    exact aux same _ _
  · have c := mt iff.mpr b
    rw [read]
    dsimp only
    rw [dif_neg b,dif_neg c]

theorem hashedAsk_eq {S : Finset ℕ} {x : ℕ} (w : Tape P)
    (exactKey : ∀ t ≤ D, ∀ y ∈ S,
      PrefixHash.key w (prefixBits D t y) = PrefixHash.key w (prefixBits D t x) →
      prefixBits D t y = prefixBits D t x) :
    hashedAsk w S D x = ask S D x := by
  funext t
  apply read_answers
  intro r
  constructor
  · intro h
    obtain ⟨⟨⟨a,k⟩,b⟩,mem,e⟩ := mem_image.mp h
    simp only [shorten,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,key⟩,rfl⟩ := e
    obtain ⟨y,hy,hr,rfl,hs⟩ := mem_dictionary.mp mem
    have ht := (edge_least hs).1.trans (node_bound hr)
    exact mem_dictionary.mpr ⟨y,hy,hr,(exactKey _ ht y hy key).symm,hs⟩
  · intro h
    exact mem_image.mpr ⟨_,h,rfl⟩

theorem hashed_search {v : Cell n → ℕ} (w : Tape P)
    (exactKey : ∀ (shift : Bool) (t : ℕ), t ≤ D → ∀ p q,
          PrefixHash.key w (representedPrefix D shift t (v p)) =
            PrefixHash.key w (representedPrefix D shift t (v q)) ↔
          representedPrefix D shift t (v p) = representedPrefix D shift t (v q))
    (b : Bool) (S : Finset (Cell n)) (p : Cell n) (H : Finset ℕ) :
    let f := reprValues v D b
    search (hashedAsk w (S.image f) D (f p)) (candidates D (depths D H)) =
      seek (S.image f) D (f p) H := by
  intro f
  rw [hashedAsk_eq w ?_]
  · rfl
  intro t ht y hy
  obtain ⟨q,_,rfl⟩ := mem_image.mp hy
  have ok := (exactKey b t ht q p).mp
  unfold f reprValues
  cases b <;> exact ok

end XYSort.Trie
end

-- Solutions.BucketBudget
section
namespace XYSort.Bucket
open Finset
variable {n d L D : ℕ} [NeZero d]
theorem total_cost (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (G : Cell n → Finset (Cell n)) (E : Finset (Cell n))
    (hs : ∀ p, (G p).card ≤ 16)
    (hit : ∀ p ∉ E, ∃ i ∈ G p, nearSample x a L p i) :
    ∑ p, (findBucket x a ha L p (G p)).2 ≤
      n^2 * (16 * windowCost (3*L^2)) + E.card * fullCost (sampleSize x) := by
  calc
    _ ≤ ∑ p, (16 * windowCost (3*L^2) +
        if p ∈ E then fullCost (sampleSize x) else 0) := by
      apply sum_le_sum
      intro p hp
      split
      · exact findBucket_cost _ _ _ _ _ _ (hs p)
      next h =>
        rw [add_zero]
        exact findBucket_fast _ _ _ _ _ _ (hs p) (hit p h)
    _ = _ := by
      rw [sum_add_distrib,sum_ite_mem]
      simp [Cell,Fintype.card_prod,pow_two]

theorem fullCost_bound (hn : 2 ≤ n) {s : ℕ} (hs : s ≤ n^2) :
    fullCost s ≤ 4*Lpar n := by
  have he := (parameter_bounds hn).1
  have ht : 2*n ≤ 2^(ell n) := Nat.le_pow_clog (by decide) _
  have h : Nat.clog 2 (s+1) ≤ ell n * 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact (show s+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _)
  unfold fullCost Lpar
  nlinarith

theorem windowCost_bound (hn : 2 ≤ n) :
    windowCost (3*(Lpar n)^2) ≤ 17*(Nat.log 2 (Nat.log 2 n)+1) := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have h₁ : ell n ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+2 = m+1+1 from rfl,pow_succ]
    omega
  have h₂ : ell n ≤ 2^(k+3) := by
    have : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show k+3 = k+1+2 from rfl,pow_add]
    omega
  have hp : 0 < (ell n)^4 := pow_pos (by have := (parameter_bounds hn).1; omega) _
  have h : Nat.clog 2 (2*(3*(Lpar n)^2)+1) ≤ 3+(k+3)*4 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_mul,Lpar,← pow_mul (ell n)]
    exact (show 2*(3*(ell n)^4)+1 ≤ 2^3*(ell n)^4 by omega).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 4))
  unfold windowCost
  change _ ≤ 17*(k+1)
  omega

/-- Searching all buckets costs at most 376 times the target budget, counting
only sample comparisons in the local searches, checks and fallback searches.
The sum even includes cells already in the sample. -/
theorem search_budget (hn : 2 ≤ n)
    (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (G : Cell n → Finset (Cell n)) (E : Finset (Cell n))
    (hs : ∀ p, (G p).card ≤ 16) (he : E.card ≤ 26*n^2/Lpar n)
    (hit : ∀ p ∉ E, ∃ i ∈ G p, nearSample x a (Lpar n) p i) :
    ∑ p, (findBucket x a ha (Lpar n) p (G p)).2 ≤ 376 * budget n := by
  have hsize : sampleSize x ≤ n^2 := by
    simpa [sampleSize,Cell,Fintype.card_prod,pow_two] using
      card_le_univ (univ.filter fun p => x p = 0)
  have hw : n^2 * (16 * windowCost (3*(Lpar n)^2)) ≤ 272*budget n := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (windowCost_bound hn))).trans
    exact le_of_eq (by unfold budget; ring)
  have hf : E.card * fullCost (sampleSize x) ≤ 104*budget n := by
    calc
      _ ≤ (26*n^2/Lpar n) * (4*Lpar n) := Nat.mul_le_mul he (fullCost_bound hn hsize)
      _ = 4 * (26*n^2/Lpar n * Lpar n) := by ring
      _ ≤ 4 * (26*n^2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = 104 * n^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  apply (total_cost x a ha G E hs hit).trans
  omega

theorem guesses_budget (hn : 2 ≤ n)
    (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (A B : Fin n → ℤ) (h : GuessGuarantee x a A B (Lpar n) D) :
    let R := scaleRecords x a A B (Lpar n) D
    let G := guesses x A B D R (Lpar n)
    ∑ p, (findBucket x a ha (Lpar n) p (G p)).2 ≤ 376 * budget n := by
  intro R G
  obtain ⟨_,size,E,he,hit⟩ := h
  exact search_budget hn x a ha G E (fun p => (size p).2) he hit

end XYSort.Bucket
end

-- Solutions.TrieBudget
section
namespace XYSort.Trie
variable {n : ℕ}
/-- The padded depth tree for the integer model has logarithmic height. -/
theorem model_height (hn : 2 ≤ n) :
    height (modelBits n + 3) + 1 ≤ 4 * ell n := by
  have he := (parameter_bounds hn).1
  have ht : 2*n ≤ 2^(ell n) := Nat.le_pow_clog (by decide) _
  let c := if 120000000 ≤ n then 120000000 else 2
  have hc : 2 ≤ c ∧ c ≤ n := by unfold c; split <;> omega
  have hn' : n ≤ 2^(ell n) := by omega
  have hu : c*n*ell n ≤ 2^(ell n) * 2^(ell n) * 2^(ell n) :=
    Nat.mul_le_mul (Nat.mul_le_mul (hc.2.trans hn') hn') Nat.lt_two_pow_self.le
  have hl := Nat.mul_le_mul (Nat.mul_le_mul hc.1 hn) he
  have bound : height (modelBits n + 3) ≤ ell n + ell n + ell n + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ,pow_add,pow_add]
    change c*n*ell n+2+3+1 ≤ _
    omega
  omega

theorem model_candidate_bound (hn : 2 ≤ n) (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    let D := modelBits n + 3
    (candidates D (depths D H)).card ≤ 2^10 * (ell n)^45 := by
  intro D
  apply (scale_candidates_card D H).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hH) (model_height hn)).trans
  calc
    _ = 864 * (ell n)^45 := by unfold Lpar; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem ell_le_double_log (n : ℕ) :
    ell n ≤ 2^(Nat.log 2 (Nat.log 2 n)+2) := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have h₁ : ell n ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+2 = m+1+1 from rfl,pow_succ]
    omega
  have h₂ : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  change ell n ≤ 2^(k+2)
  rw [show k+2 = k+1+1 from rfl,pow_succ]
  omega

/-- Two dictionary lookups per search round give O(log log n) lookups
for each retained list, including the case of an empty list. -/
theorem lookup_budget (hn : 2 ≤ n) (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    let D := modelBits n + 3
    2 * (2 * Nat.clog 2 (candidates D (depths D H)).card + 1) ≤
      402 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  intro D
  have bound : Nat.clog 2 (candidates D (depths D H)).card ≤
      10 + (Nat.log 2 (Nat.log 2 n)+2)*45 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_mul]
    exact (model_candidate_bound hn H hH).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ell_le_double_log n) 45))
  omega

end XYSort.Trie
end

-- Solutions.TrieSpace
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D y z r : ℕ}
/-- A common node determines all records on its incoming edge. -/
theorem edgeRecords_common (small : ∀ y ∈ S, y < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (hr : r ≤ D) (eq : prefixBits D r y = prefixBits D r z) :
    edgeRecords S D y r = edgeRecords S D z r := by
  have same := low_common small hy hz (le_lcp hr eq)
  ext ⟨⟨t,k⟩,b⟩
  rw [edge_mem,edge_mem,same]
  by_cases start : Starts (edge (low (nodes S D z) r) r) t
  · rw [prefixBits_shorten (edge_least start).1 hr eq]
  · simp [start]

/-- Choose one leaf per node to generate exactly the stored dictionary.
The root is treated as an edge of depth zero. -/
theorem dictionary_by_nodes (S : Finset ℕ) (D : ℕ) (small : ∀ y ∈ S, y < 2^D) :
    ∃ rep : ℕ × ℕ → ℕ,
      (∀ k ∈ nodeKeys S D, rep k ∈ S ∧ k.1 ∈ nodes S D (rep k) ∧
        k.2 = prefixBits D k.1 (rep k)) ∧
      dictionary S D = (nodeKeys S D).biUnion fun k => edgeRecords S D (rep k) k.1 := by
  have witness : ∀ k ∈ nodeKeys S D, ∃ z ∈ S,
      k.1 ∈ nodes S D z ∧ k.2 = prefixBits D k.1 z := by
    intro k hk
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hk
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    exact ⟨z,hz,hs,rfl⟩
  let rep := fun k => if h : k ∈ nodeKeys S D then Classical.choose (witness k h) else 0
  have spec : ∀ k ∈ nodeKeys S D, rep k ∈ S ∧ k.1 ∈ nodes S D (rep k) ∧
      k.2 = prefixBits D k.1 (rep k) := by
    intro k hk
    simpa only [rep,dif_pos hk] using Classical.choose_spec (witness k hk)
  refine ⟨rep,spec,Subset.antisymm ?_ ?_⟩
  · intro record h
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp h
    obtain ⟨r,hr,hm⟩ := mem_biUnion.mp he
    have hk := nodeKey_mem hy hr
    obtain ⟨hz,_,eq⟩ := spec _ hk
    refine mem_biUnion.mpr ⟨_,hk,?_⟩
    rwa [edgeRecords_common small hy hz (node_bound hr) eq] at hm
  · intro record h
    obtain ⟨k,hk,he⟩ := mem_biUnion.mp h
    obtain ⟨hz,hr,_⟩ := spec k hk
    exact mem_biUnion.mpr ⟨_,hz,mem_biUnion.mpr ⟨_,hr,he⟩⟩

/-- Two dyadic pieces per height per compressed-trie node suffice. -/
theorem dictionary_card (S : Finset ℕ) (D : ℕ) (small : ∀ y ∈ S, y < 2^D) :
    (dictionary S D).card ≤ (2*S.card+1)*(2*(height D+1)) := by
  obtain ⟨rep,spec,eq⟩ := dictionary_by_nodes S D small
  rw [eq]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (nodeKeys_card S D small))
  apply card_biUnion_le_card_mul
  intro k hk
  have le := node_bound (spec k hk).2.1
  exact card_image_le.trans ((edge_card _ _).trans (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.succ_le_succ le)))))

end XYSort.Trie
end

-- Solutions.TrieCosts
section
namespace XYSort.Trie
open Finset
variable {n d : ℕ} [NeZero d]
theorem probe_bound (hn : 2 ≤ n) (S : Finset (Cell n)) (v : Cell n → ℕ)
    (bound : ∀ p, v p < 2^(modelBits n+3)) (p : Cell n)
    (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    probes S v p H ≤ 402 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  have small : ∀ y ∈ S.image v, y < 2^(modelBits n+3) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact bound i
  exact (seek_cost small (bound p) H).trans (lookup_budget hn H hH)

theorem value_costs (hn : 2 ≤ n) (u : Cell n → Fin d) (a : Cell n → ℕ)
    (A B : Fin n → ℤ) (small : ∀ p, intVals A B p < 2^(modelBits n))
    (guarantee : GuessGuarantee u a A B (Lpar n) (modelBits n)) :
    ValueCosts u a A B := by
  unfold ValueCosts
  intro v w S R
  have hv (p) : v p < 2^(modelBits n+3) :=
    (small p).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hw (p) : w p < 2^(modelBits n+3) := shifted_fits (small p)
  constructor
  · have bound (f : Cell n → ℕ) (hf : ∀ p, f p < 2^(modelBits n+3)) :
        (dictionary (S.image f) (modelBits n+3)).card ≤ (2*S.card+1)*(8*ell n) := by
      apply (dictionary_card _ _ ?_).trans
      · have h := model_height hn
        exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left _ card_image_le)) (by omega)
      · intro y hy
        obtain ⟨p,_,rfl⟩ := mem_image.mp hy
        exact hf p
    exact (Nat.add_le_add (bound v hv) (bound w hw)).trans_eq (by ring)
  · have single (p : Cell n) :
        probeCost S v R (Lpar n) p ≤ 1608 * (Nat.log 2 (Nat.log 2 n)+1) := by
      let row := rowScales R ((Lpar n)^10) p.1
      let col := columnScales R ((Lpar n)^10) p.2
      have r := (guarantee.1 p.1).1
      have c := (guarantee.1 p.2).2
      have h1 := probe_bound hn S v hv p row r
      have h2 := probe_bound hn S w hw p row r
      have h3 := probe_bound hn S v hv p col c
      have h4 := probe_bound hn S w hw p col c
      change probes S v p row + probes S w p row + probes S v p col + probes S w p col ≤ _
      omega
    apply (sum_le_sum (s := univ) (fun p _ => single p)).trans
    simp only [sum_const,card_univ,smul_eq_mul,Cell,Fintype.card_prod,Fintype.card_fin,budget]
    exact le_of_eq (by ring)

end XYSort.Trie
end

-- Solutions.SearchStage
section
namespace XYSort
open Finset Filter Signed Cross
variable {n d M s : ℕ} [NeZero d]
theorem trueRank_bound (X Y : Fin n → ℝ) (p : Cell n) : trueRank X Y p < n^2 := by
  have h : (univ.filter (fun q => key X Y q < key X Y p)) ⊂ univ := by
    refine ⟨subset_univ _,fun hs => ?_⟩
    exact lt_irrefl _ (mem_filter.mp (hs (mem_univ p))).2
  simpa [trueRank,Cell,Fintype.card_prod,sq] using card_lt_card h

private theorem joint_sample_bound {X Y : Type} [DecidableEq X] [DecidableEq Y]
    [Fintype Y] [Nonempty Y] (Ω : Finset X) (bad : Finset (X × Y)) (B : Finset X)
    {u v : ℝ} (pos : Ω.Nonempty)
    (p : (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card Y) ≤ u)
    (r : (B.card : ℝ) / Ω.card ≤ v) :
    ((bad ∪ (B ×ˢ (univ : Finset Y))).card : ℝ) / ((Ω.card : ℝ) * Fintype.card Y) ≤ u + v := by
  have hx : 0 < (Ω.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr pos)
  have hy : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ (mul_pos hx hy)).mpr
  rw [add_mul]
  have h := (Nat.cast_le (α := ℝ)).mpr (card_union_le bad (B ×ˢ (univ : Finset Y)))
  rw [card_product,card_univ,Nat.cast_add,Nat.cast_mul] at h
  apply h.trans
  refine add_le_add ((div_le_iff₀ (mul_pos hx hy)).mp p) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mp r) hy.le

theorem search_from_model :
    ∀ᶠ n : ℕ in atTop, ∀ {M d s : ℕ} [NeZero d]
    (X Y : Fin n → ℝ) (u : Cell n → Fin d) (E : Fin s → Cell n)
    (P Q : Fin M → IndexPair n) (F : Family M),
    GoodSample u (trueRank X Y) (Lpar n) → StrictMono (trueRank X Y ∘ E) →
    (∀ p, u p = 0 ↔ ∃ i, E i = p) →
    DirectModelGuarantee X Y P Q F → SearchGuarantee X Y u E P Q F := by
  filter_upwards [eventually_ge_atTop 2,modelBits_eventually,PrefixHash.eventually_primes_nonempty,
    PrefixHash.eventually_prefixes 120000002 (by decide)] with n hn bits nonempty hash
  intro M d s _ X Y u E P Q F good mono enum model
  obtain ⟨red,feas,bad,prob,valid⟩ := model
  refine ⟨red,feas,bad,prob,?_⟩
  intro y hy x hx height
  obtain ⟨C,D,pos,hi,small,rows,close⟩ := valid y hy x hx height
  have h := good.2.2 C D _ bits.1 (fun p => add_nonneg (pos p.1).1 (pos p.2).2) hi small close
  obtain ⟨V,hv,ok⟩ := hash _ bits.2 small
  have reliable : ReliablePrefixes (intVals C D) (modelBits n) :=
    ⟨nonempty,V,hv,fun w hw => ⟨ok w hw,Trie.hashed_search w (ok w hw)⟩⟩
  exact ⟨C,D,pos,hi,rows,close,small,
    reliable,h,Trie.value_costs hn u _ C D small h,
    Bucket.guesses_budget hn u _ (trueRank_inj X Y) C D h,
    Bucket.searches_sortedOutput X Y mono enum _ _⟩



end XYSort
end

section
open XYSort
open Finset Filter Signed Cross
variable {n d M s : ℕ} [NeZero d]
/-- Sections 3–6 with an exact prefix-range interface. The sample and
query probability also covers the adaptively chosen scale lists. This accounts
for dictionary probes and bucket-locating comparisons. The model size bound
uses the shifted solutions and the single pivot determinant. -/
theorem solution (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    Ω.Nonempty ∧ ∀ X Y : Fin n → ℝ,
      ∃ ε, Perturbation X Y C ε ∧
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin s → Query b)),
      (bad.card : ℝ) / ((Ω.card : ℝ) * Fintype.card (Fin s → Query b)) ≤
        3/(n:ℝ)^9 + 1/(n:ℝ)^10 ∧
      ∀ x ∈ Ω, ∀ y, (x,y) ∉ bad →
        (∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5) ∧
        GoodSample x (trueRank X Y) (Lpar n) ∧
        ∃ R : Fin (matchingCount n) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) (E x) y R ∧ AcceptsModel X Y R ∧
          let M := ∑ t, (R t).card
          let a := fun p : Input n => if p.1 then perturbY Y ε p.2 else perturbX X ε p.2
          ∃ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
            (∀ i, 0 < gap P Q a i) ∧ Monotone (gap P Q a) ∧
            (∀ r : Cell n → ℕ, (∑ t, ((R t).filter fun e => r e.2 < r e.1).card) =
              (univ.filter fun i => r (P i) < r (Q i)).card) ∧
            ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
            ∃ B : Finset (RoundTape n),
              (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
              ∀ T ∉ B, ∃ F : Family M, Encoded P Q T D F ∧ SearchGuarantee X Y x (E x) P Q F := by
  filter_upwards [approximate_order C,good_guesses,search_from_model] with n approx good finish
  obtain ⟨inst,pos,first⟩ := approx
  refine ⟨inst,pos,?_⟩
  intro X Y
  obtain ⟨ε,hε,E,enum,bad,prob,valid⟩ := first X Y
  obtain ⟨B,_,pb,uniform⟩ := good _ (trueRank_inj X Y) (trueRank_bound X Y)
  let Ω := samples n (sampleDenom n)
  let _ : NeZero (2^(scales n)) := ⟨(Nat.two_pow_pos _).ne'⟩
  refine ⟨ε,hε,E,enum,bad ∪ (B ×ˢ univ),(joint_sample_bound Ω bad B pos prob pb).trans ?_,?_⟩
  · rw [add_right_comm,← add_div]
    norm_num
  intro x hx y outside
  have ok := uniform x hx (fun hb => outside (mem_union_right _ (mem_product.mpr ⟨hb,mem_univ _⟩)))
  obtain ⟨R,hr,accept,tag,P,Q,hp,hq,count,K,D,heavy,U,pu,next⟩ :=
    valid x hx y (fun h => outside (mem_union_left _ h))
  refine ⟨bucket_card (trueRank_inj X Y) ok.2.1,ok,R,hr,accept,tag,P,Q,hp,hq,count,K,D,heavy,U,pu,?_⟩
  intro T ht
  obtain ⟨F,enc,_,model⟩ := next T ht
  exact ⟨F,enc,finish X Y x (E x) P Q F ok (enum x hx).1 (enum x hx).2 model⟩
end
