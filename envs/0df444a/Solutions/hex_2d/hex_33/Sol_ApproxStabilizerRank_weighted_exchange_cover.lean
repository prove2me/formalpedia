-- Prove2me | solution 1 for ApproxStabilizerRank.weighted_exchange_cover
-- status  : ACCEPTED   (prove)
-- author  : @wdaochen
-- created : 2026-12-16T03:45:00.829489+00:00
-- url     : https://prove2.me/submissions/6ca24880-d03b-4923-a7f0-7652d473a96a

import Mathlib

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

/-- Two weighted covers of the possible labels on exchanged registers. -/
structure Cover where
  k : ℕ
  r : ℝ
  f : ℝ
  factor : ℝ
  raw : Fin 4 → ℝ
  check : Fin 3 → ℝ
  pr : ℝ
  pf : ℝ
  pc : ℝ

def covers : Bool → Cover
  | false => ⟨2, 191/100, 171/100, 1154/1000,
      ![8761/10000,1719/10000,337/10000,66/10000],
      ![9511/10000,581/10000,44/10000],7401/10000,6774/10000,8918/10000⟩
  | true => ⟨3,1627/1000,1532/1000,1159/1000,
      ![9195/10000,3052/10000,1013/10000,337/10000],
      ![9667/10000,1506/10000,279/10000],7909/10000,7358/10000,8378/10000⟩

def countsR : Fin 4 → ℕ := ![1,7,21,35]
def countsF : Fin 3 → ℕ := ![1,28,35]

structure Valid (c : Cover) : Prop where
  hr : 0 < c.r
  hf : 0 < c.f
  hc : 0 < c.factor
  hpr : 0 < c.pr
  hpf : 0 < c.pf
  hpc : 0 < c.pc
  posR : ∀ j, 0 < c.raw j
  posF : ∀ j, 0 < c.check j
  countR : (∑ i, (countsR i : ℝ) * c.raw i ^ c.k) ≤ 1
  countF : (∑ i, (countsF i : ℝ) * c.check i ^ c.k) ≤ 1
  powerR : (441/1000 : ℝ)^5 * c.r^(2*c.k) ≤ c.pr^5
  powerF : (441/1000 : ℝ)^5 * c.f^(2*c.k) ≤ c.pf^5
  powerC : 1 ≤ c.pc^5 * c.factor^(2*c.k)
  cheap : c.pc*((1+c.pr)/2)*((1+c.pf)/2) ≤ 652/1000

lemma covers_valid (b : Bool) : Valid (covers b) := by
  cases b <;> constructor <;>
    norm_num [covers,countsR,countsF,Fin.sum_univ_succ,Fin.forall_fin_succ]

def specR (i : Fin 4) (t : ℝ) : ℝ :=
  ![1-7*t+14*t^2-7*t^3, t*(1-5*t+5*t^2), t^2*(1-3*t), t^3] i

def specF (i : Fin 3) (t : ℝ) : ℝ :=
  let u := 2*t*(1-2*t)
  ![1-8*u+20*u^2-16*u^3+2*u^4,u^2*(1-4*u+2*u^2),2*u^4] i

def TR (c : Cover) (t : ℝ) : ℝ :=
  ∑ i, (countsR i : ℝ) * specR i t * ((1+1/(c.r*c.raw i))/2)

def TF (c : Cover) (t : ℝ) : ℝ :=
  ∑ i, (countsF i : ℝ) * specF i t * ((1+1/(c.f*c.check i))/2)

def score (c : Cover) (t : ℝ) := c.factor * TR c t * TF c t

def scaled (c : Cover) (x y : ℝ) :=
  let u := 2*x*(y-2*x)
  let rr : Fin 4 → ℝ := ![y^3-7*x*y^2+14*x^2*y-7*x^3, x*(y^2-5*x*y+5*x^2), x^2*(y-3*x), x^3]
  let ff : Fin 3 → ℝ := ![y^8-8*u*y^6+20*u^2*y^4-16*u^3*y^2+2*u^4,u^2*(y^4-4*u*y^2+2*u^2),2*u^4]
  765/1000 * y^11 - c.factor *
    (∑ i, (countsR i : ℝ) * rr i * ((1+1/(c.r*c.raw i))/2)) *
    (∑ i, (countsF i : ℝ) * ff i * ((1+1/(c.f*c.check i))/2))

lemma scaled_one (c : Cover) (x : ℝ) :
    scaled c x 1 = 765/1000 - score c x := by
  simp [scaled,score,TR,TF,specR,specF]

set_option maxHeartbeats 3200000 in
lemma low_scaled (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ scaled (covers false) (9/1000*x) (x+y) := by
  norm_num [scaled,covers,countsR,countsF,Fin.sum_univ_succ]
  rw [← sub_nonneg]
  ring_nf
  positivity


set_option maxHeartbeats 3200000 in
lemma mid_scaled (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ scaled (covers true) (195/10000*x+9/1000*y) (x+y) := by
  norm_num [scaled,covers,countsR,countsF,Fin.sum_univ_succ]
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma score_cases (t : ℝ) (h : 0 ≤ t) (h' : t ≤ 1/4) :
    (∃ b, score (covers b) t ≤ 765/1000) ∨ (1+(1-4*t)^8)/2 ≤ 765/1000 := by
  rcases le_total t (9/1000) with ha|ha
  · left; refine ⟨false, ?_⟩
    have hp := low_scaled (1000/9*t) (1-1000/9*t) (by linarith) (by linarith)
    rw [show 9/1000*(1000/9*t) = t by ring,
        show 1000/9*t+(1-1000/9*t) = 1 by ring,scaled_one] at hp
    linarith
  rcases le_total t (195/10000) with hb|hb
  · left; refine ⟨true, ?_⟩
    let x := (t-9/1000)*(2000/21)
    have hp := mid_scaled x (1-x) (by unfold x; linarith) (by unfold x; linarith)
    rw [show 195/10000*x + 9/1000*(1-x) = t by unfold x;ring,
        show x+(1-x) = 1 by ring,scaled_one] at hp
    linarith
  · right
    have hp : (1-4*t)^8 ≤ (922/1000 : ℝ)^8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith

set_option exponentiation.threshold 800 in
lemma code_gap : (2:ℝ)^374 * (652/1000)^607 < 1 := by norm_num
set_option exponentiation.threshold 800 in
lemma tail_gap : (2:ℝ)^234 * (765/1000)^607 < 1 := by norm_num
lemma discount_gap : 1 ≤ (441/1000:ℝ)^11 * (2:ℝ)^13 := by norm_num

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open Matrix
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
abbrev F := ZMod 2
lemma two_cases (t : F) : t = 0 ∨ t = 1 := by
  revert t
  decide

variable {G : Type} [AddCommGroup G] [Module F G] [Fintype G]

omit [Fintype G] in
lemma double_zero (a : G) : a + a = 0 := by
  have h : ((1:F)+1) • a = 0 := by rw [show (1:F)+1 = 0 by decide, zero_smul]
  simpa only [add_smul, one_smul] using h
abbrev Dual (V : Type) [AddCommGroup V] [Module F V] := V →ₗ[F] F
abbrev E (I : Type) := I → F
abbrev Word (n : ℕ) := E (Fin n)

variable {I J : Type} [Fintype I] [Fintype J]
variable {n : ℕ}

def dotF (x : E I) : Dual (E I) where
  toFun y := ∑ i, x i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a y := by simp [Finset.mul_sum, mul_left_comm]

lemma dot_def (x y : E I) : dotF x y = ∑ i, x i * y i := rfl
lemma dot_comm (x y : E I) : dotF x y = dotF y x := by simp [dot_def, mul_comm]
@[simp] lemma dot_zero : dotF (0 : E I) = 0 := by ext; simp [dot_def]
@[simp] lemma dot_add (x y : E I) : dotF (x+y) = dotF x + dotF y := by
  apply LinearMap.ext
  intro z
  rw [dot_comm, map_add, dot_comm z x, dot_comm z y, LinearMap.add_apply]

def dotLin : E I →ₗ[F] Dual (E I) where
  toFun := dotF
  map_add' := dot_add
  map_smul' a x := by rcases two_cases a with rfl|rfl <;> simp

def singleF (i : I) : E I := fun j => if i = j then 1 else 0

@[simp] lemma dot_single (x : E I) (i : I) : dotF (singleF i) x = x i := by
  simp [dot_def, singleF, ite_mul]

lemma word_card (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word,E,F,Fintype.card_fun,ZMod.card]

def asBool : F ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by rcases two_cases x with rfl|rfl <;> simp
  right_inv b := by cases b <;> simp


lemma sumF {R : Type} [AddCommMonoid R] (f : F → R) : ∑ i, f i = f 0 + f 1 := by
  rw [← Equiv.sum_comp asBool.symm,Fintype.sum_bool,add_comm]
  rfl

lemma card_E (I : Type) [Fintype I] : Fintype.card (E I) = 2 ^ Fintype.card I := by
  simp [E,F,ZMod.card,Fintype.card_fun]

lemma expect_pi (f : I → J → ℝ) :
    (𝔼 x : I → J, ∏ i, f i (x i)) = ∏ i, 𝔼 j, f i j := by
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,Finset.prod_div_distrib,
    Fintype.prod_sum,Fintype.card_fun,Finset.prod_const,Nat.cast_pow]

lemma expect_pick [Nonempty I] {f : I → ℝ} {a : ℝ} (h : (𝔼 x, f x) ≤ a) :
    ∃ i, f i ≤ a := by
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h
  exact ⟨i,hi⟩

end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}

def coin (q : ℝ) (x : F) := if x = 1 then q else 1-q
def iid (q : ℝ) (x : E A) := ∏ i, coin q (x i)
def ones (x : E A) := Fintype.card {i // x i = 1}

lemma coin_total (q : ℝ) : (∑ x, coin q x) = 1 := by
  rw [sumF]
  simp [coin]

lemma iid_nonneg {q : ℝ} (h : 0 ≤ q) (h' : q ≤ 1) (x : E A) : 0 ≤ iid q x :=
  Finset.prod_nonneg fun i _ => by unfold coin;split <;> linarith

lemma iid_total [DecidableEq A] (q : ℝ) : ∑ x : E A, iid q x = 1 := by
  unfold iid
  rw [← Fintype.prod_sum (fun (_ : A) j => coin q j)]
  simp [coin_total]

lemma iid_ones (q : ℝ) (x : E A) :
    iid q x = q ^ ones x * (1-q) ^ (Fintype.card A - ones x) := by
  unfold iid ones
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => x i = 1)]
  have h₁ (i : {i // x i = 1}) : coin q (x i) = q := if_pos i.property
  have h₀ (i : {i // ¬x i = 1}) : coin q (x i) = 1-q := if_neg i.property
  simp only [h₁,h₀,Finset.prod_const,Finset.card_univ,Fintype.card_subtype_compl]

lemma ones_le (x : E A) : ones x ≤ Fintype.card A :=
  Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun i => x i=1))

def massAt (n : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  q^i * (1-q)^(n-i) * n.choose i

lemma mode (n k : ℕ) (hk : k ≤ n) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ 1 ≤ ((n:ℝ)+1) * massAt n q k := by
  let q := (k:ℝ)/((n:ℝ)+1)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := by
    unfold q
    exact (div_lt_one (by positivity)).2 (by exact_mod_cast Nat.lt_succ_of_le hk)
  refine ⟨q,hq,hq'.le,?_⟩
  have hq0 : (n+1 : ℝ)*q = k := mul_div_cancel₀ _ (by positivity)
  have hr : 0 < 1-q := sub_pos.mpr hq'
  have hstep (i : ℕ) (hi : i < n) :
      (massAt n q (i+1)-massAt n q i)*((i:ℝ)+1) =
       q^i * (1-q)^(n-(i+1)) * n.choose i * (k - ((i:ℝ)+1)) := by
    have hc : (n.choose (i+1):ℝ) * (i+1:ℝ) = n.choose i * ((n:ℝ)-i) := by
      exact_mod_cast (show (n.choose (i+1):ℝ) * (i+1:ℝ) = n.choose i * ((n:ℝ)-i) by
        rw [← Nat.cast_sub hi.le];exact_mod_cast Nat.choose_succ_right_eq n i)
    unfold massAt
    rw [sub_mul,mul_assoc _ (Nat.cast _),hc,show n-i = n-(i+1)+1 by omega,pow_succ q,
      pow_succ (1-q),← hq0]
    ring
  have inc (i : ℕ) (hi : i < k) : massAt n q i ≤ massAt n q (i+1) := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (by positivity : (0:ℝ) < i+1)
    rw [hstep i (hi.trans_le hk)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hi))
  have dec (i : ℕ) (hi : i < n) (hik : k ≤ i) : massAt n q (i+1) ≤ massAt n q i := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left _ (by positivity : (0:ℝ) < i+1)
    rw [hstep i hi]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by exact_mod_cast Nat.le_succ_of_le hik))
  have hm (i : ℕ) (hi : i ≤ n) : massAt n q i ≤ massAt n q k := by
    rcases le_total i k with h|h
    · clear hi
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi ih => exact (inc i hi).trans ih
    · induction i, h using Nat.le_induction with
      | base => exact le_rfl
      | succ i hik ih => exact (dec i hi hik).trans (ih (by omega))
  have hsum : (∑ i ∈ Finset.range (n+1), massAt n q i) = 1 := by
    simp only [massAt,← add_pow]
    simp
  conv_lhs => rw [← hsum]
  rw [show (n:ℝ)+1 = (Finset.range (n+1)).card by simp,
    ← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => hm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))


lemma same_orbit (x y : E A) (h : ones x = ones y) :
    ∃ g : Equiv.Perm A, x ∘ g = y := by
  let e := Equiv.sumCompl (fun i => y i = 1)
  let f := Equiv.sumCompl (fun i => x i = 1)
  let p : {i // y i = 1} ≃ {i // x i = 1} := Fintype.equivOfCardEq h.symm
  let r : {i // ¬ y i = 1} ≃ {i // ¬ x i = 1} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
    exact congrArg (Fintype.card A - ·) h.symm)
  refine ⟨e.symm.trans ((Equiv.sumCongr p r).trans f),?_⟩
  funext i
  obtain ⟨u,rfl⟩ := e.surjective i
  simp only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases u with
  | inl a => exact (p a).property.trans a.property.symm
  | inr b =>
    exact ((two_cases _).resolve_right (r b).property).trans
      ((two_cases _).resolve_right b.property).symm

def bitset [DecidableEq A] (s : Finset A) : E A := fun a => if a ∈ s then 1 else 0
lemma bitset_ones [DecidableEq A] (s : Finset A) : ones (bitset s) = s.card := by
  rw [ones,Fintype.card_subtype]
  have h : (Finset.univ.filter (fun a => bitset s a = 1)) = s := by
    ext a
    by_cases ha : a ∈ s <;> simp [bitset,ha]
  rw [h]

lemma bitset_inj [DecidableEq A] : Function.Injective (bitset (A:=A)) := by
  intro s t h
  ext i
  have hi := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [bitset]

def shuffle [DecidableEq A] (f : E A → ℝ) (x : E A) : ℝ :=
  𝔼 g : Equiv.Perm A, f (x ∘ g)

lemma shuffle_const [DecidableEq A] (f : E A → ℝ) {x y : E A} (h : ones x = ones y) :
    shuffle f x = shuffle f y := by
  obtain ⟨g,rfl⟩ := same_orbit x y h
  rw [shuffle,shuffle,Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,
    ← Equiv.sum_comp (Equiv.mulLeft g) (fun p : Equiv.Perm A => f (x ∘ p))]
  rfl

lemma shuffle_iid [DecidableEq A] (q : ℝ) (f : E A → ℝ) :
    ∑ x, iid q x * shuffle f x = ∑ x, iid q x * f x := by
  have h (g : Equiv.Perm A) : ∑ x, iid q x * f (x ∘ g) = ∑ x, iid q x * f x := by
    let e := Equiv.arrowCongr g.symm (Equiv.refl F)
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : e x = x ∘ g := rfl
    rw [he]
    exact congrArg (· * f (x ∘ g)) (Equiv.prod_comp g (fun i => coin q (x i))).symm
  simp only [shuffle,Finset.mul_expect]
  rw [← Finset.expect_sum_comm]
  simp_rw [h]
  exact Fintype.expect_const _

lemma perm_upper [DecidableEq A] (f : E A → ℝ) (hf : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∑ x, iid q x * f x ≤ b) (x : E A) :
    shuffle f x ≤ (Fintype.card A+1 : ℝ) * b := by
  obtain ⟨q,hq,hq',hm⟩ := mode (Fintype.card A) (ones x) (ones_le x)
  have hn (x : E A) : 0 ≤ shuffle f x := Finset.expect_nonneg fun _ _ => hf _
  have h := hb q hq hq'
  rw [← shuffle_iid] at h
  let S := Finset.powersetCard (ones x) (Finset.univ : Finset A)
  let e : Finset A ↪ E A := ⟨bitset,bitset_inj⟩
  have hh := (Finset.sum_le_sum_of_subset_of_nonneg (s:=S.map e) (t:=Finset.univ)
    (f:=fun y => iid q y * shuffle f y) (Finset.subset_univ _)
    (fun y _ _ => mul_nonneg (iid_nonneg hq hq' y) (hn _))).trans h
  rw [Finset.sum_map] at hh
  have he (s : Finset A) (hs : s ∈ S) :
      iid q (e s) * shuffle f (e s) = iid q x * shuffle f x := by
    have hx : ones (e s) = ones x :=
      (bitset_ones s).trans (Finset.mem_powersetCard.mp hs).2
    rw [iid_ones,iid_ones,hx,shuffle_const f hx]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul] at hh
  have hs : S.card = (Fintype.card A).choose (ones x) := by simp [S]
  rw [hs,iid_ones] at hh
  refine (le_mul_of_one_le_left (hn x) hm).trans ?_
  rw [massAt,mul_assoc _ _ (shuffle _ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linear_combination hh

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}

def wtFin (z : Word n) : Fin (n+1) :=
  ⟨ones z,Nat.lt_succ_of_le (by simpa using ones_le z)⟩

lemma wt_card (j : Fin (n+1)) :
    (Finset.univ.filter (fun z : Word n => wtFin z = j)).card = n.choose j.val := by
  let e : Finset (Fin n) ↪ Word n := ⟨bitset,bitset_inj⟩
  have he : Finset.univ.filter (fun z : Word n => wtFin z = j) =
      (Finset.powersetCard j.val Finset.univ).map e := by
    ext z
    simp only [Finset.mem_map,Finset.mem_powersetCard,Finset.subset_univ,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · intro h
      let s := Finset.univ.filter (fun i => z i = 1)
      have hs : s.card = ones z := (Fintype.card_subtype _).symm
      refine ⟨s,hs.trans (congrArg Fin.val h),?_⟩
      ext i
      change bitset s i = z i
      rcases two_cases (z i) with hi|hi <;> simp [bitset,s,hi]
    · rintro ⟨s,hs,rfl⟩
      exact Fin.ext ((bitset_ones s).trans hs)
  rw [he,Finset.card_map,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

lemma by_wt (f : Fin (n+1) → ℝ) :
    ∑ z : Word n, f (wtFin z) = ∑ j, (n.choose j.val:ℝ) * f j := by
  rw [← Finset.sum_fiberwise (g:=wtFin)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g:=fun _ => f j) (fun _ hz => congrArg f (Finset.mem_filter.mp hz).2),
    Finset.sum_const,nsmul_eq_mul,wt_card]

abbrev Tag := Word 6
def classR (z : Tag) : Fin 4 := ![0,1,2,3,3,2,1] (wtFin z)
def classF (z : Tag) : Fin 3 := ![0,1,1,2,2,1,1] (wtFin z)

lemma sumR (f : Fin 4 → ℝ) : ∑ z, f (classR z) = ∑ i, countsR i * f i := by
  unfold classR
  rw [by_wt (fun i : Fin 7 => f (![0,1,2,3,3,2,1] i))]
  norm_num [Fin.sum_univ_succ,countsR,Nat.choose,show Fin.succ (2:Fin 3) = 3 by decide]
  ring

lemma sumC (f : Fin 3 → ℝ) : ∑ z, f (classF z) = ∑ i, countsF i * f i := by
  unfold classF
  rw [by_wt (fun i : Fin 7 => f (![0,1,1,2,2,1,1] i))]
  norm_num [Fin.sum_univ_succ,countsF,Nat.choose]
  ring

def parity (x : E A) := ∑ i, x i

lemma parity_ones (x : E A) : parity x = (ones x : F) := by
  rw [parity,← Fintype.sum_subtype_add_sum_subtype (fun i => x i = 1)]
  have h₁ (i : {i // x i = 1}) : x i = 1 := i.property
  have h₀ (i : {i // ¬x i = 1}) : x i = 0 := (two_cases _).resolve_right i.property
  simp only [h₁,h₀,Finset.sum_const,Finset.sum_const_zero,add_zero,Finset.card_univ,
    nsmul_eq_mul,mul_one,mul_zero]
  rfl

def extend (x : Word n) (a : F) : Word (n+1) := Fin.snoc (α:=fun _ => F) x a
def init (x : Word (n+1)) : Word n := fun i => x i.castSucc

@[simp] lemma init_extend (x : Word n) (a : F) : init (extend x a) = x := by
  ext i
  simp [init,extend]
@[simp] lemma end_extend (x : Word n) (a : F) : extend x a (Fin.last n) = a := by
  simp [extend]
lemma sum_extend (f : Word (n+1) → ℝ) :
    ∑ z, f z = ∑ x : Word n, ∑ b, f (extend x b) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => F)),Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl
lemma iid_extend (q : ℝ) (x : Word n) (a : F) :
    iid q (extend x a) = iid q x * coin q a := by
  rw [iid,Fin.prod_univ_castSucc]
  simp [iid,extend]
lemma parity_extend (x : Word n) (a : F) :
    parity (extend x a) = parity x + a := by
  rw [parity,Fin.sum_univ_castSucc]
  simp [parity,extend]


def tagR (e : Word 7) : Tag := fun i => e i.castSucc + e (Fin.last 6)
def tagF (e : Word 8) : Tag := tagR (init e)

lemma tagR_add (e f : Word 7) : tagR (e+f) = tagR e + tagR f := by
  ext i; simp only [tagR,Pi.add_apply]; ac_rfl
lemma tagF_add (e f : Word 8) : tagF (e+f) = tagF e + tagF f :=
  tagR_add _ _

def clear (z : Tag) (b : F) : Word 7 := extend (fun i => z i + b) b

lemma clear_tag (z : Tag) (b : F) : tagR (clear z b) = z := by
  ext i
  simp only [tagR,clear,extend,Fin.snoc_last,Fin.snoc_castSucc,add_assoc,double_zero,add_zero]

lemma sum_clear (f : Word 7 → ℝ) : ∑ z, f z = ∑ x : Tag, ∑ b, f (clear x b) := by
  rw [sum_extend,Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (fun _ : Fin 6 => b)) (fun z => f (extend z b))]
  rfl

lemma clear_zero (z : Tag) : clear z 0 = extend z 0 := by
  simp [clear]

lemma clear_flip (z : Tag) :
    clear z 1 = (fun i => clear z 0 i + 1) := by
  rw [clear_zero]
  funext i
  cases i using Fin.lastCases <;> simp only [clear,extend,Fin.snoc_last,Fin.snoc_castSucc,zero_add]

lemma iid_flip (q : ℝ) (x : E A) :
    iid q (fun i => x i + 1) = iid (1-q) x := by
  exact Finset.prod_congr rfl fun i _ => by
    rcases two_cases (x i) with h|h <;> simp [h,coin,double_zero]

lemma clear_parity (z : Tag) (b : F) :
    parity (clear z b) = (ones z : F) + b := by
  rw [clear,parity_extend,← parity_ones]
  unfold parity
  rw [Finset.sum_add_distrib]
  have h : (∑ _i : Fin 6, b) = 0 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he : ((6:ℕ):F) = 0 := by decide
    rw [he,zero_mul]
  rw [h,add_zero]


lemma iid_clear (q : ℝ) (z : Tag) :
    iid q (clear z 0) = q^(wtFin z).val * (1-q)^(6-(wtFin z).val)*(1-q) := by
  rw [clear_zero,iid_extend,iid_ones,Fintype.card_fin]
  simp [coin,wtFin]

lemma freqR (q : ℝ) (z : Tag) :
    iid q (clear z 0) + iid q (clear z 1) = specR (classR z) (q*(1-q)) := by
  rw [clear_flip,iid_flip,iid_clear,iid_clear,classR]
  generalize wtFin z = i
  fin_cases i <;> norm_num [specR] <;> ring_nf <;> rfl

lemma freqF (r : ℝ) (z : Tag) :
    iid r (clear z 0) * coin r (parity (clear z 0)) +
    iid r (clear z 1) * coin r (parity (clear z 1)) =
      specF (classF z) (r/2) := by
  rw [clear_flip,iid_flip,← clear_flip,iid_clear,iid_clear,clear_parity,clear_parity,classF,
    show ones z = (wtFin z).val from rfl]
  generalize wtFin z = i
  fin_cases i <;> norm_num [specF,coin] <;> (try simp (config := {decide := true}) only [ite_true,ite_false]) <;> ring_nf <;> rfl

lemma raw_test (q : ℝ) (f : Fin 4 → ℝ) :
    (∑ x : Word 7, iid q x * f (classR (tagR x))) =
      ∑ j, countsR j * specR j (q*(1-q)) * f j := by
  rw [sum_clear]
  simp only [clear_tag,sumF,← add_mul,freqR]
  simpa only [mul_assoc] using sumR (fun j => specR j (q*(1-q)) * f j)

lemma even_extend (r : ℝ) (x : Word 7) (f : Fin 3 → ℝ) :
    (∑ b, iid r (extend x b) * (if parity (extend x b) = 0 then
      f (classF (tagF (extend x b))) else 0)) =
      iid r x * coin r (parity x) * f (classF (tagR x)) := by
  have hh (b : F) : parity x + b = 0 ↔ b = parity x := by
    rw [← add_left_cancel_iff (a:=parity x) (b:=b) (c:=parity x),double_zero]
  simp [parity_extend,hh,iid_extend,tagF,mul_ite]

lemma checked_test (q : ℝ) (f : Fin 3 → ℝ) :
    (∑ x : Word 8, iid (2*(q*(1-q))) x *
      (if parity x = 0 then f (classF (tagF x)) else 0)) =
      ∑ j, countsF j * specF j (q*(1-q)) * f j := by
  rw [sum_extend]
  simp_rw [even_extend]
  rw [sum_clear]
  simp only [clear_tag,sumF,← add_mul,freqF,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simpa only [mul_assoc] using sumC (fun j => specF j (q*(1-q)) * f j)


lemma iid_xor [DecidableEq A] (q : ℝ) (f : E A → ℝ) :
    (∑ x, ∑ y, iid q x * iid q y * f (x+y)) = ∑ z, iid (2*(q*(1-q))) z * f z := by
  have hs (x : E A) :
      (∑ y, iid q x * iid q y * f (x+y)) = ∑ z, iid q x * iid q (x+z) * f z := by
    rw [← Equiv.sum_comp (Equiv.addLeft x) (fun y => iid q x * iid q y * f (x+y))]
    simp only [Equiv.coe_addLeft,← add_assoc,double_zero,zero_add]
  simp_rw [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [iid,← Finset.prod_mul_distrib,Pi.add_apply]
  rw [← Fintype.prod_sum (fun i b => coin q b * coin q (b+z i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sumF]
  rcases two_cases (z i) with h|h <;> simp [h,coin,double_zero] <;> ring

lemma checked_mass (q : ℝ) :
    (∑ x : Word 8, iid (2*(q*(1-q))) x * (if parity x = 0 then (1:ℝ) else 0)) =
    (1+(1-4*(q*(1-q)))^8)/2 := by
  rw [checked_test q (fun _ => 1)]
  norm_num [Fin.sum_univ_succ,specF,countsF]
  ring

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}

abbrev Mask (J : Type) := E J × E J
abbrev Msg (J : Type) := (J → Tag) × (J → Tag)
def screen (x : F) (t : Tag) : Tag := if x = 1 then t else 0
def visible (m : Mask J) (d : Msg J) : Msg J :=
  (fun i => screen (m.1 i) (d.1 i),fun i => screen (m.2 i) (d.2 i))

def localL (f : Tag → ℝ) (x : F) (t : Tag) : ℝ :=
  if x=1 then f t else if t=0 then 1 else 0
def rateL (f : Tag → ℝ) (x : E J) (d : J → Tag) :=
  ∏ i, localL f (x i) (d i)
def validL (f : Tag → ℝ) (x : F) (t : Tag) : ℝ := if x=1 then f t else 1

lemma local_screen (f : Tag → ℝ) (x : F) (t : Tag) :
    localL f x (screen x t) = validL f x t := by
  by_cases h : x=1 <;> simp [h,localL,screen,validL]

lemma prod_activated {R : Type} [CommMonoid R] (m : E J) (b : R) :
    (∏ i, if m i = 1 then b else 1) = b ^ ones m := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => m i = 1)]
  have h₁ (i : {i // m i = 1}) : (if m i = 1 then b else 1) = b := if_pos i.property
  have h₀ (i : {i // ¬m i = 1}) : (if m i = 1 then b else 1) = 1 := if_neg i.property
  simp only [h₁,h₀,Finset.prod_const,Finset.prod_const_one,one_pow,mul_one,Finset.card_univ,ones]

lemma localL_nn {f : Tag → ℝ} (hf : ∀ t, 0 < f t) (x : F) (t : Tag) :
    0 ≤ localL f x t := by
  unfold localL
  split_ifs <;> first | exact (hf t).le | norm_num

lemma sum_rateL {f : Tag → ℝ} (hf : ∀ t, 0 < f t)
    {k : ℕ} (hk : 0 < k) (h : ∑ z, (f z)^k ≤ 1) (m : E J) :
    ∑ d, (rateL f m d)^k ≤ 1 := by
  have hl (x : F) : ∑ z, (localL f x z)^k ≤ 1 := by
    by_cases hx : x = 1
    · simpa [localL,hx] using h
    · simp [localL,hx,ite_pow,zero_pow hk.ne']
  simp only [rateL,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i z => (localL f (m i) z)^k)]
  exact Finset.prod_le_one (fun _ _ => Finset.sum_nonneg fun _ _ =>
    pow_nonneg (localL_nn hf _ _) _) (fun _ _ => hl _)

namespace Cover
variable (c : Cover)

def lr (t : Tag) := c.raw (classR t)
def lf (t : Tag) := c.check (classF t)
def label (m : Mask J) (d : Msg J) := rateL c.lr m.1 d.1 * rateL c.lf m.2 d.2
def allowance (m : Mask J) :=
  c.r ^ ones m.1 * c.f ^ ones m.2 / c.factor ^ Fintype.card J
def good (m : Mask J) :=
  Finset.univ.filter fun d => 1 ≤ c.allowance m * c.label m d

def cost (n i j : ℕ) := c.pc^n * (c.pr^i * c.pf^j)

end Cover

namespace Valid
variable {c : Cover} (h : Valid c)
include h

lemma allowance_pos (m : Mask J) : 0 < c.allowance m :=
  div_pos (mul_pos (pow_pos h.hr _) (pow_pos h.hf _)) (pow_pos h.hc _)

lemma cost_pos (n i j : ℕ) : 0 < c.cost n i j :=
  mul_pos (pow_pos h.hpc _) (mul_pos (pow_pos h.hpr _) (pow_pos h.hpf _))

lemma lr (t : Tag) : 0 < c.lr t := h.posR _
lemma lf (t : Tag) : 0 < c.lf t := h.posF _

lemma card_bound (hk : 0 < c.k) (m : Mask J) :
    ((c.good m).card : ℝ) ≤ c.allowance m ^ c.k := by
  have hr : (∑ z, (c.lr z)^c.k) ≤ 1 := by
    simpa [Cover.lr, sumR (fun i => c.raw i^c.k)] using h.countR
  have hf : (∑ z, (c.lf z)^c.k) ≤ 1 := by
    simpa [Cover.lf, sumC (fun i => c.check i^c.k)] using h.countF
  have hn (d : Msg J) : 0 ≤ c.label m d := mul_nonneg
    (Finset.prod_nonneg fun _ _ => localL_nn h.lr _ _)
    (Finset.prod_nonneg fun _ _ => localL_nn h.lf _ _)
  have hs : (∑ d, c.label m d ^ c.k) ≤ 1 := by
    simp only [Fintype.sum_prod_type,Cover.label,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    exact (mul_le_mul (sum_rateL h.lr hk hr _) (sum_rateL h.lf hk hf _)
      (Finset.sum_nonneg fun _ _ => pow_nonneg (Finset.prod_nonneg fun _ _ =>
        localL_nn h.lf _ _) _) (by norm_num)).trans (by norm_num)
  calc
    _ = ∑ _ ∈ c.good m, (1 : ℝ) := by simp
    _ ≤ ∑ d ∈ c.good m, (c.allowance m * c.label m d)^c.k :=
      Finset.sum_le_sum fun _ hd => one_le_pow₀ (Finset.mem_filter.mp hd).2
    _ ≤ ∑ d, (c.allowance m * c.label m d)^c.k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        pow_nonneg (mul_nonneg (h.allowance_pos _).le (hn _)) _
    _ ≤ _ := by
      simp only [mul_pow,← Finset.mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg (h.allowance_pos _).le _) hs


lemma cost_control (m : Mask J) :
    ((441/1000:ℝ)^(ones m.1+ones m.2))^5 * (c.allowance m ^ c.k)^2 ≤
      c.cost (Fintype.card J) (ones m.1) (ones m.2) ^ 5 := by
  let i := ones m.1
  let j := ones m.2
  let n := Fintype.card J
  have ha := pow_le_pow_left₀ (by positivity) h.powerC n
  have hb := pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg h.hr.le _)) h.powerR i
  have hd := pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg h.hf.le _)) h.powerF j
  have h1 := h.hr
  have h2 := h.hf
  have h3 := h.hpr
  have h4 := h.hpf
  have h5 := h.hpc
  have h6 := h.hc
  have hw := mul_le_mul ha (mul_le_mul hb hd (by positivity) (by positivity))
    (by positivity) (by positivity)
  change ((441/1000:ℝ)^(i+j))^5 * ((c.r^i*c.f^j/c.factor^n)^c.k)^2 ≤
    (c.pc^n*(c.pr^i*c.pf^j))^5
  conv_lhs => rhs; rw [div_pow,div_pow]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  simp only [pow_add,mul_pow,one_pow,one_mul,← pow_mul] at hw ⊢
  convert hw using 1 <;> ring

end Valid

def book (m : Mask J) := (covers false).good m ∪ (covers true).good m
def bill (n i j : ℕ) : ℝ := (covers false).cost n i j + (covers true).cost n i j

lemma bill_pos (n i j : ℕ) : 0 < bill n i j :=
  add_pos ((covers_valid _).cost_pos ..) ((covers_valid _).cost_pos ..)

lemma book_bound (m : Mask J) (hp : (book m).Nonempty) :
    -(13/11:ℝ) * (ones m.1 + (ones m.2 : ℝ)) + (2/5)*Real.logb 2 (book m).card ≤
    1 + Real.logb 2 (bill (Fintype.card J) (ones m.1) (ones m.2)) := by
  let i := ones m.1
  let j := ones m.2
  let n := Fintype.card J
  let x := (441/1000:ℝ)
  have hx : 0 < x := by norm_num [x]
  have hd : -(13/11:ℝ) ≤ Real.logb 2 x := by
    have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) discount_gap
    rw [Real.logb_one,Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow] at hl
    norm_num at hl
    unfold x
    linarith
  have hu : ∃ b, (book m).card ≤ 2 * ((covers b).good m).card := by
    have h := Finset.card_union_le ((covers false).good m) ((covers true).good m)
    unfold book
    rcases le_total ((covers false).good m).card ((covers true).good m).card with h|h
    · exact ⟨true,by omega⟩
    · exact ⟨false,by omega⟩
  obtain ⟨b,hb⟩ := hu
  have hv := covers_valid b
  have hc : ((book m).card : ℝ)/2 ≤ (covers b).allowance m ^ (covers b).k := by
    apply le_trans _ (hv.card_bound (by cases b <;> decide) m)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact_mod_cast hb
  have hp' : (0:ℝ) < (book m).card := by exact_mod_cast Finset.card_pos.mpr hp
  have hb' : (covers b).cost n i j ≤ bill n i j := by
    cases b
    · exact le_add_of_nonneg_right ((covers_valid _).cost_pos n i j).le
    · exact le_add_of_nonneg_left ((covers_valid _).cost_pos n i j).le
  have h : (x^(i+j))^5 * (((book m).card : ℝ)/2)^2 ≤ (bill n i j)^5 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by positivity)).trans
      ((hv.cost_control m).trans (pow_le_pow_left₀ (hv.cost_pos n i j).le hb' 5))
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_pow,Real.logb_div hp'.ne' (by norm_num),Real.logb_pow] at hh
  change -(13/11:ℝ) * (i + (j:ℝ)) + 2/5*Real.logb 2 (book m).card ≤ 1+Real.logb 2 (bill n i j)
  norm_num at hh
  linarith [mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ i + (j:ℝ))]


lemma avg_pair (f : A × B → ℝ) : (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  simp only [Finset.expect_eq_sum_div_card,Finset.card_univ,Fintype.sum_prod_type,
    Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  rw [div_div, mul_comm (Fintype.card A:ℝ)]

lemma avg_mul (f : A → ℝ) (g : B → ℝ) :
    (𝔼 z : A × B, f z.1 * g z.2) = (𝔼 a, f a) * 𝔼 b, g b := by
  rw [avg_pair]
  simp only [← Finset.mul_expect,← Finset.expect_mul]

lemma avg_bits (g : F → ℝ) : (𝔼 b, g b) = (g 0 + g 1)/2 := by
  rw [Finset.expect_eq_sum_div_card,sumF]
  simp [F,ZMod.card]

lemma avg_power (J : Type) [Fintype J] (p : ℝ) :
    (𝔼 m : E J, p ^ ones m) = ((1+p)/2)^Fintype.card J := by
  simp_rw [← prod_activated]
  rw [expect_pi (fun (_ : J) (x : F) => if x = 1 then p else 1)]
  simp [avg_bits,div_pow]

lemma avg_cost {c : Cover} (h : Valid c) (J : Type) [Fintype J] :
    (𝔼 m : Mask J, c.cost (Fintype.card J) (ones m.1) (ones m.2)) ≤
      (652/1000:ℝ) ^ Fintype.card J := by
  simp only [Cover.cost,← Finset.mul_expect]
  rw [avg_mul (fun a => c.pr ^ ones a) (fun b => c.pf ^ ones b),avg_power,avg_power,
    ← mul_pow,← mul_pow,← mul_assoc]
  exact pow_le_pow_left₀ (by
    have := h.hpc; have := h.hpr; have := h.hpf; positivity) h.cheap _

lemma avg_bill (J : Type) [Fintype J] :
    (𝔼 m : Mask J, bill (Fintype.card J) (ones m.1) (ones m.2)) ≤
      2 * (652/1000:ℝ) ^ Fintype.card J := by
  unfold bill
  rw [Finset.expect_add_distrib,two_mul]
  exact add_le_add (avg_cost (covers_valid _) J) (avg_cost (covers_valid _) J)

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}

abbrev Bundle := Fin 7 ⊕ Fin 8 ⊕ Fin 8
abbrev Slots (J K : Type) := (J × Bundle) ⊕ K

def row (x : E (Slots J K)) (i : J) : E Bundle := fun j => x (.inl (i,j))
def rawPart (z : E Bundle) : Word 7 := fun i => z (.inl i)
def pairPart (z : E Bundle) : Word 8 :=
  fun i => z (.inr (.inl i)) + z (.inr (.inr i))

def packTag (x : E (Slots J K)) : Msg J :=
  ((fun i => tagR (rawPart (row x i))),(fun i => tagF (pairPart (row x i))))

def pass (x : E (Slots J K)) := ∀ i, parity (pairPart (row x i)) = 0

lemma pairPart_add (z w : E Bundle) : pairPart (z+w) = pairPart z + pairPart w := by
  ext i; simp only [pairPart,Pi.add_apply]; ac_rfl

lemma packTag_add (x y : E (Slots J K)) :
    packTag (x+y) = packTag x + packTag y := by
  apply Prod.ext
  · exact funext fun i => tagR_add (rawPart (row x i)) (rawPart (row y i))
  · refine funext fun i => ?_
    change tagF (pairPart (row x i + row y i)) = _
    rw [pairPart_add,tagF_add]
    rfl

lemma pass_add {x y : E (Slots J K)} (hx : pass x) (hy : pass y) : pass (x+y) := by
  intro i
  change parity (pairPart (row x i + row y i)) = 0
  rw [pairPart_add,show ∀ a b : Word 8, parity (a+b) = parity a + parity b by
    intro a b; simp [parity,Finset.sum_add_distrib],hx i,hy i,zero_add]

lemma iid_split [DecidableEq A] [DecidableEq B] (q : ℝ) (f : E A → E B → ℝ) :
    (∑ x : E (A ⊕ B), iid q x * f (x ∘ Sum.inl) (x ∘ Sum.inr)) =
    ∑ a, ∑ b, iid q a * iid q b * f a b := by
  let e := Equiv.sumArrowEquivProdArrow A B F
  rw [← Fintype.sum_prod_type' (fun a b => iid q a * iid q b * f a b),
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [iid,Fintype.prod_sum_type]
  rfl

lemma bundle_test (q : ℝ) (f : Word 7 → ℝ) (g : Word 8 → ℝ) :
    (∑ z : E Bundle, iid q z * (f (rawPart z) * g (pairPart z))) =
      (∑ x, iid q x * f x) * ∑ y, iid (2*(q*(1-q))) y * g y := by
  rw [← iid_xor q g]
  let k := fun (a : Word 7) (b : E (Fin 8 ⊕ Fin 8)) => f a * g ((b ∘ Sum.inl) + (b ∘ Sum.inr))
  change (∑ z : E Bundle, iid q z * k (z ∘ Sum.inl) (z ∘ Sum.inr)) = _
  rw [iid_split q k, ← iid_split (A:=Fin 8) (B:=Fin 8) q (fun a b => g (a+b)), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold k
  ring

lemma sum_rows (J K : Type) [Fintype J] [Fintype K] (q : ℝ) (f : E Bundle → ℝ) :
    (∑ x : E (Slots J K), iid q x * ∏ i, f (row x i)) =
      (∑ z : E Bundle, iid q z * f z)^Fintype.card J := by
  let g := fun (a : E (J × Bundle)) (_ : E K) => ∏ i, f fun j => a (i,j)
  change (∑ x : E (Slots J K), iid q x * g (x ∘ Sum.inl) (x ∘ Sum.inr)) = _
  rw [iid_split q g]
  simp only [g,← Finset.sum_mul,← Finset.mul_sum,iid_total,mul_one]
  have hh : (∑ z : E Bundle, iid q z * f z)^Fintype.card J =
      ∏ _i : J, ∑ z : E Bundle, iid q z * f z := by simp
  rw [hh,Fintype.prod_sum,← Equiv.sum_comp (Equiv.curry J Bundle F)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  simp only [iid,Fintype.prod_prod_type]
  rfl


def fails (m : Mask J) (x : E (Slots J K)) : ℝ :=
  if pass x ∧ visible m (packTag x) ∉ book m then 1 else 0

def penalty (r : ℝ) (f : Tag → ℝ) (x : F) (d : Tag) :=
  if x = 1 then 1 / (r * f d) else 1

namespace Cover
variable (c : Cover)

def traceR (b : F) (z : Word 7) := penalty c.r c.lr b (tagR z)
def traceF (b : F) (z : Word 8) :=
  if parity z = 0 then penalty c.f c.lf b (tagF z) else 0

def costR (x : Word 7) := (1+1/(c.r*c.lr (tagR x)))/2
def costF (x : Word 8) :=
  if parity x = 0 then (1+1/(c.f*c.lf (tagF x)))/2 else 0

lemma meanR (x : Word 7) : (𝔼 b, c.traceR b x) = c.costR x := by
  simp [avg_bits,costR,traceR,penalty]

lemma meanF (x : Word 8) : (𝔼 b, c.traceF b x) = c.costF x := by
  by_cases h : parity x = 0 <;> simp [avg_bits,costF,traceF,penalty,h]

lemma row_cost (q : ℝ) :
    (∑ z : E Bundle, iid q z *
        (c.costR (rawPart z)*c.costF (pairPart z))) = TR c (q*(1-q)) * TF c (q*(1-q)) := by
  rw [bundle_test]
  exact congrArg₂ (·*·)
    (raw_test q (fun i => (1+1/(c.r*c.raw i))/2))
    (checked_test q (fun i => (1+1/(c.f*c.check i))/2))

end Cover

lemma weight_cancel {r : ℝ} {f : Tag → ℝ} (hr : 0 < r) (hf : ∀ d, 0 < f d)
    (m : E J) (d : J → Tag) :
    r ^ ones m * rateL f m (fun i => screen (m i) (d i)) *
      (∏ i, penalty r f (m i) (d i)) = 1 := by
  rw [← prod_activated,rateL,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [local_screen]
  by_cases h : m i = 1
  · simp only [h,validL,penalty,if_true,mul_one_div,div_self (mul_pos hr (hf _)).ne']
  · simp [h,validL,penalty]

lemma fails_cover (b : Bool) (m : Mask J) (x : E (Slots J K)) :
    fails m x ≤ (covers b).factor^Fintype.card J *
      ((∏ i, (covers b).traceR (m.1 i) (rawPart (row x i))) *
       (∏ i, (covers b).traceF (m.2 i) (pairPart (row x i)))) := by
  let c := covers b
  have hc : Valid c := covers_valid _
  have hnn (m : F) {r : ℝ} {f : Tag → ℝ} (hr : 0 < r) (hf : ∀ d, 0 < f d) (d : Tag) :
      0 ≤ penalty r f m d := by
    unfold penalty
    split
    · exact div_nonneg zero_le_one (mul_pos hr (hf _)).le
    · exact zero_le_one
  let T := ∏ i, c.traceR (m.1 i) (rawPart (row x i))
  let U := ∏ i, c.traceF (m.2 i) (pairPart (row x i))
  have ht : 0 ≤ T := Finset.prod_nonneg fun i _ => hnn _ hc.hr hc.lr _
  have hu : 0 ≤ U := by
    refine Finset.prod_nonneg fun i _ => ?_
    unfold Cover.traceF
    split
    · exact hnn _ hc.hf hc.lf _
    · exact le_rfl
  unfold fails
  split_ifs with h
  · have hx : visible m (packTag x) ∉ c.good m := by
      intro hx
      apply h.2
      cases b
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ hx
    have hm : c.allowance m * c.label m (visible m (packTag x)) ≤ 1 := by
      exact le_of_not_ge fun h' => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    have hr : c.r ^ ones m.1 * rateL c.lr m.1 (visible m (packTag x)).1 * T = 1 :=
      weight_cancel hc.hr hc.lr m.1 (packTag x).1
    have hf : c.f ^ ones m.2 * rateL c.lf m.2 (visible m (packTag x)).2 * U = 1 := by
      unfold U Cover.traceF
      simp only [h.1 _,if_true]
      exact weight_cancel hc.hf hc.lf m.2 (packTag x).2
    rw [Cover.allowance,Cover.label,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hc.hc _),one_mul] at hm
    change 1 ≤ c.factor ^ _ * (T*U)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm (mul_nonneg ht hu))
    exact (one_mul (1:ℝ)).symm.trans ((congrArg₂ (·*·) hr.symm hf.symm).trans (by ring))
  · exact mul_nonneg (pow_pos hc.hc _).le (mul_nonneg ht hu)


lemma fails_avg (b : Bool) (x : E (Slots J K)) :
    (𝔼 m, fails m x) ≤ (covers b).factor^Fintype.card J *
      ∏ i, ((covers b).costR (rawPart (row x i)) * (covers b).costF (pairPart (row x i))) := by
  let c := covers b
  refine (Finset.expect_le_expect fun m _ => fails_cover b m x).trans ?_
  rw [← Finset.mul_expect,avg_mul
    (fun m : E J => ∏ i, c.traceR (m i) (rawPart (row x i)))
    (fun m : E J => ∏ i, c.traceF (m i) (pairPart (row x i)))]
  rw [expect_pi (fun i z => c.traceR z (rawPart (row x i))),
    expect_pi (fun i z => c.traceF z (pairPart (row x i)))]
  simp_rw [Cover.meanR,Cover.meanF]
  rw [Finset.prod_mul_distrib]

lemma fails_check (x : E (Slots J K)) :
    (𝔼 m, fails m x) ≤ ∏ i, ((1:ℝ) * if parity (pairPart (row x i)) = 0 then 1 else 0) := by
  by_cases h : pass x
  · simp only [h _,if_true,mul_one,Finset.prod_const_one]
    rw [← Fintype.expect_const (ι:=Mask J) (1:ℝ)]
    exact Finset.expect_le_expect fun _ _ => by unfold fails;split <;> norm_num
  · have ht (m : Mask J) : fails m x = 0 := by simp [fails,h]
    simp only [ht,Finset.expect_const_zero]
    exact Finset.prod_nonneg fun _ _ => by split <;> norm_num

lemma fails_prob (J K : Type) [Fintype J] [Fintype K] (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∑ x : E (Slots J K), iid q x * 𝔼 m, fails m x) ≤ (765/1000:ℝ)^Fintype.card J := by
  rcases score_cases (q*(1-q)) (mul_nonneg hq (by linarith)) (by nlinarith [sq_nonneg (q-1/2)])
    with ⟨b,hb⟩ | hr
  · let c := covers b
    let f := fun z => c.costR (rawPart z) * c.costF (pairPart z)
    have hh : 0 ≤ score c (q*(1-q)) := by
      unfold score
      rw [mul_assoc,← c.row_cost]
      refine mul_nonneg (covers_valid b).hc.le (Finset.sum_nonneg fun z _ =>
        mul_nonneg (iid_nonneg hq hq' _) ?_)
      have h := covers_valid b
      apply mul_nonneg
      · unfold Cover.costR
        exact div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one
          (mul_pos h.hr (h.lr _)).le)) (by norm_num)
      · unfold Cover.costF
        split
        · exact div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one
            (mul_pos h.hf (h.lf _)).le)) (by norm_num)
        · exact le_rfl
    calc
      _ ≤ ∑ x : E (Slots J K), iid q x *
          (c.factor ^ Fintype.card J * ∏ i, f (row x i)) :=
        Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (fails_avg b _) (iid_nonneg hq hq' _)
      _ = score c (q*(1-q)) ^ Fintype.card J := by
        simp_rw [mul_left_comm (iid _ _) (c.factor ^ _),← Finset.mul_sum,sum_rows]
        rw [← mul_pow]
        unfold f score
        rw [c.row_cost,mul_assoc]
      _ ≤ _ := pow_le_pow_left₀ hh hb _
  · refine (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (fails_check x) (iid_nonneg hq hq' _)).trans ?_
    rw [sum_rows J K q (fun z => 1*(if parity (pairPart z) = 0 then 1 else 0)),
      bundle_test q (fun _ => 1) (fun y => if parity y = 0 then 1 else 0),checked_mass]
    simp only [mul_one,iid_total,one_mul]
    exact pow_le_pow_left₀ (by positivity) hr _

end Sharp
end ApproxStabilizerRank.PlaneProof
end

noncomputable section
open scoped BigOperators Classical

namespace ApproxStabilizerRank.PlaneProof
namespace Sharp

variable {H I J K A B : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype A] [Fintype B] {n : ℕ}

abbrev Draw (H J : Type) := (J → E H) × (J → E H)

def linearMask (r : Draw H J) : E H →ₗ[F] Mask J :=
  (LinearMap.pi (fun i => dotF (r.1 i))).prod (LinearMap.pi (fun i => dotF (r.2 i)))

lemma mask_add (r s : Draw H J) (w : E H) :
    linearMask (r+s) w = linearMask r w + linearMask s w := by
  ext <;> simp [linearMask]

lemma mask_onto {w : E H} (hw : w ≠ 0) (m : Mask J) :
    ∃ r : Draw H J, linearMask r w = m := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  have he := (two_cases _).resolve_left hj
  let v := fun b : F => if b = 1 then singleF j else 0
  have hv (b : F) : dotF (v b) w = b := by
    rcases two_cases b with rfl|rfl <;> simp [v,he]
  refine ⟨(fun i => v (m.1 i),fun i => v (m.2 i)),?_⟩
  ext <;> simp [linearMask,hv]

lemma mean_mask {w : E H} (hw : w ≠ 0) (f : Mask J → ℝ) :
    (𝔼 r, f (linearMask r w)) = 𝔼 m, f m := by
  have h (m : Mask J) :
      (𝔼 r, f (linearMask r w + m)) = 𝔼 r, f (linearMask r w) := by
    obtain ⟨s,rfl⟩ := mask_onto hw m
    simp only [← mask_add,Finset.expect_eq_sum_div_card]
    exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight s) (fun r => f (linearMask r w)))
  have h' (r : Draw H J) : (𝔼 m, f (linearMask r w + m)) = 𝔼 m, f m := by
    simp only [Finset.expect_eq_sum_div_card]
    exact congrArg (· / _) (Equiv.sum_comp (Equiv.addLeft (linearMask r w)) f)
  have hm := Finset.expect_comm Finset.univ Finset.univ (fun m r => f (linearMask r w + m))
  simp_rw [h,h',Fintype.expect_const] at hm
  exact hm

def spend (G : E H →ₗ[F] Mask J) :=
  ∑ w : E H, if w = 0 then 0 else
    bill (Fintype.card J) (ones (G w).1) (ones (G w).2)

lemma spend_nonneg (G : E H →ₗ[F] Mask J) : 0 ≤ spend G :=
  Finset.sum_nonneg fun _ _ => by split;exact le_rfl;exact (bill_pos ..).le

lemma mean_spend (H J : Type) [Fintype H] [Fintype J] :
    (𝔼 r : Draw H J, spend (linearMask r)) ≤
    2 ^ Fintype.card H * (2*(652/1000:ℝ)^Fintype.card J) := by
  unfold spend
  rw [Finset.expect_sum_comm]
  have he : (∑ _ : E H, (2*(652/1000:ℝ)^Fintype.card J)) =
      2 ^ Fintype.card H * (2*(652/1000:ℝ)^Fintype.card J) := by simp [card_E]
  rw [← he]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : w = 0
  · simp only [hw,if_true,Finset.expect_const_zero]; positivity
  simp only [hw,if_false]
  rw [mean_mask hw (fun m => bill (Fintype.card J) (ones m.1) (ones m.2))]
  exact avg_bill J


def danger (G : E H →ₗ[F] Mask J) (x : E (Slots J K)) :=
  ∑ w : E H, if w = 0 then 0 else fails (G w) x

lemma fails_nn (m : Mask J) (x : E (Slots J K)) : 0 ≤ fails m x := by
  unfold fails
  split <;> norm_num

lemma danger_nn (G : E H →ₗ[F] Mask J) (x : E (Slots J K)) : 0 ≤ danger G x :=
  Finset.sum_nonneg fun _ _ => by split;exact le_rfl;exact fails_nn _ _

lemma mean_danger (H : Type) [Fintype H] (x : E (Slots J K)) :
    (𝔼 p : Equiv.Perm (Slots J K), 𝔼 r : Draw H J, danger (linearMask r) (x ∘ p)) ≤
      2 ^ Fintype.card H * ((Fintype.card (Slots J K)+1 : ℝ)*(765/1000)^Fintype.card J) := by
  unfold danger
  simp_rw [Finset.expect_sum_comm]
  let a := (Fintype.card (Slots J K)+1 : ℝ)*(765/1000)^Fintype.card J
  have he : (∑ _ : E H, a) = 2 ^ Fintype.card H * a := by simp [card_E]
  rw [← he]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : w = 0
  · simp only [hw,if_true,Finset.expect_const_zero]; unfold a; positivity
  simp only [hw,if_false]
  have hs (p : Equiv.Perm (Slots J K)) :
      (𝔼 r, fails (linearMask r w) (x ∘ p)) = 𝔼 m, fails m (x ∘ p) :=
    mean_mask hw (fun m => fails m (x ∘ p))
  simp_rw [hs]
  exact perm_upper (fun y => 𝔼 m, fails m y)
    (fun _ => Finset.expect_nonneg fun _ _ => fails_nn _ _) (fails_prob J K) x

def loss (G : E H →ₗ[F] Mask J) (p : Slots J K ≃ Fin n)
    (v : Word n × Word n → ℝ) :=
  ∑ e, v e * danger G ((e.1+e.2) ∘ p)

lemma loss_nn (G : E H →ₗ[F] Mask J) (p : Slots J K ≃ Fin n)
    (v : Word n × Word n → ℝ) (hv : ∀ e, 0 ≤ v e) : 0 ≤ loss G p v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hv _) (danger_nn _ _)

lemma mean_loss (H : Type) [Fintype H] (p : Slots J K ≃ Fin n) (v : Word n × Word n → ℝ)
    (hv : ∀ e, 0 ≤ v e) (hs : ∑ e, v e ≤ 2) :
    (𝔼 g : Equiv.Perm (Slots J K), 𝔼 r : Draw H J, loss (linearMask r) (g.trans p) v) ≤
      2 * (2 ^ Fintype.card H * ((n+1:ℝ)*(765/1000)^Fintype.card J)) := by
  unfold loss
  simp_rw [Finset.expect_sum_comm,← Finset.mul_expect]
  have hn : Fintype.card (Slots J K) = n := (Fintype.card_congr p).trans (Fintype.card_fin _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hv _)
  have h := mean_danger H ((e.1+e.2) ∘ p)
  rw [hn] at h
  exact h


lemma choose_code (H J K : Type) [Fintype H] [Fintype J] [Fintype K]
    (hN : Fintype.card (Slots J K) = n) (v : Word n × Word n → ℝ)
    (hv : ∀ e, 0 ≤ v e) (hs : ∑ e, v e ≤ 2) :
    ∃ G : E H →ₗ[F] Mask J, ∃ p : Slots J K ≃ Fin n,
      spend G ≤ 4 * 2^Fintype.card H * (652/1000 : ℝ)^Fintype.card J ∧
      loss G p v ≤ 4 * 2^Fintype.card H * (n+1:ℝ) * (765/1000)^Fintype.card J := by
  let p := Fintype.equivOfCardEq (hN.trans (Fintype.card_fin n).symm)
  let a := 2 ^ Fintype.card H * (2*(652/1000:ℝ)^Fintype.card J)
  let b := 2 * (2 ^ Fintype.card H * ((n+1:ℝ)*(765/1000)^Fintype.card J))
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hmean : (𝔼 g : Equiv.Perm (Slots J K), 𝔼 r : Draw H J,
      (spend (linearMask r) * b + loss (linearMask r) (g.trans p) v * a)) ≤ a*b+b*a := by
    simp_rw [Finset.expect_add_distrib, ← Finset.expect_mul,Fintype.expect_const]
    exact add_le_add (mul_le_mul_of_nonneg_right (mean_spend H J) hb.le)
      (mul_le_mul_of_nonneg_right (mean_loss H p v hv hs) ha.le)
  obtain ⟨g,hg⟩ := expect_pick hmean
  obtain ⟨r,hr⟩ := expect_pick hg
  refine ⟨linearMask r,g.trans p,?_,?_⟩
  · have h : spend (linearMask r) ≤ 2*a := by
      apply le_of_mul_le_mul_right _ hb
      linarith [mul_nonneg (loss_nn (linearMask r) (g.trans p) v hv) ha.le]
    exact h.trans (le_of_eq (by unfold a;ring))
  · have h : loss (linearMask r) (g.trans p) v ≤ 2*b := by
      apply le_of_mul_le_mul_right _ ha
      linarith [mul_nonneg (spend_nonneg (linearMask r)) hb.le]
    exact h.trans (le_of_eq (by unfold b;ring))

end Sharp
end ApproxStabilizerRank.PlaneProof
end

open scoped BigOperators Classical
open ApproxStabilizerRank.PlaneProof.Sharp
set_option maxHeartbeats 800000 in
theorem solution
    (H J K : Type) [Fintype H] [Fintype J] [Fintype K] (n : ℕ)
    (hn : Fintype.card ((J × (Fin 7 ⊕ Fin 8 ⊕ Fin 8)) ⊕ K) = n)
    (v : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ)
    (hv : ∀ e, 0 ≤ v e) (hs : ∑ e, v e ≤ 2) :
    let A := (J × (Fin 7 ⊕ Fin 8 ⊕ Fin 8)) ⊕ K
    let M := (J → ZMod 2) × (J → ZMod 2)
    let D := (J → Fin 6 → ZMod 2) × (J → Fin 6 → ZMod 2)
    let r := fun (x : A → ZMod 2) (i : J) (j : Fin 7) => x (.inl (i,.inl j))
    let s := fun (x : A → ZMod 2) (i : J) (j : Fin 8) =>
      x (.inl (i,.inr (.inl j))) + x (.inl (i,.inr (.inr j)))
    let ok := fun x => ∀ i, ∑ j, s x i j = 0
    let d := fun (x : A → ZMod 2) (m : M) =>
      ((fun i => if m.1 i = 1 then (fun j : Fin 6 => r x i j.castSucc + r x i (Fin.last 6))
          else 0),
       (fun i => if m.2 i = 1 then (fun j : Fin 6 =>
          s x i j.castSucc.castSucc + s x i (Fin.last 6).castSucc) else 0))
    let wt := fun z : J → ZMod 2 => Fintype.card {i // z i = 1}
    ∃ (G : (H → ZMod 2) →ₗ[ZMod 2] M) (p : A ≃ Fin n)
      (L : M → Finset D) (P : ℕ → ℕ → ℝ),
      (∀ i j, 0 < P i j) ∧
      (∀ m : M, (L m).Nonempty →
        -(13/11 : ℝ) * (wt m.1 + (wt m.2 : ℝ)) + (2/5)*Real.logb 2 (L m).card ≤
          1 + Real.logb 2 (P (wt m.1) (wt m.2))) ∧
      (∑ w, if w = 0 then 0 else P (wt (G w).1) (wt (G w).2)) ≤
        4 * 2^Fintype.card H * (652/1000 : ℝ)^Fintype.card J ∧
      (∑ e, v e * ∑ w, if w = 0 then 0 else
        if ok ((e.1+e.2) ∘ p) ∧ d ((e.1+e.2) ∘ p) (G w) ∉ L (G w)
        then (1 : ℝ) else 0) ≤
        4 * 2^Fintype.card H * (n+1:ℝ) * (765/1000)^Fintype.card J := by
  obtain ⟨G,p,hb,he⟩ := choose_code H J K hn v hv hs
  refine ⟨G,p,book,bill (Fintype.card J),bill_pos _,book_bound,hb,?_⟩
  apply le_trans _ he
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hv e)
  refine Finset.sum_le_sum fun w _ => le_of_eq ?_
  by_cases hw : w = 0
  · simp only [hw,if_true]
  simp only [hw,if_false,fails]
  congr 1
