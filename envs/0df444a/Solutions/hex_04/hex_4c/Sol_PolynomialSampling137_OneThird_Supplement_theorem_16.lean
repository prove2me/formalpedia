-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T11:33:58.710849+00:00
-- url     : https://prove2.me/submissions/d3d07594-5432-42e9-a161-3d392293612c

import Definitions.hex_69.hex_56.Def_PolynomialSampling137_OneThird_AffineCubes
import Definitions.hex_14.hex_a2.Def_PolynomialSampling137_OneThird_Supplement_FlatSources

noncomputable section
open PolynomialSampling137.OneThird Finset
namespace Amplify89
open scoped ENNReal
abbrev B := ZMod 2
lemma bits (x : B) : x = 0 ∨ x = 1 := by revert x; decide
variable {s n t : ℕ} {p : ℝ}
variable {A D : Type} [Fintype A] [Fintype D]
lemma swap (g : A → D → ℝ) :
    uniformAverage (fun a => uniformAverage (g a)) =
      uniformAverage (fun d => uniformAverage (fun a => g a d)) := by
  unfold uniformAverage
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]
lemma avmono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : uniformAverage f ≤ uniformAverage g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (by positivity)
lemma avconst [Nonempty A] (r : ℝ) : uniformAverage (fun _ : A => r) = r := by
  simp [uniformAverage,mul_div_cancel_left₀, Fintype.card_ne_zero]
lemma avsum (g : A → D → ℝ) :
    uniformAverage (fun x => ∑ i, g x i) = ∑ i, uniformAverage (fun x => g x i) := by
  unfold uniformAverage
  rw [sum_comm,sum_div]
lemma avmul (g : A → ℝ) (k : ℝ) : uniformAverage (fun x => k * g x) = k * uniformAverage g := by
  unfold uniformAverage
  rw [← mul_sum,mul_div_assoc]
lemma avpair (g : A × D → ℝ) :
    uniformAverage g = uniformAverage (fun x => uniformAverage (fun y => g (x,y))) := by
  unfold uniformAverage
  rw [Fintype.sum_prod_type, Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring
lemma uniform [AddCommGroup A] [AddCommGroup D] (L : A → D)
    (hL : ∀ a b, L (a+b) = L a + L b) (hs : Function.Surjective L) (g : D → ℝ) :
    uniformAverage (fun a => g (L a)) = uniformAverage g := by
  have h (d : D) : uniformAverage (fun a => g (L a + d)) = uniformAverage (fun a => g (L a)) := by
    obtain ⟨c,rfl⟩ := hs d
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun a => by simp [hL])
  have e (a : A) : uniformAverage (fun d => g (L a + d)) = uniformAverage g := by
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft (L a)) _ _ (fun _ => rfl)
  have H := swap (fun d a => g (L a + d))
  simpa only [h,e,avconst] using H

abbrev Params (s t : ℕ) := Word s × (Fin t → Word s)
def V (v : Word t) (a : Params s t) := cubeVertex a.1 a.2 v
lemma linearV (v : Word t) (a b : Params s t) : V v (a+b) = V v a + V v b := by
  funext i
  simp [V,cubeVertex,mul_add,sum_add_distrib]
  abel
lemma singleV (v : Word t) (g : Word s → ℝ) :
    uniformAverage (fun a : Params s t => g (V v a)) = uniformAverage g := by
  apply uniform _ (linearV v)
  intro x
  exact ⟨(x,0),by funext k; simp [V,cubeVertex]⟩

lemma doubleV (v w : Word t) (h : v ≠ w) (g : Word s → Word s → ℝ) :
    uniformAverage (fun a : Params s t => g (V v a) (V w a)) =
      uniformAverage (fun x => uniformAverage (g x)) := by
  let L := fun a : Params s t => (V v a,V w a)
  have hs : Function.Surjective L := by
    rintro ⟨x,y⟩
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    let dir := fun i : Fin t => if i = j then y-x else (0:Word s)
    have e (b : Word s) (u : Word t) (k : Fin s) :
        V u (b,dir) k = b k + u j * (y k - x k) := by
      unfold V cubeVertex
      rw [sum_eq_single j]
      · simp [dir]
      · intro i _ hi; simp [dir,hi]
      · simp
    have neg (a b : B) : a + (b-a) = b := by abel
    have neg' (a b : B) : b + (b-a) = a := by
      revert a b; decide
    rcases bits (v j) with hv|hv <;> rcases bits (w j) with hw|hw
    · exact (hj (hv.trans hw.symm)).elim
    · exact ⟨(x,dir),Prod.ext (by funext k; simp [L,e,hv]) (by funext k; simp [L,e,hw,neg])⟩
    · exact ⟨(y,dir),Prod.ext (by funext k; simp [L,e,hv,neg']) (by funext k; simp [L,e,hw])⟩
    · exact (hj (hv.trans hw.symm)).elim
  exact (uniform L (fun a b => Prod.ext (linearV _ _ _) (linearV _ _ _)) hs
    (fun z => g z.1 z.2)).trans (avpair _)

def W (f : Word s → ℝ) (a : Params s t) := ∏ v, f (V v a)
lemma squareAv [Nonempty A] (g : A → ℝ) :
    (uniformAverage g)^2 ≤ uniformAverage (fun a => g a ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset A) (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold uniformAverage
  field_simp
  nlinarith

def splitDir (X : Type) (u : ℕ) : X × (Fin u → X) ≃ (Fin (u+1) → X) :=
  Fin.consEquiv (fun _ => X)

lemma prodSplit (f : Word s → ℝ) (x y : Word s) (h : Fin t → Word s) :
    W f (x,splitDir _ t (y,h)) = W f (x,h) * W f (x+y,h) := by
  let G := fun v : Word (t+1) => f (cubeVertex x (splitDir _ t (y,h)) v)
  have he (b : B) (v : Word t) :
      G (splitDir B t (b,v)) = f (cubeVertex (x + b • y) h v) := by
    unfold G
    congr 1
    funext i
    change x i + ∑ j, (Fin.cons b v : Word (t+1)) j * (Fin.cons y h : Fin (t+1) → Word s) j i = _
    rw [Fin.sum_univ_succ]
    simp [cubeVertex,add_assoc]
  change (∏ v, G v) = _
  rw [← Equiv.prod_comp (splitDir B t) G, Fintype.prod_prod_type,
    show (univ : Finset B) = {0,1} by decide]
  simp [he,W,V]

lemma avDir (g : (Fin (t+1) → Word s) → ℝ) :
    uniformAverage g = uniformAverage (fun h : Fin t → Word s =>
      uniformAverage (fun y : Word s => g (splitDir _ t (y,h)))) := by
  have e : uniformAverage g = uniformAverage (fun z => g (splitDir _ t z)) := by
    unfold uniformAverage
    rw [Equiv.sum_comp,Fintype.card_congr (splitDir (Word s) t)]
  rw [e,avpair,swap]

lemma recur (f : Word s → ℝ) (t : ℕ) :
    (cubeAverage t f)^2 ≤ cubeAverage (t+1) f := by
  have e (h : Fin t → Word s) (x : Word s) :
      uniformAverage (fun y => W f (x,h) * W f (x+y,h)) =
        uniformAverage (fun y => W f (y,h)) * W f (x,h) := by
    rw [avmul,mul_comm]
    congr 1
    unfold uniformAverage
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  change (uniformAverage (fun x : Word s => uniformAverage (fun h : Fin t → Word s => W f (x,h))))^2 ≤
    uniformAverage (fun x : Word s => uniformAverage (fun h : Fin (t+1) → Word s => W f (x,h)))
  simp_rw [avDir (t:=t) (s:=s),prodSplit,e]
  rw [swap, swap (fun x h => uniformAverage (fun y => W f (y,h)) * W f (x,h))]
  simp_rw [avmul,← sq]
  exact squareAv _

lemma cubeLower (t : ℕ) (f : Word s → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (uniformAverage f) ^ (2 ^ t) ≤ cubeAverage t f := by
  induction t with
  | zero =>
    have h (x : Word s) (d : Fin 0 → Word s) (v : Word 0) : cubeVertex x d v = x := by
      funext i; simp [cubeVertex]
    simp [cubeAverage,h,Word,avconst]
  | succ t ih =>
    rw [pow_succ,pow_mul]
    have hn : 0 ≤ uniformAverage f :=
      div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity)
    exact (pow_le_pow_left₀ (pow_nonneg hn _) ih 2).trans (recur f t)
end Amplify89
open PolynomialSampling137.OneThird Finset
namespace Restrict91
open MvPolynomial
abbrev F := ZMod 2
variable {s n t d r : ℕ}

lemma reduce (P : MvPolynomial (Fin t) F) (hP : P.totalDegree ≤ d) :
    DegreeLE d (fun x => eval x P) := by
  classical
  let cut := fun m : Fin t →₀ ℕ => Finsupp.mapRange (fun e => min e 1) (by simp) m
  let G := fun m => monomial (cut m) (coeff m P)
  refine ⟨∑ m ∈ P.support, G m, ?_, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro m hm
    unfold G
    rw [totalDegree_monomial _ (mem_support_iff.mp hm)]
    have h : cut m ≤ m := fun i => by simp [cut]
    exact (Finsupp.degree_mono h).trans ((Finset.le_sup (f:=fun m : Fin t →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
  · intro m hm i
    obtain ⟨l,hl,he⟩ := mem_biUnion.mp (support_sum hm)
    simp only [G,support_monomial,if_neg (mem_support_iff.mp hl),mem_singleton] at he
    simp [he,cut]
  · intro x
    dsimp only
    conv_rhs => rw [P.as_sum]
    rw [map_sum,map_sum]
    apply sum_congr rfl
    intro m _
    unfold G
    rw [eval_monomial,eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (subset_univ _) _ (by simp),
      Finsupp.prod_of_support_subset m (subset_univ _) _ (by simp)]
    apply prod_congr rfl
    intro i _
    rcases Amplify89.bits (x i) with h|h
    · by_cases he : m i = 0
      · simp [cut,h,he]
      · simp [cut,h,zero_pow he,min_eq_right (show 1 ≤ m i by omega)]
    · simp [h]

lemma restrictDegree (f : Word s → F) (hf : DegreeLE d f)
    (x : Word s) (h : Fin t → Word s) : DegreeLE d (fun v => f (cubeVertex x h v)) := by
  classical
  obtain ⟨P,hP,_,he⟩ := hf
  let L := fun i : Fin s => C (x i) + ∑ j : Fin t, X j * C (h j i)
  have hL (i) : (L i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    refine max_le (by simp) (totalDegree_finsetSum_le ?_)
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  let G := fun m : Fin s →₀ ℕ => C (coeff m P) * ∏ i ∈ m.support, L i ^ m i
  have hd : (∑ m ∈ P.support, G m).totalDegree ≤ d := by
    apply totalDegree_finsetSum_le
    intro m hm
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    apply le_trans _ ((Finset.le_sup (f:=fun m : Fin s →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
    apply sum_le_sum
    intro i _
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hL i))
  have e : (fun v => f (cubeVertex x h v)) = fun v => eval v (∑ m ∈ P.support, G m) := by
    funext v
    rw [← he]
    conv_lhs => rw [P.as_sum]
    rw [map_sum,map_sum]
    apply sum_congr rfl
    intro m _
    simp [G,eval_monomial,Finsupp.prod,L,cubeVertex]
  rw [e]
  exact reduce _ hd

end Restrict91
open PolynomialSampling137.OneThird.Supplement Amplify89
namespace Occupancy92
variable {k d a s n : ℕ}
def ball (k d : ℕ) : Finset (Finset (Fin k)) :=
  (range (min k d + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin k)))

lemma size : (ball k d).card = MonomialCount k d := by
  unfold ball MonomialCount
  rw [card_biUnion]
  · simp [card_powersetCard]
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro S hi hj
  exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

lemma memBall (u : Finset (Fin a)) (h : u.card ≤ d) : u ∈ ball a d := by
  refine mem_biUnion.mpr ⟨u.card, mem_range.mpr (Nat.lt_succ_of_le (le_min ?_ h)),
    mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  simpa using card_le_univ u

def features (d : ℕ) (v : Word a) : (ball a d) → B := fun U => ∏ i ∈ U.val, v i

open MvPolynomial in
lemma coord {ι : Type} [Fintype ι] (x : ι → Word a) (c : ι → B)
    (hc : ∑ i, c i • features d (x i) = 0)
    (g : Word a → B) (hg : DegreeLE d g) : ∑ i, c i * g (x i) = 0 := by
  obtain ⟨P,hP,hml,he⟩ := hg
  have he' (i) : g (x i) = ∑ m ∈ P.support, coeff m P * (∏ j ∈ m.support, x i j) := by
    rw [← he]
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro m hm
    rw [eval_monomial]
    congr 1
    apply prod_congr rfl
    intro j hj
    have hp := Finsupp.mem_support_iff.mp hj
    have hle := hml m hm j
    rw [show m j = 1 by omega]; exact pow_one _
  simp_rw [he',mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  have hs : m.support.card ≤ d := by
    apply le_trans _ ((Finset.le_sup (f:=fun m : Fin a →₀ ℕ => m.sum fun _ e => e) hm).trans hP)
    simpa [Finsupp.sum] using (sum_le_sum (s:=m.support) (f:=fun _ => 1) (g:=fun j => m j)
      (fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)))
  have hh := congrFun hc ⟨m.support,memBall _ hs⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,features,Pi.zero_apply] at hh
  simp_rw [mul_left_comm (c _) (coeff m P),← mul_sum,hh,mul_zero]

lemma imageBound (F : Word a → Word n) (hF : MapDegreeLE d F)
    (T : Set (Word n)) (hT : NoShortEvenRelation T (MonomialCount a d + 1))
    (S : Finset (Word n)) (hs : (↑S : Set (Word n)) ⊆ T)
    (hr : ∀ y ∈ S, ∃ v, F v = y) : S.card ≤ MonomialCount a d := by
  classical
  by_contra! h
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  choose x hx using fun y : A => hr y.val (hA y.property)
  have hi : LinearIndependent B (fun y : A => features d (x y)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c he i
    by_contra hn
    let U := univ.filter fun y : A => c y = 1
    let Y := U.image (fun y : A => y.val)
    have heq : Y.card = U.card := card_image_of_injective _ Subtype.val_injective
    have hsum : ∑ y : A, c y = 0 := by
      have e := congrFun he ⟨∅,memBall _ (by simp)⟩
      simpa [Finset.sum_apply,features] using e
    have sumY : ∑ y ∈ Y, y = 0 := by
      unfold Y
      rw [sum_image (Subtype.val_injective.injOn)]
      funext j
      rw [Finset.sum_apply]
      have hcoord := coord x c he (fun v => F v j) (hF j)
      simp_rw [hx] at hcoord
      rw [Pi.zero_apply,← show ∑ y : A, c y * y.val j = (0 : B) from hcoord]
      unfold U
      rw [sum_filter]
      apply sum_congr rfl
      intro y _
      rcases bits (c y) with e|e <;> simp [e]
    apply hT Y _ _ _ _ sumY
    · intro y hy
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact hs (hA z.property)
    · exact ⟨i.val,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,(bits _).resolve_left hn⟩)⟩
    · rw [heq,even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
      rw [← hsum]
      calc
        _ = ∑ _y ∈ U, (1:B) := by simp
        _ = _ := by
          unfold U
          rw [sum_filter]
          apply sum_congr rfl
          intro y _
          rcases bits (c y) with e|e <;> simp [e]
    · rw [heq,← Nat.succ_eq_add_one,← hc]
      exact (card_le_univ U).trans_eq (Fintype.card_coe _)
  have hd := hi.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe,size,hc] at hd
  omega

lemma noRelation {T : Set (Word n)} (hT : AffinelyIndependent T) (b : ℕ) :
    NoShortEvenRelation T b := by
  classical
  intro A hs ha he _ hz
  let e : A → T := fun y => ⟨y.val,hs y.property⟩
  have hi := LinearIndependent.comp hT e (by intro i j h; exact Subtype.ext (congrArg (fun z : T => z.val) h))
  have hh : ∑ i : A, (1:B) • Augment i.val = 0 := by
    simp only [one_smul]
    convert_to ∑ i ∈ A, Augment i = 0 using 1
    · exact sum_finset_coe Augment A
    funext j
    rw [Finset.sum_apply]
    cases j with
    | none =>
      simpa [Augment] using (ZMod.natCast_eq_zero_iff A.card 2).mpr (even_iff_two_dvd.mp he)
    | some j => simpa [Finset.sum_apply,Augment] using congrFun hz j
  obtain ⟨i,hi'⟩ := ha
  exact one_ne_zero ((Fintype.linearIndependent_iff.mp hi) (fun _ => 1) hh ⟨i,hi'⟩)


def hit (a : ℕ) (g : Word s → ℝ) (c : Params s a) := ∑ v : Word a, g (V v c)

lemma cardW (a : ℕ) : (Fintype.card (Word a) : ℝ) = 2^a := by
  simp [Word,ZMod.card]

lemma first (a : ℕ) (g : Word s → ℝ) :
    uniformAverage (hit a g) = 2^a * uniformAverage g := by
  unfold hit
  rw [avsum]
  simp_rw [singleV]
  rw [sum_const,card_univ,nsmul_eq_mul,cardW]

lemma second (a : ℕ) (g : Word s → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (θ : ℝ) (ht : uniformAverage g ≤ θ) :
    uniformAverage (fun c => hit a g c ^ 2) ≤
      2^a * ((1 + (2^a - 1) * θ) * uniformAverage g) := by
  let μ := uniformAverage g
  have hp (v w : Word a) : uniformAverage (fun c : Params s a => g (V v c) * g (V w c))
      ≤ μ*θ + (if v=w then μ-μ*θ else 0) := by
    by_cases e : v = w
    · subst w
      rw [if_pos rfl,add_sub_cancel]
      exact (avmono (g:=fun c : Params s a => g (V v c))
        fun c => mul_le_of_le_one_right (hg _).1 (hg _).2).trans_eq (singleV v g)
    · rw [if_neg e,add_zero,doubleV v w e (fun x y => g x * g y)]
      simp_rw [avmul]
      simp_rw [mul_comm (g _) (uniformAverage g)]
      rw [avmul]
      exact mul_le_mul_of_nonneg_left ht ((avconst 0).symm.le.trans (avmono fun x => (hg x).1))
  unfold hit
  simp_rw [sq,sum_mul,mul_sum,avsum]
  refine (sum_le_sum (fun v _ => sum_le_sum (fun w _ => hp v w))).trans_eq ?_
  simp [sum_add_distrib,nsmul_eq_mul,μ]
  ring

lemma sparse (u : Word n → ℝ) (m : ℕ)
    (hb : (univ.filter (fun y => u y ≠ 0)).card ≤ m) :
    (∑ y, u y)^2 ≤ m * ∑ y, u y ^ 2 := by
  let S := univ.filter (fun y => u y ≠ 0)
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) u
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have e (i : ℕ) (hi : i ≠ 0) : ∑ y ∈ S, u y ^ i = ∑ y, u y ^ i := by
    apply sum_subset (filter_subset _ _)
    intro y hy hn
    have h0 : u y = 0 := by simpa [S] using hn
    simp [h0,hi]
  have e1 := e 1 (by decide)
  simp only [pow_one] at e1
  rw [e1,e 2 (by decide)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity))

lemma cancel (m N θ η : ℝ) (hm : 0 ≤ m) (hn : 1 ≤ N) (ht : 0 ≤ θ) (he : 0 ≤ η)
    (h : (N*η)^2 ≤ m * (N * ((1 + (N - 1)*θ)*η))) :
    η ≤ m * (N⁻¹ + (1-N⁻¹)*θ) := by
  have hn' : 0 < N := by linarith
  apply le_of_mul_le_mul_left _ hn'
  have hu : N*η ≤ m*(1+(N-1)*θ) := by
    rcases he.eq_or_lt with e | e
    · rw [← e,mul_zero]
      have : 0 ≤ N - 1 := by linarith
      positivity
    · apply le_of_mul_le_mul_left _ (mul_pos hn' e)
      rw [← sq]
      exact h.trans_eq (by ring)
  exact hu.trans_eq (by field_simp)

lemma occupancy (d : ℕ) (Q : Word s → Word n)
    (hQ : MapDegreeLE d Q) (T : Set (Word n)) (ν : Word n → ℝ) (θ : ℝ)
    (hν : IsSubprobability ν) (hdom : ∀ y, ν y ≤ samplerMass Q y)
    (hsupp : SupportedOn ν T) (hθ : ∀ y, ν y ≤ θ) (a : ℕ)
    (hT : NoShortEvenRelation T (MonomialCount a d + 1)) :
    (∑ y, ν y) ≤ (MonomialCount a d : ℝ) *
      ((2 : ℝ) ^ (-(a : ℤ)) + (1 - (2 : ℝ) ^ (-(a : ℤ))) * θ) := by
  classical
  let g := fun y x => ν y / samplerMass Q y * (if Q x = y then (1:ℝ) else 0)
  have hg (y x) : 0 ≤ g y x ∧ g y x ≤ 1 := by
    have hl := hν.1 y
    have hm := hl.trans (hdom y)
    by_cases hx : Q x = y
    · simp only [g, if_pos hx, mul_one]
      refine ⟨by positivity,?_⟩
      rcases hm.eq_or_lt with e | e
      · simp [← e]
      · exact (div_le_one e).mpr (hdom y)
    · simp [g,hx]
  have hav (y) : uniformAverage (g y) = ν y := by
    unfold g
    rw [avmul]
    change ν y / samplerMass Q y * samplerMass Q y = ν y
    by_cases h : samplerMass Q y = 0
    · have e := le_antisymm ((hdom y).trans_eq h) (hν.1 y)
      simp [e]
    · exact div_mul_cancel₀ _ h
  let u := fun (c : Params s a) y => hit a (g y) c
  have point (c : Params s a) : (∑ y, u c y)^2 ≤
      (MonomialCount a d : ℝ) * ∑ y, u c y ^ 2 := by
    apply sparse
    apply imageBound (fun v => Q (V v c))
      (fun i => Restrict91.restrictDegree _ (hQ i) c.1 c.2) T hT
    · intro y hy
      by_contra hn
      have hz := (mem_filter.mp hy).2
      exact hz (by simp [u,hit,g,hsupp y hn])
    · intro y hy
      obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero (s:=univ)
        (f:=fun v => g y (V v c)) (mem_filter.mp hy).2
      refine ⟨v,?_⟩
      by_contra hn
      exact hv (by simp [g,hn])
  have hfirst (y) : uniformAverage (fun c => u c y) = 2^a * ν y := by
    unfold u
    rw [first,hav]
  have hsecond (y) : uniformAverage (fun c => u c y ^ 2) ≤
      2^a * ((1+(2^a-1)*θ)*ν y) := by
    exact (second a (g y) (hg y) θ ((hav y).le.trans (hθ y))).trans_eq (by rw [hav])
  rw [zpow_neg,zpow_natCast]
  apply cancel _ _ _ _ (by positivity) (one_le_pow₀ (by norm_num))
    ((hν.1 0).trans (hθ 0)) (sum_nonneg fun y _ => hν.1 y)
  have h := (squareAv (fun c => ∑ y, u c y)).trans (avmono point)
  rw [avsum,avmul,avsum] at h
  simp_rw [hfirst,← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum (fun y _ => hsecond y)).trans_eq (by rw [← mul_sum,← mul_sum])) (by positivity))

lemma vanish : ∑ v : Word (d+1), (1:B) • features d v = 0 := by
  funext u
  obtain ⟨k,hk⟩ := mem_biUnion.mp u.property
  have hcard := (mem_powersetCard.mp hk.2).2
  have hk' := mem_range.mp hk.1
  have hp : ∃ i, i ∉ u.val := by
    by_contra! h
    have hfull := eq_univ_iff_forall.mpr h
    rw [hfull,card_univ,Fintype.card_fin] at hcard
    omega
  obtain ⟨j,hj⟩ := hp
  let w := fun (i : Fin (d+1)) (b : B) => if i ∈ u.val then b else 1
  have hw (v : Word (d+1)) : features d v u = ∏ i, w i (v i) := by
    simp [w,features]
  simp only [Finset.sum_apply,one_smul,hw,Pi.zero_apply]
  rw [← Fintype.prod_sum w]
  apply prod_eq_zero (mem_univ j)
  simp [w,hj,B,ZMod.card]; decide

lemma repeatZero (F : Word (d+1) → Word n) (hF : MapDegreeLE d F)
    (T : Set (Word n)) (hT : NoShortEvenRelation T (2^(d+1))) (hs : ∀ v, F v ∈ T) :
    ∃ v, v ≠ 0 ∧ F v = F 0 := by
  classical
  let c := fun y => ∑ v : Word (d+1), if F v = y then (1:B) else 0
  let U := univ.filter (fun y => c y = 1)
  have ev (g : Word n → B) : ∑ y ∈ U, g y = ∑ v, g (F v) := by
    calc
      _ = ∑ y, c y * g y := by
        unfold U
        rw [sum_filter]
        apply sum_congr rfl
        intro y _
        rcases bits (c y) with e|e <;> simp [e]
      _ = _ := by
        unfold c
        simp_rw [sum_mul]
        rw [sum_comm]
        simp
  have hi : U ⊆ univ.image F := by
    intro y hy
    by_contra hn
    have he : ∀ v, F v ≠ y := by simpa using hn
    have h := (mem_filter.mp hy).2
    simp [c,he] at h
  by_contra! h
  apply hT U
  · intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp (hi hy)
    exact hs v
  · refine ⟨F 0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    unfold c
    rw [sum_eq_single 0]
    · simp
    · intro v _ hv
      simp [h v hv]
    · simp
  · rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
    have h1 := ev (fun _ => 1)
    simpa [Word,B,ZMod.card,show (2 : ZMod 2) = 0 by decide] using h1
  · apply (card_le_card hi).trans
    exact card_image_le.trans (by simp [Word,ZMod.card])
  · funext i
    rw [Finset.sum_apply,Pi.zero_apply,ev (fun y => y i)]
    simpa using coord (fun x : Word (d+1) => x) (fun _ => 1) vanish (fun v => F v i) (hF i)

variable {t : ℕ}

def axis (i : Fin t) : Word t := fun k => if k = i then 1 else 0
def basis (v : Word t) (j i : Fin t) := if i = j then v else axis i

lemma base (a : Params s t) : V 0 a = a.1 := by funext k; simp [V,cubeVertex]
lemma stepV (i : Fin t) (a : Params s t) : V (axis i) a = a.1 + a.2 i := by
  funext k
  simp [V,cubeVertex,axis]

lemma frame (v : Word t) (j : Fin t) (hj : v j = 1) (g : Params s t → ℝ) :
    uniformAverage (fun a : Params s t => g (a.1, fun i => V (basis v j i) a)) =
      uniformAverage g := by
  let L := fun a : Params s t => (a.1, fun i => V (basis v j i) a)
  have hi : Function.Injective L := by
    rintro ⟨x,h⟩ ⟨y,k⟩ he
    have e : x = y := congrArg Prod.fst he
    subst y
    have hh (i) : V (basis v j i) (x,h) = V (basis v j i) (x,k) :=
      congrFun (congrArg Prod.snd he) i
    have heq (i) (hi : i ≠ j) : h i = k i := by
      simpa [basis,hi,stepV] using hh i
    congr 1
    funext i
    by_cases h' : i = j
    · subst i
      funext b
      have hb := congrFun (hh j) b
      simp only [basis,ite_true,V,cubeVertex,add_right_inj] at hb
      rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => v i * k i b) (mem_univ j),
        hj,one_mul,one_mul] at hb
      have et : ∑ i ∈ univ.erase j, v i * h i b = ∑ i ∈ univ.erase j, v i * k i b := by
        apply sum_congr rfl
        intro i hi'
        rw [heq i (mem_erase.mp hi').1]
      rw [et] at hb
      exact add_right_cancel hb
    · exact heq i h'
  exact uniform L (fun a b => Prod.ext rfl (funext fun i => linearV _ a b))
    (Finite.surjective_of_injective hi) g

lemma cut (v : Word t) (j : Fin t) (hj : v j = 1) (f : Word s → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (a : Params s t) :
    W f a ≤ f a.1 * ∏ i, f (V (basis v j i) a) := by
  have coordj (i) : basis v j i j = if i = j then 1 else 0 := by
    by_cases hi : i=j <;> simp [basis,hi,axis,hj,Ne.symm]
  have same (i) : basis v j i i = 1 := by
    by_cases hi : i=j <;> simp [basis,hi,axis,hj]
  have hi : Function.Injective (basis v j) := by
    intro i l h
    by_cases e : i=j
    · subst i
      have hx := congrFun h j
      by_contra hn
      simp [coordj,Ne.symm hn] at hx
    by_cases e' : l=j
    · subst l
      have hx := congrFun h j
      simp [coordj,e] at hx
    have hx := congrFun h i
    simpa [basis,axis,e,e'] using hx
  have hn : (0:Word t) ∉ univ.image (basis v j) := by
    intro hm
    obtain ⟨i,_,h⟩ := mem_image.mp hm
    have he := same i
    simp [h] at he
  have hsub : W f a ≤ ∏ u ∈ insert 0 (univ.image (basis v j)), f (V u a) :=
    prod_le_prod_of_subset_of_le_one (subset_univ _) (fun i _ => (hf _).1) (fun i _ _ => (hf _).2)
  rwa [prod_insert hn,prod_image hi.injOn,base] at hsub

lemma avprod (w : Fin t → Word s → ℝ) :
    uniformAverage (fun h : Fin t → Word s => ∏ i, w i (h i)) =
      ∏ i, uniformAverage (w i) := by
  unfold uniformAverage
  rw [← Fintype.prod_sum w,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

lemma thinning (Q : Word s → Word n) (ν : Word n → ℝ)
    (hν : IsSubprobability ν) (hdom : ∀ y, ν y ≤ samplerMass Q y) :
    ∃ f : Word s → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      uniformAverage f = ∑ y, ν y ∧ (∀ x, ν (Q x) = 0 → f x = 0) ∧
      ∀ y, uniformAverage (fun x => if Q x = y then f x else 0) = ν y := by
  let f := fun x => ν (Q x) / samplerMass Q (Q x)
  have h (y) : uniformAverage (fun x => if Q x = y then f x else 0) = ν y := by
    have he (x) : (if Q x = y then f x else 0) =
        ν y / samplerMass Q y * (if Q x = y then 1 else 0) := by
      by_cases e : Q x = y <;> simp [f,e]
    simp_rw [he]
    rw [avmul]
    change ν y / samplerMass Q y * samplerMass Q y = _
    by_cases e : samplerMass Q y = 0
    · simp [le_antisymm ((hdom y).trans_eq e) (hν.1 y)]
    exact div_mul_cancel₀ _ e
  refine ⟨f,?_,?_,fun x e => by simp [f,e],h⟩
  · intro x
    have hl := hν.1 (Q x)
    have hm := hl.trans (hdom _)
    refine ⟨div_nonneg hl hm,?_⟩
    unfold f
    rcases hm.eq_or_lt with e|e
    · simp [← e]
    exact (div_le_one e).mpr (hdom _)
  · simp_rw [← h]
    rw [← avsum]
    simp

def event (Q : Word s → Word n) (f : Word s → ℝ) (v : Word t) (a : Params s t) :=
  if Q (V v a) = Q a.1 then W f a else 0

lemma eventBound (Q : Word s → Word n) (f : Word s → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (θ : ℝ) (ht : ∀ y, uniformAverage (fun x => if Q x = y then f x else 0) ≤ θ)
    (v : Word t) (hv : v ≠ 0) :
    uniformAverage (event Q f v) ≤ θ * uniformAverage f ^ t := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have hj' : v j = 1 := (bits _).resolve_left hj
  have hp : 0 ≤ uniformAverage f :=
    div_nonneg (sum_nonneg fun x _ => (hf x).1) (by positivity)
  let w := fun (x : Word s) (i : Fin t) (y : Word s) =>
    if i = j then (if Q y = Q x then f y else 0) else f y
  let g := fun a : Params s t => f a.1 * ∏ i, w a.1 i (a.2 i)
  have bound (a : Params s t) : event Q f v a ≤ g (a.1,fun i => V (basis v j i) a) := by
    by_cases he : Q (V v a) = Q a.1
    · have h (i) : w a.1 i (V (basis v j i) a) = f (V (basis v j i) a) := by
        by_cases e : i=j <;> simp [w,e,basis,he]
      simp only [event,if_pos he,g,h]
      exact cut _ _ hj' _ hf _
    · have h : w a.1 j (V (basis v j j) a) = 0 := by simp [w,basis,he]
      simp only [event,if_neg he,g,prod_eq_zero (f:=fun i => w a.1 i (V (basis v j i) a)) (mem_univ j) h,mul_zero,le_refl]
  refine (avmono bound).trans ((frame v j hj' g).le.trans ?_)
  rw [avpair]
  have hw (x : Word s) : uniformAverage (fun h : Fin t → Word s => g (x,h)) ≤
      (θ * uniformAverage f ^ (t-1)) * f x := by
    simp only [g]
    rw [avmul,avprod,mul_comm (f x),← mul_prod_erase _ _ (mem_univ j)]
    apply mul_le_mul_of_nonneg_right _ (hf x).1
    have he : ∏ i ∈ univ.erase j, uniformAverage (w x i) = uniformAverage f ^ (t-1) := by
      rw [prod_congr (g:=fun _ => uniformAverage f) rfl
        (fun i hi => by simp [w,(mem_erase.mp hi).1])]
      rw [prod_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [w] using ht (Q x)
  refine (avmono hw).trans_eq ?_
  rw [avmul,mul_assoc,← pow_succ,Nat.sub_add_cancel (by have := j.isLt; omega : 1 ≤ t)]

lemma collision (Q : Word s → Word n) (hQ : MapDegreeLE d Q)
    (T : Set (Word n)) (hT : NoShortEvenRelation T (2^(d+1)))
    (ν : Word n → ℝ) (θ : ℝ) (hν : IsSubprobability ν)
    (hdom : ∀ y, ν y ≤ samplerMass Q y) (hs : SupportedOn ν T) (hθ : ∀ y, ν y ≤ θ) :
    (∑ y, ν y) ^ CollisionExponent d ≤ ((2 : ℝ) ^ (d + 1) - 1) * θ := by
  classical
  obtain ⟨f,hf,he,hz,hav⟩ := thinning Q ν hν hdom
  let S := (univ : Finset (Word (d+1))).erase 0
  have point (a : Params s (d+1)) : W f a ≤ ∑ v ∈ S, event Q f v a := by
    have hnn : 0 ≤ W f a := prod_nonneg fun i _ => (hf _).1
    have hn (v) (_ : v ∈ S) : 0 ≤ event Q f v a := by unfold event; split <;> simp [hnn]
    by_cases e : W f a = 0
    · rw [e]
      exact sum_nonneg hn
    have hs' (v) : Q (V v a) ∈ T := by
      by_contra h
      exact e (prod_eq_zero (mem_univ v) (hz _ (hs _ h)))
    obtain ⟨v,hv,hvv⟩ := repeatZero (fun v => Q (V v a))
      (fun i => Restrict91.restrictDegree _ (hQ i) a.1 a.2) T hT hs'
    rw [base] at hvv
    simpa only [event,if_pos hvv] using
      single_le_sum hn (show v ∈ S from mem_erase.mpr ⟨hv,mem_univ _⟩)
  let η := uniformAverage f
  have hcard : (S.card : ℝ) = 2^(d+1) - 1 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),Nat.cast_sub (card_pos.mpr univ_nonempty)]
    simp [Word,ZMod.card]
  have ha : η^(2^(d+1)) ≤ ((2:ℝ)^(d+1)-1)*θ * η^(d+1) := by
    have hl : η^(2^(d+1)) ≤ uniformAverage (fun a : Params s (d+1) => W f a) := by
      rw [avpair]
      exact cubeLower _ f hf
    refine (hl.trans (avmono point)).trans ?_
    have swapS : uniformAverage (fun a => ∑ v ∈ S, event Q f v a) =
        ∑ v ∈ S, uniformAverage (event Q f v) := by
      unfold uniformAverage
      rw [sum_comm,sum_div]
    rw [swapS]
    refine (sum_le_sum fun v hv => eventBound Q f hf θ
      (fun y => (hav y).le.trans (hθ y)) v (mem_erase.mp hv).1).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hcard,mul_assoc]
  rw [← he]
  have hp : d+1 < 2^(d+1) := Nat.lt_two_pow_self
  have ht := (hν.1 0).trans (hθ 0)
  have hn : 0 ≤ η := (sum_nonneg (s:=univ) fun y _ => hν.1 y).trans_eq he.symm
  rcases hn.eq_or_lt with h|h
  · change η ^ CollisionExponent d ≤ _
    rw [← h,zero_pow (by unfold CollisionExponent; omega)]
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ht
  · apply le_of_mul_le_mul_right _ (pow_pos h (d+1))
    change η ^ CollisionExponent d * η ^ (d+1) ≤ _
    rw [← pow_add,show CollisionExponent d + (d+1) = 2^(d+1) by unfold CollisionExponent; omega]
    exact ha

lemma minimum {π : Word n → ℝ} (hπ : IsLaw π) (T : Set (Word n))
    (hs : SupportedOn π T) (hT : NoShortEvenRelation T (2^(d+1)))
    (r : ℕ) (hθ : ∀ y, π y ≤ (2:ℝ)^(-(r:ℤ))) (hr : d+1 ≤ r)
    (he : π ∈ PolySources (d+1) n) : MinimumDegree (d+1) π := by
  refine ⟨he,?_⟩
  rintro m hm ⟨s,Q,hQ,heq⟩
  have hd : MapDegreeLE d Q := by
    intro i
    obtain ⟨P,hP,hml,hev⟩ := hQ i
    exact ⟨P,hP.trans (by omega),hml,hev⟩
  have h := collision Q hd T hT π _ ⟨hπ.1,hπ.2.le⟩ (fun y => (congrFun heq y).le) hs hθ
  rw [hπ.2,one_pow,zpow_neg,zpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at h
  have hu : (2:ℝ)^(d+1) ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
  linarith

end Occupancy92

section

open PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement
open Finset MvPolynomial
namespace Interp84
variable {k d : ℕ}
abbrev Poly (k : ℕ) := MvPolynomial (Fin k) (ZMod 2)
def pt (S : Finset (Fin k)) : Word k := fun i => if i ∈ S then 1 else 0

def basis (S : Finset (Fin k)) : Poly k := ∏ i ∈ S, X i
lemma diag (S : Finset (Fin k)) : eval (pt S) (basis S) = 1 := by
  rw [basis,map_prod]
  exact prod_eq_one fun i hi => by simp [pt,hi]
lemma off {S T : Finset (Fin k)} (h : ¬ S ⊆ T) : eval (pt T) (basis S) = 0 := by
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
  rw [basis,map_prod]
  exact prod_eq_zero hi (by simp [pt,hn])

lemma interpolate (A : Finset (Finset (Fin k))) (small : ∀ S ∈ A, S.card ≤ d)
    (v : Finset (Fin k) → ZMod 2) :
    ∃ p : Poly k, p.totalDegree ≤ d ∧ (∀ i, degreeOf i p ≤ 1) ∧
      ∀ S ∈ A, eval (pt S) p = v S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨S,hs,hm⟩ := exists_max_image A Finset.card h
      obtain ⟨p,hp,hq,he⟩ := ih (A.erase S) (erase_ssubset hs)
        (fun T ht => small T (mem_of_mem_erase ht))
      let a := v S - eval (pt S) p
      refine ⟨p + C a * basis S, (totalDegree_add _ _).trans (max_le hp ?_),
        fun i => (degreeOf_add_le i _ _).trans (max_le (hq i) ?_),?_⟩
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_C,zero_add]
        refine (totalDegree_finsetProd S (fun i => (X i : Poly k))).trans ?_
        simpa [totalDegree_X] using small S hs
      · apply (degreeOf_C_mul_le _ _ _).trans
        refine (degreeOf_prod_le i S (fun j => (X j : Poly k))).trans ?_
        simp [degreeOf_X]
        split <;> simp
      · intro T ht
        rw [map_add,map_mul,eval_C]
        by_cases e : T = S
        · subst T
          rw [diag,mul_one]
          exact add_sub_cancel _ _
        · have ns : ¬ S ⊆ T := fun hst => e (eq_of_subset_of_card_le hst (hm T ht)).symm
          rw [off ns,mul_zero,add_zero,he T (mem_erase.mpr ⟨e,ht⟩)]
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨0,by simp,by simp,by simp⟩

def ball (k d : ℕ) : Finset (Finset (Fin k)) :=
  (range (min k d + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin k)))

lemma size : (ball k d).card = MonomialCount k d := by
  unfold ball MonomialCount
  rw [card_biUnion]
  · simp [card_powersetCard]
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro S hi hj
  exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

lemma bound : ∀ S ∈ ball k d, S.card ≤ d := by
  intro S hs
  obtain ⟨j,hj,hS⟩ := mem_biUnion.mp hs
  rw [(mem_powersetCard.mp hS).2]
  exact (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_right _ _)

lemma fit {N : ℕ} (v : Finset (Fin k) → Word N) :
    ∃ Q : Word k → Word N, MapDegreeLE d Q ∧ ∀ S ∈ ball k d, Q (pt S) = v S := by
  choose p hp hq he using fun i : Fin N =>
    interpolate (ball k d) bound (fun S => v S i)
  refine ⟨fun x i => eval x (p i),?_,?_⟩
  · intro i
    exact ⟨p i,hp i,fun m hm j => degreeOf_le_iff.mp (hq i j) m hm,fun _ => rfl⟩
  · intro S hS
    exact funext fun i => he i S hS

lemma point {N : ℕ} (Q : Word k → Word N) (x : Word k) :
    ((2:ℝ)^k)⁻¹ ≤ samplerMass Q (Q x) := by
  unfold samplerMass uniformAverage
  rw [show Fintype.card (Word k) = 2^k by simp [Word,ZMod.card],
    Nat.cast_pow,Nat.cast_ofNat,← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_trans (by simp : (1:ℝ) ≤ if Q x = Q x then 1 else 0)
    (single_le_sum (f := fun y => if Q y = Q x then (1:ℝ) else 0)
      (fun y _ => by split <;> norm_num) (mem_univ x))

end Interp84
open Interp84

lemma lower97 {N : ℕ} (k d : ℕ) (π : Word N → ℝ) (hπ : Flat k π) :
    BinomialTail k d ≤ BestOverlap d π := by
  classical
  obtain ⟨T,hT,rfl⟩ := hπ
  let e : Finset (Fin k) ≃ ↥T := Fintype.equivOfCardEq (by simp [hT])
  let v := fun S => (e S).val
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨Q,hQ,he⟩ := fit (d := d) v
  let U := (ball k d).image v
  have hU : U.card = MonomialCount k d := (card_image_of_injective _ inj).trans size
  have hi (y : Word N) (hy : y ∈ U) :
      ((2:ℝ)^k)⁻¹ ≤ min (samplerMass Q y) (UniformOn T y) := by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hy
    apply le_min
    · rw [← he S hS]
      exact point Q _
    · simp [UniformOn,show v S ∈ T from (e S).property,hT]
  have hn (y : Word N) : 0 ≤ min (samplerMass Q y) (UniformOn T y) := by
    apply le_min
    · unfold samplerMass uniformAverage
      exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
    · unfold UniformOn
      split <;> positivity
  calc
    BinomialTail k d = ∑ _y ∈ U, ((2:ℝ)^k)⁻¹ := by
      rw [BinomialTail,sum_const,hU,nsmul_eq_mul,zpow_neg,zpow_natCast,mul_comm]
    _ ≤ ∑ y ∈ U, min (samplerMass Q y) (UniformOn T y) := sum_le_sum hi
    _ ≤ overlap (samplerMass Q) (UniformOn T) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hn y)
    _ ≤ BestOverlap d (UniformOn T) := by
      unfold BestOverlap
      apply le_csSup _ (show overlap (samplerMass Q) (UniformOn T) ∈
        {w | ∃ μ ∈ PolySources d N, w = overlap μ (UniformOn T)} from
          ⟨samplerMass Q,⟨k,Q,hQ,rfl⟩,rfl⟩)
      refine ⟨∑ y, UniformOn T y,?_⟩
      rintro _ ⟨μ,_,rfl⟩
      exact sum_le_sum fun y _ => min_le_right _ _

end
namespace Occupancy92
variable {k n s d : ℕ}

lemma linearPart (Q : Word s → Word n) (hQ : MapDegreeLE 1 Q) :
    ∃ L : Word s →+ Word n, ∀ x, Q x = L x + Q 0 := by
  have hadd (x y : Word s) : Q (x+y) - Q 0 = (Q x - Q 0) + (Q y - Q 0) := by
    let X : Fin 4 → Word s := ![x+y,0,x,y]
    let c : Fin 4 → B := ![1,1,-1,-1]
    have h : ∑ i, c i • features 1 (X i) = 0 := by
      funext u
      obtain ⟨j,hj⟩ := mem_biUnion.mp u.property
      have hs := (mem_powersetCard.mp hj.2).2
      have hn := mem_range.mp hj.1
      rcases (show u.val.card = 0 ∨ u.val.card = 1 by omega) with e|e
      · simp [Finset.sum_apply,features,card_eq_zero.mp e,c,Fin.sum_univ_succ]; decide
      obtain ⟨i,hi⟩ := card_eq_one.mp e
      simp [Finset.sum_apply,features,hi,c,X,Fin.sum_univ_succ]
      exact CharTwo.add_self_eq_zero _
    funext i
    have hh := coord X c h (fun v => Q v i) (hQ i)
    simp only [Fin.sum_univ_succ,c,X,Matrix.cons_val_zero,Matrix.cons_val_succ,
      one_mul,neg_mul,Fin.sum_univ_zero] at hh
    simp only [Pi.sub_apply,Pi.add_apply]
    linear_combination (norm := abel) hh
  exact ⟨⟨⟨fun x => Q x - Q 0,sub_self _⟩,hadd⟩,fun x => (sub_add_cancel _ _).symm⟩

lemma cardRange (Q : Word s → Word n) (hQ : MapDegreeLE 1 Q)
    (T : Finset (Word n)) (ha : AffinelyIndependent (↑T : Set (Word n)))
    (A : Finset (Word n)) (hs : A ⊆ T) (hi : A ⊆ univ.image Q) :
    2^A.card ≤ 2 * (univ.image Q).card := by
  classical
  obtain ⟨L,hL⟩ := linearPart Q hQ
  choose x hx using fun y : A => (mem_image.mp (hi y.property)).imp fun _ h => h.2
  let e : A → (↑T : Set (Word n)) := fun y => ⟨y.val,hs y.property⟩
  have he := LinearIndependent.comp ha e
    (by intro i j h; exact Subtype.ext (congrArg (fun y : (↑T : Set (Word n)) => y.val) h))
  let z := fun c : A → B => ∑ y, c y • x y
  let F : (A → B) → B × ↥(univ.image Q) := fun c =>
    (∑ y, c y, ⟨Q (z c),mem_image_of_mem _ (mem_univ _)⟩)
  have hsum (c : A → B) :
      ∑ y, c y • y.val = L (z c) + (∑ y, c y) • Q 0 := by
    unfold z
    rw [map_sum,sum_smul,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [← hx y]
    rcases bits (c y) with h|h <;> simp [h,hL (x y)]
  have hf : Function.Injective F := by
    intro c b h
    have h1 : ∑ y, c y = ∑ y, b y := congrArg Prod.fst h
    have h2 : Q (z c) = Q (z b) := congrArg (fun a => a.2.val) h
    rw [hL (z c),hL (z b)] at h2
    have h3 : ∑ y, c y • y.val = ∑ y, b y • y.val := by
      rw [hsum,hsum,h1,add_right_cancel h2]
    have h4 : ∑ y, (c y - b y) • Augment y.val = 0 := by
      funext j
      cases j with
      | none => simpa [Finset.sum_apply,Augment,sum_sub_distrib] using sub_eq_zero.mpr h1
      | some i =>
        simpa [Finset.sum_apply,Augment,sub_mul,sum_sub_distrib] using
          sub_eq_zero.mpr (congrFun h3 i)
    exact funext fun y => sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp he)
      (fun y => c y - b y) h4 y)
  simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,B,ZMod.card] using Fintype.card_le_of_injective F hf

lemma tot (Q : Word s → Word n) : ∑ y, samplerMass Q y = 1 := by
  unfold samplerMass
  rw [← avsum]
  simp [avconst]

lemma miss (Q : Word s → Word n) (y) (hy : y ∉ univ.image Q) : samplerMass Q y = 0 := by
  have hh : ∀ x, Q x ≠ y := by simpa using hy
  simp [samplerMass,uniformAverage,hh]

lemma equalMass (Q : Word s → Word n) (hQ : MapDegreeLE 1 Q)
    (y) (hy : y ∈ univ.image Q) : samplerMass Q y = ((univ.image Q).card : ℝ)⁻¹ := by
  obtain ⟨L,hL⟩ := linearPart Q hQ
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  have h (z) (hz : z ∈ univ.image Q) : samplerMass Q z = samplerMass Q (Q x) := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    unfold samplerMass uniformAverage
    congr 1
    apply Fintype.sum_equiv (Equiv.addRight (x-w))
    intro i
    have he : Q (i+(x-w)) = Q x ↔ Q i = Q w := by
      rw [hL (i+(x-w)),hL x,hL i,hL w,map_add,map_sub]
      simp only [add_left_inj,← add_sub_assoc,sub_eq_iff_eq_add]
      rw [add_comm (L x) (L w),add_left_inj]
    simp only [Equiv.coe_addRight,he]
  have ht : (univ.image Q).card * samplerMass Q (Q x) = 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_congr rfl (fun z hz => (h z hz).symm)).trans
      ((sum_subset (subset_univ _) (fun z _ hz => miss Q z hz)).trans (tot Q))
  exact eq_inv_of_mul_eq_one_right ht

lemma ratio (m k : ℕ) (h : k+1 ≤ m) :
    (m:ℝ)*2^k ≤ ((k:ℝ)+1) * 2^(m-1) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Nat.cast_succ, Nat.add_sub_cancel,show (2:ℝ)^m = 2^(m-1)*2 by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    have hh : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^k)]

lemma source (T : Finset (Word n)) (hT : T.card = 2^k) :
    UniformOn T ∈ PolySources k n := by
  classical
  let e := (Fintype.equivOfCardEq (show Fintype.card (Word k) = Fintype.card T by
    simp [Word,ZMod.card,hT]) : Word k ≃ T)
  let Q := fun x => (e x).val
  have hi : Function.Injective Q := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨k,Q,?_,?_⟩
  · intro i
    obtain ⟨P,hP,hml,he⟩ := Interp84.interpolate univ
      (fun S _ => by simpa using card_le_univ (S : Finset (Fin k)))
      (fun S => Q (Interp84.pt S) i)
    refine ⟨P,hP,fun m hm j => MvPolynomial.degreeOf_le_iff.mp (hml j) m hm,?_⟩
    intro x
    let S := univ.filter fun j => x j = 1
    have hx : Interp84.pt S = x := by
      funext j
      rcases bits (x j) with h|h <;> simp [Interp84.pt,S,h]
    simpa only [hx] using he S (mem_univ _)
  funext y
  by_cases hy : y ∈ T
  · obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    have heq : Q x = y := congrArg Subtype.val hx
    rw [← heq]
    simp [UniformOn,show Q x ∈ T from (e x).property,hT,samplerMass,uniformAverage,hi.eq_iff,Word,ZMod.card]
  · have hn : y ∉ univ.image Q := by
      intro h
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact hy (e x).property
    simp [miss Q y hn,UniformOn,hy]

lemma upper (T : Finset (Word n)) (b : ℝ)
    (h : ∀ (s : ℕ) (Q : Word s → Word n), MapDegreeLE d Q →
      overlap (samplerMass Q) (UniformOn T) ≤ b) :
    BestOverlap d (UniformOn T) ≤ b := by
  apply csSup_le
  · let q := fun _ : Word 0 => (0 : Word n)
    refine ⟨overlap (samplerMass q) (UniformOn T),samplerMass q,⟨0,q,?_,rfl⟩,rfl⟩
    intro i
    exact ⟨0,by simp,by simp,by simp [q]⟩
  rintro _ ⟨_,⟨s,Q,hQ,rfl⟩,rfl⟩
  exact h s Q hQ

lemma small (T : Finset (Word n)) (hT : T.card = 2^k) (y : Word n) :
    UniformOn T y ≤ (2:ℝ)^(-(k:ℤ)) := by
  rw [UniformOn,hT,zpow_neg,zpow_natCast]
  split <;> norm_num

lemma prob (T : Finset (Word n)) (hT : T.card = 2^k) : IsLaw (UniformOn T) := by
  constructor
  · intro y; unfold UniformOn; split <;> positivity
  · simp [UniformOn,hT]

lemma generic (T : Finset (Word n)) (hT : T.card = 2^k)
    (ha : AffinelyIndependent (↑T : Set (Word n))) (d : ℕ) :
    BestOverlap d (UniformOn T) ≤ min 1 ((2 - (2:ℝ)^(-(k:ℤ))) * BinomialTail k d) := by
  apply upper
  intro s Q hQ
  let ν := fun y => min (samplerMass Q y) (UniformOn T y)
  have hp (y) : 0 ≤ ν y := le_min (by unfold samplerMass uniformAverage; positivity) ((prob T hT).1 y)
  have hu : ∑ y, ν y ≤ 1 :=
    (sum_le_sum fun y _ => min_le_right (samplerMass Q y) (UniformOn T y)).trans_eq (prob T hT).2
  have hv : SupportedOn ν T := fun y hy =>
    le_antisymm ((min_le_right _ _).trans_eq (by change y ∉ T at hy; simp [UniformOn,hy])) (hp y)
  refine le_min hu ?_
  exact (occupancy d Q hQ T ν _ ⟨hp,hu⟩ (fun y => min_le_left _ _) hv
    (fun y => (min_le_right _ _).trans (small T hT y)) k (noRelation ha _)).trans_eq
      (by unfold BinomialTail; ring)

lemma cap (T : Finset (Word n)) (Q : Word s → Word n) (b : ℝ)
    (h : ∀ y ∈ T ∩ univ.image Q, min (samplerMass Q y) (UniformOn T y) ≤ b) :
    overlap (samplerMass Q) (UniformOn T) ≤ ((T ∩ univ.image Q).card:ℝ) * b := by
  unfold overlap
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (le_of_eq (sum_subset (subset_univ (T ∩ univ.image Q)) ?_).symm) (sum_le_sum h)
  intro y _ hy
  apply le_antisymm _ (le_min (by unfold samplerMass uniformAverage; positivity) (by unfold UniformOn; split <;> positivity))
  by_cases e : y ∈ T
  · have hm : y ∉ univ.image Q := fun h => hy (mem_inter.mpr ⟨e,h⟩)
    exact (min_le_left _ _).trans_eq (miss _ _ hm)
  exact (min_le_right _ _).trans_eq (by simp [UniformOn,e])

lemma zeroBest (T : Finset (Word n)) (hT : T.card = 2^k)
    (ha : AffinelyIndependent (↑T : Set (Word n))) :
    BestOverlap 0 (UniformOn T) = (2:ℝ)^(-(k:ℤ)) := by
  apply le_antisymm
  · apply upper
    intro s Q hQ
    have hc := imageBound Q hQ T (noRelation ha _) (T ∩ univ.image Q)
      (fun _ hy => (mem_inter.mp hy).1)
      (fun _ hy => (mem_image.mp (mem_inter.mp hy).2).imp fun _ h => h.2)
    simp [MonomialCount] at hc
    exact (cap T Q _ (fun y _ => (min_le_right _ _).trans (small T hT y))).trans
      (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc))
  · simpa [BinomialTail,MonomialCount] using lower97 k 0 (UniformOn T) ⟨T,hT,rfl⟩

lemma oneBest (T : Finset (Word n)) (hT : T.card = 2^k)
    (ha : AffinelyIndependent (↑T : Set (Word n))) :
    BestOverlap 1 (UniformOn T) = (k+1:ℝ) * (2:ℝ)^(-(k:ℤ)) := by
  apply le_antisymm
  · apply upper
    intro s Q hQ
    let A := T ∩ univ.image Q
    by_cases h : A.card ≤ k+1
    · exact (cap T Q _ (fun y _ => (min_le_right _ _).trans (small T hT y))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))
    have h' : k+1 ≤ A.card := by omega
    have hc : 2^A.card ≤ 2 * (univ.image Q).card :=
      cardRange Q hQ T ha A inter_subset_left inter_subset_right
    rw [show A.card = A.card - 1 + 1 by omega,pow_succ] at hc
    have hm : (2:ℝ)^(A.card-1) ≤ (univ.image Q).card := by
      exact_mod_cast (show 2^(A.card-1) ≤ (univ.image Q).card by omega)
    refine (cap T Q _ (fun y hy => (min_le_left _ _).trans_eq (equalMass Q hQ y (mem_inter.mp hy).2))).trans ?_
    rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hm) (by positivity)).mpr
    exact (ratio A.card k h').trans (mul_le_mul_of_nonneg_left hm (by positivity))
  · have e : MonomialCount k 1 = k+1 := by
      cases k with
      | zero => simp [MonomialCount]
      | succ k => simp [MonomialCount,sum_range_succ,add_comm]
    simpa [BinomialTail,e,mul_comm] using lower97 k 1 (UniformOn T) ⟨T,hT,rfl⟩

lemma tail (k d : ℕ) (ε : ℝ) (hp : 0 < ε)
    (hd : (d:ℝ) ≤ (1/2 - ε)*k) :
    min 1 ((2 - (2:ℝ)^(-(k:ℤ))) * BinomialTail k d) ≤
      2 * Real.exp (-2 * ε^2 * k) := by
  let a := Real.exp (- (2*ε))
  let b := Real.exp (2*ε)
  have hl : Real.exp (4*ε^2*k) * (MonomialCount k d:ℝ) ≤ (a+b)^k := by
    rw [MonomialCount,Nat.cast_sum,mul_sum,add_pow]
    have hs : range (min k d + 1) ⊆ range (k+1) := range_mono (by omega)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by unfold a b; positivity))
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hj' := mem_range.mp hj
    have hjd : (j:ℝ) ≤ d := by exact_mod_cast (show j ≤ d by omega)
    unfold a b
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,Nat.cast_sub (by omega : j ≤ k)]
    nlinarith [mul_le_mul_of_nonneg_left (hjd.trans hd) hp.le]
  have hu : (a+b)^k ≤ (2:ℝ)^k * Real.exp (2*ε^2*k) := by
    rw [show 2*ε^2*(k:ℝ) = k * ((2*ε)^2/2) by ring, Real.exp_nat_mul,← mul_pow]
    apply pow_le_pow_left₀ (by unfold a b; positivity)
    have hh := Real.cosh_le_exp_half_sq (2*ε)
    rw [Real.cosh_eq] at hh
    unfold a b
    linarith
  have hb : BinomialTail k d ≤ Real.exp (-2*ε^2*k) := by
    rw [BinomialTail,zpow_neg,zpow_natCast,inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2^k)]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (4*ε^2*k))
    refine (hl.trans hu).trans_eq ?_
    rw [mul_left_comm (Real.exp _),← Real.exp_add]
    ring_nf
  exact (min_le_right _ _).trans (mul_le_mul (sub_le_self _ (by positivity)) hb
    (by unfold BinomialTail; positivity) (by norm_num))

open Filter in
lemma decay (k d : ℕ → ℕ) (g : ℕ → ℝ)
    (hk : Tendsto k atTop atTop) (hg : Tendsto g atTop atTop)
    (hd : ∀ᶠ j in atTop, (d j : ℝ) ≤ (k j : ℝ)/2 - g j * Real.sqrt (k j)) :
    Tendsto (fun j => min 1 ((2 - (2:ℝ)^(-(k j:ℤ))) * BinomialTail (k j) (d j)))
      atTop (nhds 0) := by
  have hlim : Tendsto (fun j => 2 * Real.exp (-2*(g j)^2)) atTop (nhds 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop (n:=2) (by decide)).comp hg).const_mul_atTop (by norm_num : (0:ℝ)<2))
    simpa [Function.comp_def,neg_mul] using h.const_mul (2:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with j
    have h : (2:ℝ)^(-(k j:ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    exact le_min (by norm_num) (mul_nonneg (by linarith) (by unfold BinomialTail; positivity))
  filter_upwards [hd,hk.eventually (eventually_gt_atTop 0),hg.eventually (eventually_gt_atTop 0)]
    with j hj hjk hjg
  have hkp : 0 < (k j : ℝ) := by exact_mod_cast hjk
  have hsq := Real.sq_sqrt hkp.le
  have hr : 0 < Real.sqrt (k j) := by positivity
  have he : g j / Real.sqrt (k j) * k j = g j * Real.sqrt (k j) := by
    field_simp
    nlinarith [congrArg (fun x => g j * x) hsq]
  refine (tail (k j) (d j) (g j / Real.sqrt (k j)) (by positivity) (by linarith)).trans_eq ?_
  rw [div_pow,hsq]
  field_simp

end Occupancy92
open Occupancy92 PolynomialSampling137.OneThird PolynomialSampling137.OneThird.Supplement Finset

theorem solution :
    (∀ (N k : ℕ) (T : Finset (Word N)), T.card = 2 ^ k →
      AffinelyIndependent (↑T : Set (Word N)) →
      MinimumDegree k (UniformOn T) ∧
      (∀ d : ℕ, BinomialTail k d ≤ BestOverlap d (UniformOn T) ∧
        BestOverlap d (UniformOn T) ≤ min 1
          ((2 - (2 : ℝ) ^ (-(k : ℤ))) * BinomialTail k d)) ∧
      BestOverlap 0 (UniformOn T) = (2 : ℝ) ^ (-(k : ℤ)) ∧
      BestOverlap 1 (UniformOn T) = (k + 1 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) ∧
      (∀ (ε : ℝ) (d : ℕ), 0 < ε → ε < 1/2 →
        (d : ℝ) ≤ (1/2 - ε) * k →
        min 1 ((2 - (2 : ℝ) ^ (-(k : ℤ))) * BinomialTail k d) ≤
          2 * Real.exp (-2 * ε ^ 2 * k))) ∧
    (∀ (N k d : ℕ) (π : Word N → ℝ), Flat k π →
      BinomialTail k d ≤ BestOverlap d π) ∧
    (∀ (k d : ℕ → ℕ) (g : ℕ → ℝ),
      Filter.Tendsto k Filter.atTop Filter.atTop →
      Filter.Tendsto g Filter.atTop Filter.atTop →
      (∀ᶠ j in Filter.atTop, (d j : ℝ) ≤ (k j : ℝ)/2 - g j * Real.sqrt (k j)) →
      Filter.Tendsto
        (fun j => min 1 ((2 - (2 : ℝ) ^ (-(k j : ℤ))) * BinomialTail (k j) (d j)))
        Filter.atTop (nhds 0)) := by
  refine ⟨?_,fun _ k d π => lower97 k d π,decay⟩
  intro n k T hT ha
  refine ⟨?_,fun d => ⟨lower97 k d _ ⟨T,hT,rfl⟩,generic T hT ha d⟩,
    zeroBest T hT ha,oneBest T hT ha,fun ε d hp _ hd => tail k d ε hp hd⟩
  have h := source T hT
  cases k with
  | zero => exact ⟨h,fun d hd => by omega⟩
  | succ k =>
    have hs : SupportedOn (UniformOn T) (↑T : Set (Word n)) := by
      intro y hy
      change y ∉ T at hy
      simp [UniformOn,hy]
    exact minimum (prob T hT) _ hs (noRelation ha _) (k+1) (small T hT) le_rfl h

end
