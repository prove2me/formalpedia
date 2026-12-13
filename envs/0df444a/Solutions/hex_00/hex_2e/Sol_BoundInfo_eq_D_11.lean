-- Prove2me | solution 1 for BoundInfo.eq_D_11
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:53:01.99636+00:00
-- url     : https://prove2.me/submissions/092bd1c6-5b6a-4c7e-b65e-485cf85287b0

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI

set_option autoImplicit false
open Classical
open BoundInfo in
theorem c1_reindex {U A B : Type*} [Fintype U] [Fintype A] [Fintype B] (r : U × B → ℝ)
    (e : A ≃ B) : mutualInfo (fun q : U × A => r (q.1, e q.2)) = mutualInfo r := by
  unfold mutualInfo entropy
  have h1 : ∀ u, ∑ a, r (u, e a) = ∑ b, r (u, b) := fun u => e.sum_comp fun b => r (u, b)
  have h2 : ∑ a, Real.negMulLog (∑ u, r (u, e a)) / Real.log 2 =
      ∑ b, Real.negMulLog (∑ u, r (u, b)) / Real.log 2 :=
    e.sum_comp fun b => Real.negMulLog (∑ u, r (u, b)) / Real.log 2
  have h3 : ∑ q : U × A, Real.negMulLog (r (q.1, e q.2)) / Real.log 2 =
      ∑ q : U × B, Real.negMulLog (r q) / Real.log 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ =>
      e.sum_comp fun b => Real.negMulLog (r (u, b)) / Real.log 2
  simp only [h1]
  rw [h2, h3]

open BoundInfo in
/-- Chain rule: the mutual information of `U` and `(A, S)`, sliced along `S`. -/
theorem c1_chain {U A S : Type*} [Fintype U] [Fintype A] [Fintype S] (r : U × A × S → ℝ) :
    mutualInfo r = entropy (fun u => ∑ s, ∑ a, r (u, a, s)) +
      ∑ s, (mutualInfo (fun q : U × A => r (q.1, q.2, s)) -
        entropy (fun u => ∑ a, r (u, a, s))) := by
  unfold mutualInfo entropy
  have h1 : ∀ u, ∑ b : A × S, r (u, b) = ∑ s, ∑ a, r (u, a, s) := fun u => by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [h1]
  have h2 : ∑ b : A × S, Real.negMulLog (∑ u, r (u, b)) / Real.log 2 =
      ∑ s, ∑ a, Real.negMulLog (∑ u, r (u, a, s)) / Real.log 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h3 : ∑ q : U × A × S, Real.negMulLog (r q) / Real.log 2 =
      ∑ s, ∑ q : U × A, Real.negMulLog (r (q.1, q.2, s)) / Real.log 2 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  rw [h2, h3, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

open BoundInfo in
theorem c1_scale {A : Type*} [Fintype A] (c : ℝ) (p : A → ℝ) :
    entropy (fun a => c * p a) = c * entropy p + (∑ a, p a) * (Real.negMulLog c / Real.log 2) := by
  unfold entropy
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog_mul]; ring

open BoundInfo in
theorem c1_scale_mi {U A : Type*} [Fintype U] [Fintype A] (c : ℝ) (p : U × A → ℝ) :
    mutualInfo (fun a => c * p a) =
      c * mutualInfo p + (∑ a, p a) * (Real.negMulLog c / Real.log 2) := by
  unfold mutualInfo
  simp only [← Finset.mul_sum]
  rw [c1_scale, c1_scale, c1_scale]
  have h1 : ∑ u, ∑ a, p (u, a) = ∑ q, p q := (Fintype.sum_prod_type p).symm
  have h2 : ∑ a, ∑ u, p (u, a) = ∑ q, p q := (Fintype.sum_prod_type_right p).symm
  rw [h1, h2]; ring

open BoundInfo in
theorem c1_push_sum {U T Z : Type*} [Fintype T] [Fintype Z] (p : U × T → ℝ) (W : T → Z → ℝ)
    (hW : IsChannel W) (u : U) : ∑ z, pushChannel p W (u, z) = ∑ t, p (u, t) := by
  unfold pushChannel
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ∑ z, p (u, t) * W t z = _
  rw [← Finset.mul_sum, (hW t).2, mul_one]

open BoundInfo in
/-- The less-noisy inequality holds for every finite (unnormalized) nonnegative measure. -/
theorem c1_measure {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J]
    {WZ : T → Z → ℝ} {WJ : T → J → ℝ} (hZ : IsChannel WZ) (hJ : IsChannel WJ)
    (h : LessNoisy WZ WJ) {k : ℕ} (p : Fin k × T → ℝ) (hp : ∀ a, 0 ≤ p a) :
    mutualInfo (pushChannel p WJ) ≤ mutualInfo (pushChannel p WZ) := by
  set m := ∑ a, p a with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun a _ => hp a
  rcases hm0.eq_or_lt with h0 | h0
  · have hz : p = fun _ => 0 := by
      funext a
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp a).1 h0.symm a (Finset.mem_univ a)
    rw [hz]
    simp [pushChannel, mutualInfo, entropy]
  · have hlaw : IsLaw (fun a => m⁻¹ * p a) :=
      ⟨fun a => mul_nonneg (inv_nonneg.2 hm0) (hp a), by
        rw [← Finset.mul_sum, ← hm, inv_mul_cancel₀ h0.ne']⟩
    have key : ∀ {O : Type _} [Fintype O] (W : T → O → ℝ), IsChannel W →
        mutualInfo (pushChannel (fun a => m⁻¹ * p a) W) =
          m⁻¹ * mutualInfo (pushChannel p W) + m * (Real.negMulLog m⁻¹ / Real.log 2) := by
      intro O _ W hW
      have e : pushChannel (fun a => m⁻¹ * p a) W = fun a => m⁻¹ * pushChannel p W a := by
        funext a
        simp only [pushChannel, Finset.mul_sum, mul_assoc]
      rw [e, c1_scale_mi, Fintype.sum_prod_type]
      simp only [c1_push_sum p W hW]
      rw [hm, Fintype.sum_prod_type]
    have key2 : ∀ {O : Type _} [Fintype O] (W : T → O → ℝ), IsChannel W →
        mutualInfo (pushChannel (fun a => m⁻¹ * p a) W) =
          m⁻¹ * mutualInfo (pushChannel p W) + m * (Real.negMulLog m⁻¹ / Real.log 2) := by
      intro O _ W hW
      have e : pushChannel (fun a => m⁻¹ * p a) W = fun a => m⁻¹ * pushChannel p W a := by
        funext a
        simp only [pushChannel, Finset.mul_sum, mul_assoc]
      rw [e, c1_scale_mi, Fintype.sum_prod_type]
      simp only [c1_push_sum p W hW]
      rw [hm, Fintype.sum_prod_type]
    have h1 := h k _ hlaw
    rw [key WJ hJ, key2 WZ hZ] at h1
    exact le_of_mul_le_mul_left (by linarith) (inv_pos.2 h0)

open BoundInfo in
/-- Slice-wise comparison: if for every `s` the two slices come from the same measure through the
two channels, the joint mutual informations compare. -/
theorem c1_slices {T Z J S : Type*} [Fintype T] [Fintype Z] [Fintype J] [Fintype S]
    {WZ : T → Z → ℝ} {WJ : T → J → ℝ} (hZ : IsChannel WZ) (hJ : IsChannel WJ)
    (h : LessNoisy WZ WJ) {k : ℕ} (p : S → Fin k × T → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    mutualInfo (fun q : Fin k × J × S => pushChannel (p q.2.2) WJ (q.1, q.2.1)) ≤
      mutualInfo (fun q : Fin k × Z × S => pushChannel (p q.2.2) WZ (q.1, q.2.1)) := by
  rw [c1_chain, c1_chain]
  simp only [c1_push_sum _ _ hZ, c1_push_sum _ _ hJ]
  refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => sub_le_sub_right ?_ _)
  exact c1_measure hZ hJ h (p s) (hp s)

open BoundInfo in
theorem c1_prod_channel {T Z : Type*} [Fintype Z] {W : T → Z → ℝ} (hW : IsChannel W) (n : ℕ) :
    IsChannel (prodChannel n W) := by
  intro t
  refine ⟨fun z => Finset.prod_nonneg fun i _ => (hW (t i)).1 (z i), ?_⟩
  unfold prodChannel
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  exact Finset.prod_eq_one fun i _ => (hW (t i)).2

open BoundInfo in
theorem c1_push_cons {U T Z : Type*} [Fintype T] (W : T → Z → ℝ) (n : ℕ)
    (p : U × (Fin (n + 1) → T) → ℝ) (u : U) (z : Z) (zs : Fin n → Z) :
    pushChannel p (prodChannel (n + 1) W) (u, Fin.consEquiv (fun _ => Z) (z, zs)) =
      ∑ t : T, ∑ ts : Fin n → T, p (u, Fin.consEquiv (fun _ => T) (t, ts)) *
        (W t z * prodChannel n W ts zs) := by
  unfold pushChannel
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => T)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ts _ => ?_
  congr 1
  unfold prodChannel
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv]

open BoundInfo in
theorem c1_main {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J]
    (WZ : T → Z → ℝ) (WJ : T → J → ℝ) (hZ : IsChannel WZ) (hJ : IsChannel WJ)
    (h : LessNoisy WZ WJ) (n : ℕ) :
    LessNoisy (prodChannel n WZ) (prodChannel n WJ) := by
  induction n with
  | zero =>
    intro k p _
    have e : (fun q : Fin k × (Fin 0 → J) => pushChannel p (prodChannel 0 WZ)
        (q.1, (Equiv.ofUnique (Fin 0 → J) (Fin 0 → Z)) q.2)) = pushChannel p (prodChannel 0 WJ) := by
      funext q
      simp [pushChannel, prodChannel]
    rw [← e, c1_reindex]
  | succ n ih =>
    intro k p hp
    rw [← c1_reindex (pushChannel p (prodChannel (n + 1) WJ)) (Fin.consEquiv (fun _ => J)),
      ← c1_reindex (pushChannel p (prodChannel (n + 1) WZ)) (Fin.consEquiv (fun _ => Z))]
    -- the mixed law: first output through `WZ`, the others through `WJ`
    let mid : Fin k × Z × (Fin n → J) → ℝ := fun q =>
      ∑ t : T, ∑ ts : Fin n → T, p (q.1, Fin.consEquiv (fun _ => T) (t, ts)) *
        (WZ t q.2.1 * prodChannel n WJ ts q.2.2)
    trans mutualInfo mid
    · have := c1_slices hZ hJ h (S := Fin n → J) (fun s a =>
        ∑ ts : Fin n → T, p (a.1, Fin.consEquiv (fun _ => T) (a.2, ts)) * prodChannel n WJ ts s)
        (fun s a => Finset.sum_nonneg fun ts _ => mul_nonneg (hp.1 _)
          ((c1_prod_channel hJ n ts).1 s))
      refine le_of_eq_of_le ?_ (this.trans_eq ?_)
      · congr 1
        funext ⟨u, j, s⟩
        change pushChannel p (prodChannel (n + 1) WJ) (u, Fin.consEquiv (fun _ => J) (j, s)) = _
        rw [c1_push_cons]
        unfold pushChannel
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ts _ => by ring
      · congr 1
        funext ⟨u, z, s⟩
        change pushChannel _ WZ (u, z) = _
        unfold pushChannel
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ts _ => by ring
    · have := c1_slices (c1_prod_channel hZ n) (c1_prod_channel hJ n) ih (S := Z) (fun z a =>
        ∑ t : T, p (a.1, Fin.consEquiv (fun _ => T) (t, a.2)) * WZ t z)
        (fun s a => Finset.sum_nonneg fun t _ => mul_nonneg (hp.1 _) ((hZ t).1 s))
      rw [← c1_reindex _ (Equiv.prodComm Z (Fin n → J)),
        ← c1_reindex _ (Equiv.prodComm Z (Fin n → Z))] at this
      refine le_of_eq_of_le ?_ (this.trans_eq ?_)
      · congr 1
        funext ⟨u, z, s⟩
        change _ = pushChannel _ (prodChannel n WJ) (u, s)
        unfold pushChannel
        change ∑ t : T, ∑ ts : Fin n → T, _ = _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ts _ => ?_
        simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
        ring
      · congr 1
        funext ⟨u, z, s⟩
        change pushChannel _ (prodChannel n WZ) (u, s) =
          pushChannel p (prodChannel (n + 1) WZ) (u, Fin.consEquiv (fun _ => Z) (z, s))
        rw [c1_push_cons]
        unfold pushChannel
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ts _ => ?_
        simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
        ring


theorem c2_mi_nonneg {U B : Type*} [Fintype U] [Fintype B] (p : U × B → ℝ)
    (hp : ∀ q, 0 ≤ p q) (hm : ∑ q, p q ≤ 1) : 0 ≤ BoundInfo.mutualInfo p := by
  set a : U → ℝ := fun u => ∑ b, p (u, b) with ha
  set c : B → ℝ := fun b => ∑ u, p (u, b) with hc
  have sa : ∑ u, a u = ∑ q, p q := (Fintype.sum_prod_type p).symm
  have sc : ∑ b, c b = ∑ q, p q := (Fintype.sum_prod_type_right p).symm
  have e1 : ∑ u, Real.negMulLog (a u) = -∑ q : U × B, p q * Real.log (a q.1) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [← Finset.sum_mul]
    rw [Real.negMulLog, neg_mul]
  have e2 : ∑ b, Real.negMulLog (c b) = -∑ q : U × B, p q * Real.log (c q.2) := by
    rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [← Finset.sum_mul]
    rw [Real.negMulLog, neg_mul]
  have key : ∀ q : U × B, p q - a q.1 * c q.2 ≤
      p q * Real.log (p q) - p q * Real.log (a q.1) - p q * Real.log (c q.2) := by
    rintro ⟨u, b⟩
    have hau : p (u, b) ≤ a u := Finset.single_le_sum (fun b _ => hp (u, b)) (Finset.mem_univ b)
    have hcb : p (u, b) ≤ c b :=
      Finset.single_le_sum (f := fun u => p (u, b)) (fun u _ => hp (u, b)) (Finset.mem_univ u)
    rcases (hp (u, b)).eq_or_lt with h0 | h0
    · rw [← h0] at hau hcb ⊢
      simp only [zero_mul, sub_zero, zero_sub, neg_nonpos]
      exact mul_nonneg hau hcb
    · have ha0 := h0.trans_le hau
      have hc0 := h0.trans_le hcb
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha0 hc0) h0)
      rw [Real.log_div (mul_pos ha0 hc0).ne' h0.ne', Real.log_mul ha0.ne' hc0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      have h3 : p (u, b) * (a u * c b / p (u, b) - 1) = a u * c b - p (u, b) := by
        field_simp
      rw [h3] at h2
      change p (u, b) - a u * c b ≤ p (u, b) * Real.log (p (u, b)) -
        p (u, b) * Real.log (a u) - p (u, b) * Real.log (c b)
      linarith
  have hs := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => key q
  simp only [Finset.sum_sub_distrib] at hs
  have h4 : ∑ q : U × B, a q.1 * c q.2 = (∑ q, p q) * ∑ q, p q := by
    rw [Fintype.sum_prod_type]
    change ∑ u, ∑ b, a u * c b = _
    rw [← Finset.sum_mul_sum, sa, sc]
  have hm0 : 0 ≤ ∑ q, p q := Finset.sum_nonneg fun q _ => hp q
  have h5 : BoundInfo.mutualInfo p = (∑ q, p q * Real.log (p q) -
      ∑ q : U × B, p q * Real.log (a q.1) - ∑ q : U × B, p q * Real.log (c q.2)) /
        Real.log 2 := by
    have e3 : ∑ q, Real.negMulLog (p q) = -∑ q, p q * Real.log (p q) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [Real.negMulLog, neg_mul]
    unfold BoundInfo.mutualInfo BoundInfo.entropy
    simp only [← Finset.sum_div]
    change (∑ u, Real.negMulLog (a u)) / _ + (∑ b, Real.negMulLog (c b)) / _ - _ = _
    rw [e1, e2, e3]; ring
  rw [h5]
  refine div_nonneg ?_ (Real.log_nonneg one_le_two)
  nlinarith


open BoundInfo in
/-- A deterministic interaction has at most one transcript. -/
theorem c2_unique {X Y : Type*} {n : ℕ} (π : KeyProtocol X Y n) (xs : Fin n → X) (ys : Fin n → Y)
    (ra : Fin π.a) (rb : Fin π.b) (t t' : Fin π.rounds → Fin π.M)
    (h : π.Produces xs ys ra rb t) (h' : π.Produces xs ys ra rb t') : t = t' := by
  have key : ∀ m : ℕ, ∀ i : Fin π.rounds, (i : ℕ) = m → t i = t' i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hpre : transcriptPrefix t i = transcriptPrefix t' i := by
        unfold transcriptPrefix
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        have hj : j < i := by
          have := h1
          rw [List.length_take] at this
          exact (lt_min_iff.1 this).1
        rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
        exact ih j (hi ▸ hj) _ rfl
      rw [h i, h' i, hpre]
  exact funext fun i => key i i rfl

open BoundInfo in
/-- The part of the protocol law that does not involve Eve's channel. -/
noncomputable def c2G {X Y : Type*} {n : ℕ} (pXY : X × Y → ℝ) (π : KeyProtocol X Y n)
    (ka kb : Fin π.K) (f : Fin π.rounds → Fin π.M) (t : Fin n → X × Y) : ℝ :=
  (∏ i, pXY (t i)) * ∑ ra : Fin π.a, ∑ rb : Fin π.b, π.pA ra * π.pB rb *
    (if π.Produces (fun i => (t i).1) (fun i => (t i).2) ra rb f ∧
      π.keyA (fun i => (t i).1) ra f = ka ∧ π.keyB (fun i => (t i).2) rb f = kb then 1 else 0)

theorem c2_alg (a b c d x y : ℝ) (h : x = y) : a * b * c * d * x = a * (c * d * y) * b := by
  subst h; ring

open BoundInfo in
theorem c2_law {X Y Z : Type*} [Fintype X] [Fintype Y] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (π : KeyProtocol X Y n) (ka kb : Fin π.K) (zs : Fin n → Z)
    (f : Fin π.rounds → Fin π.M) :
    π.law (withEve pXY W) ((ka, kb), (zs, f)) =
      ∑ t : Fin n → X × Y, c2G pXY π ka kb f t * prodChannel n W t zs := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  unfold KeyProtocol.law
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun ys _ => ?_
  unfold c2G prodChannel withEve
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ra _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun rb _ => ?_
  exact c2_alg _ _ _ _ _ _ rfl

open BoundInfo in
theorem c2_marg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (hW : IsChannel W) (π : KeyProtocol X Y n) (ka kb : Fin π.K)
    (f : Fin π.rounds → Fin π.M) :
    ∑ zs : Fin n → Z, π.law (withEve pXY W) ((ka, kb), (zs, f)) =
      ∑ t : Fin n → X × Y, c2G pXY π ka kb f t := by
  simp only [c2_law]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, (c1_prod_channel hW n t).2, mul_one]

open BoundInfo in
theorem c2_error {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (hW : IsChannel W) (π : KeyProtocol X Y n) :
    π.errorProb (withEve pXY W) = ∑ k : Fin π.K × Fin π.K, ∑ f : Fin π.rounds → Fin π.M,
      if k.1 ≠ k.2 then ∑ t : Fin n → X × Y, c2G pXY π k.1 k.2 f t else 0 := by
  unfold KeyProtocol.errorProb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : k.1 ≠ k.2
  · simp only [if_pos h]
    exact c2_marg pXY W hW π k.1 k.2 f
  · simp only [if_neg h, Finset.sum_const_zero]

open BoundInfo in
theorem c2_key {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (hW : IsChannel W) (π : KeyProtocol X Y n) :
    π.keyLawA (withEve pXY W) = fun ka => ∑ kb : Fin π.K, ∑ f : Fin π.rounds → Fin π.M,
      ∑ t : Fin n → X × Y, c2G pXY π ka kb f t := by
  funext ka
  unfold KeyProtocol.keyLawA
  refine Finset.sum_congr rfl fun kb _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => c2_marg pXY W hW π ka kb f

open BoundInfo in
theorem c2_leak {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (π : KeyProtocol X Y n) :
    π.leakage (withEve pXY W) =
      mutualInfo (fun q : Fin π.K × (Fin n → Z) × (Fin π.rounds → Fin π.M) =>
        pushChannel (fun a : Fin π.K × (Fin n → X × Y) => ∑ kb, c2G pXY π a.1 kb q.2.2 a.2)
          (prodChannel n W) (q.1, q.2.1)) := by
  unfold KeyProtocol.leakage
  congr 1
  funext ⟨ka, zs, f⟩
  simp only [c2_law, pushChannel, Finset.sum_mul]
  rw [Finset.sum_comm]

open BoundInfo in
theorem c2G_nonneg {X Y : Type*} {n : ℕ} (pXY : X × Y → ℝ) (hp : ∀ a, 0 ≤ pXY a)
    (π : KeyProtocol X Y n) (hπ : π.IsValid) (ka kb : Fin π.K) (f : Fin π.rounds → Fin π.M)
    (t : Fin n → X × Y) : 0 ≤ c2G pXY π ka kb f t := by
  unfold c2G
  refine mul_nonneg (Finset.prod_nonneg fun i _ => hp _) (Finset.sum_nonneg fun ra _ =>
    Finset.sum_nonneg fun rb _ => mul_nonneg (mul_nonneg (hπ.1.1 ra) (hπ.2.1.1 rb)) ?_)
  split_ifs <;> norm_num

open BoundInfo in
theorem c2G_mass {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ} (pXY : X × Y → ℝ)
    (hp : IsLaw pXY) (π : KeyProtocol X Y n) (hπ : π.IsValid) :
    ∑ t : Fin n → X × Y, ∑ w : Fin π.K × Fin π.K × (Fin π.rounds → Fin π.M),
      c2G pXY π w.1 w.2.1 w.2.2 t ≤ 1 := by
  have h1 : ∑ t : Fin n → X × Y, ∏ i, pXY (t i) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun i _ => hp.2
  rw [← h1]
  refine Finset.sum_le_sum fun t _ => ?_
  unfold c2G
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hp.1 _) ?_
  rw [Finset.sum_comm]
  have h2 : ∑ ra, ∑ rb, π.pA ra * π.pB rb = 1 := by
    rw [← Finset.sum_mul_sum, hπ.1.2, hπ.2.1.2, one_mul]
  refine le_of_le_of_eq ?_ h2
  refine Finset.sum_le_sum fun ra _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun rb _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (mul_nonneg (hπ.1.1 ra) (hπ.2.1.1 rb)) ?_
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun w : Fin π.K × Fin π.K × (Fin π.rounds → Fin π.M) =>
      π.Produces (fun i => (t i).1) (fun i => (t i).2) ra rb w.2.2 ∧
      π.keyA (fun i => (t i).1) ra w.2.2 = w.1 ∧
      π.keyB (fun i => (t i).2) rb w.2.2 = w.2.1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun v hv w hw => ?_
    obtain ⟨a1, a2, a3⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨b1, b2, b3⟩ := (Finset.mem_filter.1 hw).2
    have hf := c2_unique π _ _ ra rb _ _ a1 b1
    refine Prod.ext ?_ (Prod.ext ?_ hf)
    · rw [← a2, ← b2, hf]
    · rw [← a3, ← b3, hf]
  exact_mod_cast this

open BoundInfo in
theorem c2_leak_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ}
    (pXY : X × Y → ℝ) (hp : IsLaw pXY) (W : X × Y → Z → ℝ) (hW : IsChannel W)
    (π : KeyProtocol X Y n) (hπ : π.IsValid) : 0 ≤ π.leakage (withEve pXY W) := by
  rw [c2_leak]
  refine c2_mi_nonneg _ (fun q => Finset.sum_nonneg fun t _ => mul_nonneg
    (Finset.sum_nonneg fun kb _ => c2G_nonneg pXY hp.1 π hπ _ _ _ _)
    ((c1_prod_channel hW n t).1 _)) ?_
  refine le_of_eq_of_le ?_ (c2G_mass pXY hp π hπ)
  rw [Fintype.sum_prod_type]
  have h1 : ∀ ka : Fin π.K, ∑ q : (Fin n → Z) × (Fin π.rounds → Fin π.M),
      pushChannel (fun a : Fin π.K × (Fin n → X × Y) => ∑ kb, c2G pXY π a.1 kb q.2 a.2)
        (prodChannel n W) (ka, q.1) =
      ∑ f : Fin π.rounds → Fin π.M, ∑ t : Fin n → X × Y, ∑ kb, c2G pXY π ka kb f t := by
    intro ka
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact c1_push_sum (fun a : Fin π.K × (Fin n → X × Y) => ∑ kb, c2G pXY π a.1 kb f a.2)
      (prodChannel n W) (c1_prod_channel hW n) ka
  refine (Finset.sum_congr rfl fun ka _ => h1 ka).trans ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → X × Y))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ka _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := (Finset.univ : Finset (Fin π.K)))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]

open BoundInfo in
theorem c2_main {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    (pXY : X × Y → ℝ) (hp : IsLaw pXY) (WZ : X × Y → Z → ℝ) (WJ : X × Y → J → ℝ)
    (hZ : IsChannel WZ) (hJ : IsChannel WJ) (h : LessNoisy WZ WJ) :
    secretKeyRate (withEve pXY WZ) ≤ secretKeyRate (withEve pXY WJ) := by
  unfold secretKeyRate
  refine iSup_mono fun π => iSup_mono' fun hs => ⟨?_, le_rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨h1, ?_, ?_, ?_⟩
  · simp only [c2_error pXY WZ hZ] at h2
    simpa only [c2_error pXY WJ hJ] using h2
  · simp only [c2_key pXY WZ hZ] at h3
    simpa only [c2_key pXY WJ hJ] using h3
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun n => c2_leak_nonneg pXY hp WJ hJ (π n) (h1 n)) fun n => ?_
    change (π n).leakage _ ≤ (π n).leakage _
    rw [c2_leak, c2_leak]
    exact c1_slices (c1_prod_channel hZ n) (c1_prod_channel hJ n) (c1_main WZ WJ hZ hJ h n)
      (fun f a => ∑ kb, c2G pXY (π n) a.1 kb f a.2)
      (fun f a => Finset.sum_nonneg fun kb _ => c2G_nonneg pXY hp.1 (π n) (h1 n) _ _ _ _)

open BoundInfo in
theorem b2_none {U L : Type*} [Fintype L] (p : U × L → ℝ) (ε : ℝ) (u : U) :
    pushChannel p (bec ε) (u, none) = ε * ∑ l, p (u, l) := by
  simp only [pushChannel, bec, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

open BoundInfo in
theorem b2_some {U L : Type*} [Fintype L] (p : U × L → ℝ) (ε : ℝ) (u : U) (l : L) :
    pushChannel p (bec ε) (u, some l) = (1 - ε) * p (u, l) := by
  simp only [pushChannel, bec]
  rw [Finset.sum_eq_single l]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

open BoundInfo in
theorem b2_main {U L : Type*} [Fintype U] [Fintype L] (p : U × L → ℝ) (hp : IsLaw p)
    (ε : ℝ) :
    mutualInfo (pushChannel p (bec ε)) = (1 - ε) * mutualInfo p := by
  have hsum : ∑ u, ∑ l, p (u, l) = 1 := by rw [← Fintype.sum_prod_type]; exact hp.2
  have hsum' : ∑ l, ∑ u, p (u, l) = 1 := by rw [Finset.sum_comm]; exact hsum
  unfold mutualInfo entropy
  simp only [Fintype.sum_prod_type, Fintype.sum_option, b2_none, b2_some]
  simp only [Real.negMulLog_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.sum_div]
  simp only [hsum, hsum', Real.negMulLog_one]
  field_simp
  have h1 : ε + (1 - ε) = 1 := by ring
  simp only [h1, mul_one]
  ring

/-- `h(1/5 + 3q/5) - h(q)/2` is convex on `[0,1]`. -/
theorem d11_convex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
    (fun q => Real.binEntropy (1 / 5 + 3 / 5 * q) - 1 / 2 * Real.binEntropy q) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun q => (Real.log (1 - (1 / 5 + 3 / 5 * q)) - Real.log (1 / 5 + 3 / 5 * q)) * (3 / 5) -
      1 / 2 * (Real.log (1 - q) - Real.log q))
    (f'' := fun q => (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) * (3 / 5) -
      1 / 2 * (-1 / (1 - q) - 1 / q)) ?_ ?_ ?_ ?_
  · have := Real.binEntropy_continuous
    fun_prop
  · intro q hq
    rw [interior_Icc] at hq
    obtain ⟨h0, h1⟩ := hq
    have hl : HasDerivAt (fun q : ℝ => 1 / 5 + 3 / 5 * q) (3 / 5) q := by
      simpa using ((hasDerivAt_id q).const_mul (3 / 5 : ℝ)).const_add (1 / 5 : ℝ)
    have a := (Real.hasDerivAt_binEntropy (p := 1 / 5 + 3 / 5 * q) (by linarith)
      (by linarith)).comp q hl
    have b := (Real.hasDerivAt_binEntropy h0.ne' h1.ne).const_mul (1 / 2 : ℝ)
    exact (a.sub b).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    obtain ⟨h0, h1⟩ := hq
    have hl : HasDerivAt (fun q : ℝ => 1 / 5 + 3 / 5 * q) (3 / 5) q := by
      simpa using ((hasDerivAt_id q).const_mul (3 / 5 : ℝ)).const_add (1 / 5 : ℝ)
    have a := ((hl.const_sub 1).log (by linarith)).sub (hl.log (by linarith))
    have b := (((hasDerivAt_id q).const_sub 1).log (by simp only [id]; linarith)).sub
      ((hasDerivAt_id q).log h0.ne')
    exact ((a.mul_const (3 / 5)).sub (b.const_mul (1 / 2 : ℝ))).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    obtain ⟨h0, h1⟩ := hq
    have h2 : 0 < 1 - q := by linarith
    have h3 : 0 < 1 / 5 + 3 / 5 * q := by linarith
    have h4 : 0 < 1 - (1 / 5 + 3 / 5 * q) := by linarith
    have e : (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) * (3 / 5) -
        1 / 2 * (-1 / (1 - q) - 1 / q) =
        (1 / 2 * ((1 / 5 + 3 / 5 * q) * (1 - (1 / 5 + 3 / 5 * q))) - 9 / 25 * (q * (1 - q))) /
          ((q * (1 - q)) * ((1 / 5 + 3 / 5 * q) * (1 - (1 / 5 + 3 / 5 * q)))) := by
      have := h0.ne'
      have := h2.ne'
      have := h3.ne'
      have := h4.ne'
      generalize hs : 1 / 5 + 3 / 5 * q = s at *
      field_simp
      ring
    change 0 ≤ (-(3 / 5) / (1 - (1 / 5 + 3 / 5 * q)) - 3 / 5 / (1 / 5 + 3 / 5 * q)) * (3 / 5) -
        1 / 2 * (-1 / (1 - q) - 1 / q)
    rw [e]
    refine div_nonneg ?_ (by positivity)
    nlinarith [sq_nonneg (q - 1 / 2)]

/-- `η(a) + η(b) - η(a+b) = (a+b) h(b/(a+b))`. -/
theorem d11_bin (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b) =
      (a + b) * Real.binEntropy (b / (a + b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2]
  · set m := a + b with hm
    have e1 : a = m * (1 - b / m) := by field_simp; linarith
    have e2 : b = m * (b / m) := by field_simp
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 : Real.negMulLog a = (1 - b / m) * Real.negMulLog m + m * Real.negMulLog (1 - b / m) := by
      rw [← Real.negMulLog_mul, ← e1]
    have h2 : Real.negMulLog b = (b / m) * Real.negMulLog m + m * Real.negMulLog (b / m) := by
      rw [← Real.negMulLog_mul, ← e2]
    rw [h1, h2]; ring

open BoundInfo in
theorem d11_mi {k : ℕ} (p : Fin k × Fin 2 → ℝ) (hp : IsLaw p) :
    mutualInfo p = ((∑ u, (p (u, 0) + p (u, 1))) *
        Real.binEntropy ((∑ u, p (u, 1)) / ∑ u, (p (u, 0) + p (u, 1))) -
      ∑ u, (p (u, 0) + p (u, 1)) * Real.binEntropy (p (u, 1) / (p (u, 0) + p (u, 1)))) /
        Real.log 2 := by
  have h1 : ∑ u, (p (u, 0) + p (u, 1)) = 1 := by
    rw [← hp.2, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  have h2 := d11_bin (∑ u, p (u, 0)) (∑ u, p (u, 1)) (Finset.sum_nonneg fun u _ => hp.1 _)
    (Finset.sum_nonneg fun u _ => hp.1 _)
  rw [← Finset.sum_add_distrib, h1, Real.negMulLog_one] at h2
  rw [h1, ← h2]
  simp only [← d11_bin _ _ (hp.1 _) (hp.1 _)]
  unfold mutualInfo entropy
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

open BoundInfo in
theorem d11_push_law {U T Z : Type*} [Fintype U] [Fintype T] [Fintype Z] (p : U × T → ℝ)
    (hp : IsLaw p) (W : T → Z → ℝ) (hW : IsChannel W) : IsLaw (pushChannel p W) := by
  refine ⟨fun a => Finset.sum_nonneg fun t _ => mul_nonneg (hp.1 _) ((hW t).1 _), ?_⟩
  rw [← hp.2, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold pushChannel
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ∑ z, p (u, t) * W t z = _
  rw [← Finset.mul_sum, (hW t).2, mul_one]

open BoundInfo in
theorem d11_bsc_channel : IsChannel (bsc (1 / 5)) := by
  intro l
  refine ⟨fun b => by unfold bsc; split_ifs <;> norm_num, ?_⟩
  fin_cases l <;> simp [bsc, Fin.sum_univ_two]

open BoundInfo in
/-- `I(U; BSC_{1/5}(T)) ≤ I(U;T)/2`. -/
theorem d11_bsc_le {k : ℕ} (p : Fin k × Fin 2 → ℝ) (hp : IsLaw p) :
    mutualInfo (pushChannel p (bsc (1 / 5))) ≤ 1 / 2 * mutualInfo p := by
  rw [d11_mi _ (d11_push_law p hp _ d11_bsc_channel), d11_mi p hp]
  have h0 : ∀ u, pushChannel p (bsc (1 / 5)) (u, 0) = 4 / 5 * p (u, 0) + 1 / 5 * p (u, 1) := by
    intro u; simp [pushChannel, bsc, Fin.sum_univ_two]; ring
  have h1 : ∀ u, pushChannel p (bsc (1 / 5)) (u, 1) = 1 / 5 * p (u, 0) + 4 / 5 * p (u, 1) := by
    intro u; simp [pushChannel, bsc, Fin.sum_univ_two]; ring
  have hm : ∀ u, pushChannel p (bsc (1 / 5)) (u, 0) + pushChannel p (bsc (1 / 5)) (u, 1) =
      p (u, 0) + p (u, 1) := fun u => by rw [h0, h1]; ring
  simp only [hm]
  set m : Fin k → ℝ := fun u => p (u, 0) + p (u, 1) with hmdef
  have hm0 : ∀ u, 0 ≤ m u := fun u => add_nonneg (hp.1 _) (hp.1 _)
  have hm1 : ∑ u, m u = 1 := by
    rw [← hp.2, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, hmdef]
  change ((∑ u, m u) * _ - ∑ u, m u * Real.binEntropy (_ / m u)) / _ ≤
    1 / 2 * (((∑ u, m u) * Real.binEntropy (_ / ∑ u, m u) -
      ∑ u, m u * Real.binEntropy (p (u, 1) / m u)) / _)
  have hmq : ∀ u, m u * (p (u, 1) / m u) = p (u, 1) := by
    intro u
    rcases (hm0 u).eq_or_lt with h | h
    · have : p (u, 1) = 0 := by
        have a := hp.1 (u, 0); have b := hp.1 (u, 1)
        simp only [hmdef] at h; linarith
      rw [this]; simp
    · field_simp
  have hs : ∀ u, m u * Real.binEntropy (pushChannel p (bsc (1 / 5)) (u, 1) / m u) =
      m u * Real.binEntropy (1 / 5 + 3 / 5 * (p (u, 1) / m u)) := by
    intro u
    rcases (hm0 u).eq_or_lt with h | h
    · rw [← h]; simp
    · congr 2
      rw [h1]
      have : p (u, 0) = m u - p (u, 1) := by simp [hmdef]
      rw [this]; field_simp; ring
  have hS : ∑ u, pushChannel p (bsc (1 / 5)) (u, 1) = 1 / 5 + 3 / 5 * ∑ u, p (u, 1) := by
    have : ∀ u, pushChannel p (bsc (1 / 5)) (u, 1) = 1 / 5 * m u + 3 / 5 * p (u, 1) := by
      intro u; rw [h1]; simp only [hmdef]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hm1, mul_one]
  have key := d11_convex.map_sum_le (t := Finset.univ) (w := m) (p := fun u => p (u, 1) / m u)
    (fun u _ => hm0 u) hm1 (fun u _ => ⟨div_nonneg (hp.1 _) (hm0 u),
      div_le_one_of_le₀ (le_add_of_nonneg_left (hp.1 _)) (hm0 u)⟩)
  simp only [smul_eq_mul, hmq, mul_sub, Finset.sum_sub_distrib] at key
  have e : ∑ u, m u * (1 / 2 * Real.binEntropy (p (u, 1) / m u)) =
      1 / 2 * ∑ u, m u * Real.binEntropy (p (u, 1) / m u) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [e] at key
  simp only [hs, hS, hm1, div_one, one_mul]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  linarith

/-- Fano step for one value of Eve's data, when the two keys are conditionally independent. -/
theorem d11_fano {K : ℕ} (hK : 0 < K) (u v : Fin K → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ∑ i, Real.negMulLog (u i * ∑ j, v j) - Real.negMulLog ((∑ i, u i) * ∑ j, v j) ≤
      ((∑ i, u i) * ∑ j, v j) * Real.log 2 +
        Real.log K * ((∑ i, u i) * (∑ j, v j) - ∑ i, u i * v i) := by
  set V := ∑ j, v j with hV
  set U := ∑ i, u i with hU
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => hv i
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun i _ => hu i
  rcases hV0.eq_or_lt with h | h
  · have hz : ∀ i, v i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hv i).1 h.symm i (Finset.mem_univ i)
    simp [← h, hz]
  have hvV : ∀ i, v i ≤ V := fun i => Finset.single_le_sum (fun i _ => hv i) (Finset.mem_univ i)
  let s : Fin K → ℝ := fun i => (v i / V + 1 / K) / 2
  have hs0 : ∀ i, 0 < s i := fun i => by
    have := div_nonneg (hv i) hV0
    have : 0 < (1 : ℝ) / K := by positivity
    simp only [s]; linarith
  have hs1 : ∑ i, s i = 1 := by
    simp only [s, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← hV, div_self h.ne', mul_one, div_self hKr.ne']; norm_num
  have hlog : ∀ i, -Real.log (s i) ≤ Real.log 2 + (1 - v i / V) * Real.log K := by
    intro i
    have hq0 := div_nonneg (hv i) hV0
    have hq1 : v i / V ≤ 1 := div_le_one_of_le₀ (hvV i) hV0
    have hinv : (0 : ℝ) < 1 / K := by positivity
    have hc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hinv)
      hq0 (sub_nonneg.2 hq1) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hc
    rw [one_div, Real.log_inv] at hc
    have hmono : Real.log (v i / V + (1 - v i / V) * (K : ℝ)⁻¹) ≤ Real.log (v i / V + 1 / K) := by
      refine Real.log_le_log ?_ ?_
      · rcases hq0.eq_or_lt with h' | h'
        · rw [← h']; simpa using hKr
        · have := mul_nonneg (sub_nonneg.2 hq1) (inv_nonneg.2 hKr.le)
          linarith
      · rw [one_div]
        have := mul_nonneg hq0 (inv_nonneg.2 hKr.le)
        linarith
    have : Real.log (s i) = Real.log (v i / V + 1 / K) - Real.log 2 :=
      Real.log_div (by positivity) two_ne_zero
    rw [this]; linarith
  have hterm : ∀ i, Real.negMulLog (u i * V) + u i * V * Real.log (U * V) ≤
      U * V * s i - u i * V + u i * V * (Real.log 2 + (1 - v i / V) * Real.log K) := by
    intro i
    rcases (hu i).eq_or_lt with h' | h'
    · rw [← h']
      have := mul_nonneg (mul_nonneg hU0 hV0) (hs0 i).le
      simpa using this
    · have hr : 0 < u i * V := mul_pos h' h
      have hUp : 0 < U := h'.trans_le
        (Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ i))
      have hR : 0 < U * V := mul_pos hUp h
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hR (hs0 i)) hr)
      rw [Real.log_div (mul_pos hR (hs0 i)).ne' hr.ne', Real.log_mul hR.ne' (hs0 i).ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hr.le
      have h3 : u i * V * (U * V * s i / (u i * V) - 1) = U * V * s i - u i * V := by
        field_simp
      have h4 := mul_le_mul_of_nonneg_left (hlog i) hr.le
      rw [h3] at h2
      rw [Real.negMulLog]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have e1 : ∑ i, u i * V = U * V := by rw [← Finset.sum_mul]
  have e2 : ∑ i, u i * V * (Real.log 2 + (1 - v i / V) * Real.log K) =
      U * V * Real.log 2 + Real.log K * (U * V - ∑ i, u i * v i) := by
    have : ∀ i, u i * V * (Real.log 2 + (1 - v i / V) * Real.log K) =
        u i * V * Real.log 2 + Real.log K * (u i * V - u i * v i) := by
      intro i; field_simp
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    rw [← hU]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, e2, e1,
    ← Finset.mul_sum, hs1, mul_one, ← Finset.sum_mul, e1] at hsum
  have e3 : Real.negMulLog (U * V) = -(U * V * Real.log (U * V)) := by rw [Real.negMulLog, neg_mul]
  rw [e3]
  linarith

open BoundInfo in
theorem d11_marg_law : IsLaw tableIMarginal := by
  refine ⟨fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> norm_num [tableIMarginal], ?_⟩
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, tableIMarginal]
  norm_num

open BoundInfo in
theorem d11_latent_channel : IsChannel latentChannel := by
  rintro ⟨a, b⟩
  refine ⟨fun l => by fin_cases a <;> fin_cases b <;> fin_cases l <;> norm_num [latentChannel], ?_⟩
  simp [latentChannel, Fin.sum_univ_two]

open BoundInfo in
theorem d11_sourceJ : sourceJ = withEve tableIMarginal eveChannelJ := by
  funext ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [sourceJ, withEve, tableIMarginal, eveChannelJ, compose, latentChannel, bsc, matA, matB,
      Fin.sum_univ_two]

open BoundInfo in
theorem d11_tableI : tableI = withEve tableIMarginal eveChannelZ := by
  funext ⟨a, b, c⟩
  rcases c with _ | c
  · fin_cases a <;> fin_cases b <;>
      norm_num [tableI, tableISlice, withEve, tableIMarginal, eveChannelZ, compose, latentChannel, bec,
        Fin.sum_univ_two]
  · fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [tableI, tableISlice, withEve, tableIMarginal, eveChannelZ, compose, latentChannel, bec,
        Fin.sum_univ_two]

open BoundInfo in
theorem d11_cmi : condMutualInfo sourceJ = 0 := by
  have l3 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have l2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have l6 : Real.log (1 / 6 : ℝ) = -Real.log 2 - Real.log 3 := by
    rw [show (1 / 6 : ℝ) = 1 / 2 * (1 / 3) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      l2, l3]; ring
  have l9 : Real.log (1 / 9 : ℝ) = -Real.log 3 - Real.log 3 := by
    rw [show (1 / 9 : ℝ) = 1 / 3 * (1 / 3) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      l3]; ring
  have l18 : Real.log (1 / 18 : ℝ) = -Real.log 2 - Real.log 3 - Real.log 3 := by
    rw [show (1 / 18 : ℝ) = 1 / 2 * (1 / 9) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      l2, l9]; ring
  have l29 : Real.log (2 / 9 : ℝ) = Real.log 2 - Real.log 3 - Real.log 3 := by
    rw [show (2 / 9 : ℝ) = 2 * (1 / 9) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      l9]; ring
  unfold condMutualInfo entropy
  have n1 : (1 / 18 * 4 : ℝ) = 2 / 9 := by norm_num
  have n2 : (1 / 18 * 2 : ℝ) = 1 / 9 := by norm_num
  have n3 : (2 / 9 + 1 / 9 : ℝ) = 1 / 3 := by norm_num
  have n4 : (1 / 9 + 2 / 9 : ℝ) = 1 / 3 := by norm_num
  have n5 : (1 / 9 + 1 / 18 : ℝ) = 1 / 6 := by norm_num
  have n6 : (1 / 18 + 1 / 9 : ℝ) = 1 / 6 := by norm_num
  have n7 : (1 / 3 + 1 / 6 : ℝ) = 1 / 2 := by norm_num
  have n8 : (1 / 6 + 1 / 3 : ℝ) = 1 / 2 := by norm_num
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sourceJ, matA, matB, if_true,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0),
    Matrix.cons_val_fin_one, n1, n2, n3, n4, n5, n6, n7, n8, mul_one, Real.negMulLog, l2, l3, l6, l9, l18, l29]
  ring

open BoundInfo in
theorem d11_compose_channel {T L Z : Type*} [Fintype L] [Fintype Z] (W : T → L → ℝ) (V : L → Z → ℝ)
    (hW : IsChannel W) (hV : IsChannel V) : IsChannel (compose W V) := by
  intro t
  refine ⟨fun z => Finset.sum_nonneg fun l _ => mul_nonneg ((hW t).1 l) ((hV l).1 z), ?_⟩
  unfold compose
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (hV _).2, mul_one]
  exact (hW t).2

open BoundInfo in
theorem d11_bec_channel : IsChannel (bec (L := Fin 2) (1 / 2)) := by
  intro l
  refine ⟨fun b => by rcases b with _ | b <;> simp only [bec] <;> (try split_ifs) <;> norm_num, ?_⟩
  rw [Fintype.sum_option]
  simp [bec]

open BoundInfo in
theorem d11_push_compose {U T L Z : Type*} [Fintype T] [Fintype L] (p : U × T → ℝ)
    (W : T → L → ℝ) (V : L → Z → ℝ) :
    pushChannel p (compose W V) = pushChannel (pushChannel p W) V := by
  funext ⟨u, z⟩
  simp only [pushChannel, compose, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

open BoundInfo in
theorem d11_less_noisy : LessNoisy eveChannelZ eveChannelJ := by
  intro k p hp
  have h := d11_push_law p hp latentChannel d11_latent_channel
  unfold eveChannelZ eveChannelJ
  rw [d11_push_compose, d11_push_compose, b2_main _ h]
  have := d11_bsc_le _ h
  linarith

open BoundInfo in
/-- Alice's factor of the protocol law (with `o = 0`), Bob's factor (with `o = 1`). -/
noncomputable def d11F {X Z : Type*} [Fintype X] {n a R M K : ℕ} (o : ℕ) (α : X → Z → ℝ)
    (q : Fin a → ℝ) (msg : ℕ → (Fin n → X) → Fin a → List (Fin M) → Fin M)
    (key : (Fin n → X) → Fin a → (Fin R → Fin M) → Fin K)
    (k : Fin K) (e : (Fin n → Z) × (Fin R → Fin M)) : ℝ :=
  ∑ xs : Fin n → X, ∑ ra : Fin a, (∏ i, α (xs i) (e.1 i)) * q ra *
    (if (∀ i : Fin R, (i : ℕ) % 2 = o → e.2 i = msg i xs ra (transcriptPrefix e.2 i)) ∧
      key xs ra e.2 = k then 1 else 0)

theorem d11F_nonneg {X Z : Type*} [Fintype X] {n a R M K : ℕ} (o : ℕ) (α : X → Z → ℝ)
    (hα : ∀ x z, 0 ≤ α x z)
    (q : Fin a → ℝ) (hq : ∀ i, 0 ≤ q i) (msg : ℕ → (Fin n → X) → Fin a → List (Fin M) → Fin M)
    (key : (Fin n → X) → Fin a → (Fin R → Fin M) → Fin K)
    (k : Fin K) (e : (Fin n → Z) × (Fin R → Fin M)) : 0 ≤ d11F o α q msg key k e := by
  unfold d11F
  refine Finset.sum_nonneg fun xs _ => Finset.sum_nonneg fun ra _ => mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun i _ => hα _ _) (hq _)) ?_
  split_ifs <;> norm_num

theorem d11_ite {Q A B C D : Prop} [Decidable (Q ∧ C ∧ D)] [Decidable (A ∧ C)] [Decidable (B ∧ D)]
    (h : Q ↔ A ∧ B) : (if Q ∧ C ∧ D then (1 : ℝ) else 0) =
      (if A ∧ C then 1 else 0) * (if B ∧ D then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
    simp [h, hA, hB, hC, hD]

open BoundInfo in
theorem d11_factor {X Y Z : Type*} [Fintype X] [Fintype Y] {n : ℕ} (P : X × Y × Z → ℝ)
    (α : X → Z → ℝ) (β : Y → Z → ℝ) (hP : ∀ x y z, P (x, y, z) = α x z * β y z)
    (π : KeyProtocol X Y n) (ka kb : Fin π.K) (e : (Fin n → Z) × (Fin π.rounds → Fin π.M)) :
    π.law P ((ka, kb), e) =
      d11F 0 α π.pA π.msgA π.keyA ka e * d11F 1 β π.pB π.msgB π.keyB kb e := by
  unfold KeyProtocol.law d11F
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun ys _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ra _ => Finset.sum_congr rfl fun rb _ => ?_
  simp only [hP, Finset.prod_mul_distrib]
  have hprod : π.Produces xs ys ra rb e.2 ↔
      (∀ i : Fin π.rounds, (i : ℕ) % 2 = 0 → e.2 i = π.msgA i xs ra (transcriptPrefix e.2 i)) ∧
      (∀ i : Fin π.rounds, (i : ℕ) % 2 = 1 → e.2 i = π.msgB i ys rb (transcriptPrefix e.2 i)) := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [h i, if_pos (Nat.even_iff.2 hi)]
      · rw [h i, if_neg (by rw [Nat.even_iff]; omega)]
    · rintro ⟨h1, h2⟩ i
      split_ifs with hi
      · exact h1 i (Nat.even_iff.1 hi)
      · exact h2 i (by rw [Nat.even_iff] at hi; omega)
  have hif : (if π.Produces xs ys ra rb e.2 ∧ π.keyA xs ra e.2 = ka ∧ π.keyB ys rb e.2 = kb
      then (1 : ℝ) else 0) =
      (if (∀ i : Fin π.rounds, (i : ℕ) % 2 = 0 →
        e.2 i = π.msgA i xs ra (transcriptPrefix e.2 i)) ∧ π.keyA xs ra e.2 = ka then 1 else 0) *
      (if (∀ i : Fin π.rounds, (i : ℕ) % 2 = 1 →
        e.2 i = π.msgB i ys rb (transcriptPrefix e.2 i)) ∧ π.keyB ys rb e.2 = kb then 1 else 0) := by
    exact d11_ite hprod
  change _ * _ * _ * _ * (if π.Produces xs ys ra rb e.2 ∧ π.keyA xs ra e.2 = ka ∧
    π.keyB ys rb e.2 = kb then (1 : ℝ) else 0) = _
  rw [hif]; ring

open BoundInfo in
/-- The key entropy is at most leakage + 1 + P(error) log K, when `X` and `Y` are conditionally
independent given Eve's variable. -/
theorem d11_key_bound {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ}
    (P : X × Y × Z → ℝ)
    (α : X → Z → ℝ) (β : Y → Z → ℝ) (hα : ∀ x z, 0 ≤ α x z) (hβ : ∀ x z, 0 ≤ β x z)
    (hP : ∀ x y z, P (x, y, z) = α x z * β y z)
    (π : KeyProtocol X Y n) (hπ : π.IsValid) (hm : ∑ w, π.law P w ≤ 1) :
    entropy (π.keyLawA P) ≤ π.leakage P + 1 + Real.logb 2 π.K * π.errorProb P := by
  set u := d11F 0 α π.pA π.msgA π.keyA with hu
  set v := d11F 1 β π.pB π.msgB π.keyB with hv
  have hu0 : ∀ i e, 0 ≤ u i e := fun i e => d11F_nonneg 0 α hα _ hπ.1.1 _ _ i e
  have hv0 : ∀ i e, 0 ≤ v i e := fun i e => d11F_nonneg 1 β hβ _ hπ.2.1.1 _ _ i e
  have hl : ∀ ka kb e, π.law P ((ka, kb), e) = u ka e * v kb e := fun ka kb e =>
    d11_factor P α β hP π ka kb e
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmass : ∑ w, π.law P w = ∑ e, (∑ i, u i e) * ∑ j, v j e := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    simp only [hl]
  have herr : π.errorProb P = ∑ e, ((∑ i, u i e) * (∑ j, v j e) - ∑ i, u i e * v i e) := by
    unfold KeyProtocol.errorProb
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hl]
    rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ) (fun j => u i e * v j e) (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, if_false, zero_add]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => if_pos (Finset.ne_of_mem_erase hj).symm
  have hleak : entropy (π.keyLawA P) - π.leakage P =
      (∑ e, (∑ i, Real.negMulLog (u i e * ∑ j, v j e) -
        Real.negMulLog ((∑ i, u i e) * ∑ j, v j e))) / Real.log 2 := by
    unfold KeyProtocol.leakage KeyProtocol.keyLawA mutualInfo
    have e1 : (fun ka : Fin π.K => ∑ kb, ∑ e, π.law P ((ka, kb), e)) =
        fun ka => ∑ e, ∑ kb, π.law P ((ka, kb), e) := funext fun ka => Finset.sum_comm
    rw [e1]
    have e2 : ∑ q : Fin π.K × ((Fin n → Z) × (Fin π.rounds → Fin π.M)),
        Real.negMulLog (u q.1 q.2 * ∑ j, v j q.2) =
        ∑ e, ∑ i, Real.negMulLog (u i e * ∑ j, v j e) := Fintype.sum_prod_type_right _
    unfold entropy
    simp only [hl, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [e2]
    ring
  have hb := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
    d11_fano hπ.2.2 (fun i => u i e) (fun i => v i e) (fun i => hu0 i e) (fun i => hv0 i e)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hmass, ← herr] at hb
  have h1 := div_le_div_of_nonneg_right hb hlog.le
  rw [← hleak] at h1
  have h2 : ((∑ w, π.law P w) * Real.log 2 + Real.log π.K * π.errorProb P) / Real.log 2 =
      ∑ w, π.law P w + Real.logb 2 π.K * π.errorProb P := by
    rw [Real.logb]; field_simp
  rw [h2] at h1
  linarith

open BoundInfo in
theorem d11_mass {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ}
    (pXY : X × Y → ℝ) (hp : IsLaw pXY) (W : X × Y → Z → ℝ) (hW : IsChannel W)
    (π : KeyProtocol X Y n) (hπ : π.IsValid) : ∑ w, π.law (withEve pXY W) w ≤ 1 := by
  refine le_of_eq_of_le ?_ (c2G_mass pXY hp π hπ)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → X × Y))), Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ka _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun kb _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => c2_marg pXY W hW π ka kb f

open BoundInfo Filter Topology in
theorem d11_rate_le_zero : secretKeyRate sourceJ ≤ 0 := by
  have hJ : IsChannel eveChannelJ :=
    d11_compose_channel _ _ d11_latent_channel d11_bsc_channel
  refine iSup_le fun π => iSup_le fun ⟨h1, h2, h3, h4⟩ => ?_
  have hb : ∀ n, entropy ((π n).keyLawA sourceJ) ≤
      (π n).leakage sourceJ + 1 + Real.logb 2 (π n).K * (π n).errorProb sourceJ := by
    intro n
    refine d11_key_bound sourceJ (fun x j => 1 / 18 * if x = j then 2 else 1)
      (fun y j => if y = j then 2 else 1) (fun x z => by split_ifs <;> norm_num)
      (fun x z => by split_ifs <;> norm_num) ?_ (π n) (h1 n) ?_
    · intro x y z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [sourceJ, matA, matB]
    · rw [d11_sourceJ]
      exact d11_mass _ d11_marg_law _ hJ (π n) (h1 n)
  have hev : ∀ᶠ n in atTop, Real.logb 2 ((π n).K : ℝ) ≤ 4 := by
    filter_upwards [h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      h3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      h4.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n e1 e2 e3
    have hK : 0 ≤ Real.logb 2 ((π n).K : ℝ) :=
      Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 (h1 n).2.2)
    have := mul_le_mul_of_nonneg_left e1.le hK
    have := hb n
    linarith
  have hlim : Tendsto (fun n : ℕ => ((4 / (n : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)
    exact_mod_cast (continuous_coe_real_ereal.tendsto 0).comp this
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hev] with n hn
  exact EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right hn (Nat.cast_nonneg n))

open BoundInfo in
/-- For a nonnegative measure, `I ≥ η(mass)`. -/
theorem d11_mi_mass {U B : Type*} [Fintype U] [Fintype B] (p : U × B → ℝ) (hp : ∀ q, 0 ≤ p q) :
    Real.negMulLog (∑ q, p q) / Real.log 2 ≤ mutualInfo p := by
  set m := ∑ q, p q with hm
  rcases (Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => hp q).eq_or_lt with h | h
  · have hz : p = fun _ => 0 := funext fun q =>
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hp q).1 h.symm q (Finset.mem_univ q)
    rw [hm, hz]; simp [mutualInfo, entropy]
  · rw [← hm] at h
    have e : p = fun q => m * (m⁻¹ * p q) := by
      funext q; rw [mul_inv_cancel_left₀ h.ne']
    have hs : ∑ q, m⁻¹ * p q = 1 := by rw [← Finset.mul_sum, ← hm, inv_mul_cancel₀ h.ne']
    have h0 := c2_mi_nonneg (fun q => m⁻¹ * p q)
      (fun q => mul_nonneg (inv_nonneg.2 h.le) (hp q)) hs.le
    have h1 := c1_scale_mi m (fun q => m⁻¹ * p q)
    rw [← e, hs, one_mul] at h1
    rw [h1]
    have := mul_nonneg h.le h0
    linarith

open BoundInfo in
theorem d11_cmi_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (p : A × B × C → ℝ)
    (hp : ∀ q, 0 ≤ p q) : 0 ≤ condMutualInfo p := by
  have e : condMutualInfo p = ∑ c, (mutualInfo (fun q : A × B => p (q.1, q.2, c)) -
      Real.negMulLog (∑ q : A × B, p (q.1, q.2, c)) / Real.log 2) := by
    unfold condMutualInfo mutualInfo entropy
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    have h3 : ∑ q : A × B × C, Real.negMulLog (p q) / Real.log 2 =
        ∑ c, ∑ q : A × B, Real.negMulLog (p (q.1, q.2, c)) / Real.log 2 := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    rw [h3]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Fintype.sum_prod_type]
  rw [e]
  exact Finset.sum_nonneg fun c _ => sub_nonneg.2 (d11_mi_mass _ fun q => hp _)

open BoundInfo in
theorem d11_sourceJ_nonneg (q : Fin 2 × Fin 2 × Fin 2) : 0 ≤ sourceJ q := by
  obtain ⟨a, b, c⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [sourceJ, matA, matB]

open BoundInfo in
theorem d11_intrinsic_nonneg : 0 ≤ intrinsicInfo sourceJ := by
  refine le_iInf fun k => le_iInf fun κ => le_iInf fun hκ => ?_
  refine EReal.coe_nonneg.2 (d11_cmi_nonneg _ fun q => ?_)
  exact Finset.sum_nonneg fun z _ => mul_nonneg (d11_sourceJ_nonneg _) ((hκ z).1 _)

open BoundInfo in
theorem d11_intrinsic_le : intrinsicInfo sourceJ ≤ ((condMutualInfo sourceJ : ℝ) : EReal) := by
  have hid : IsChannel (fun a b : Fin 2 => if a = b then (1 : ℝ) else 0) := fun a =>
    ⟨fun b => by dsimp only; split_ifs <;> norm_num, by simp⟩
  have e : degrade sourceJ (fun a b : Fin 2 => if a = b then (1 : ℝ) else 0) = sourceJ := by
    funext ⟨a, b, c⟩
    simp [degrade]
  refine (iInf_le _ 2).trans ((iInf_le _ _).trans ((iInf_le _ hid).trans ?_))
  rw [e]

open BoundInfo in
theorem d11_mi_one {E : Type*} [Fintype E] (p : Fin 1 × E → ℝ) :
    mutualInfo p = Real.negMulLog (∑ e, p (0, e)) / Real.log 2 := by
  unfold mutualInfo entropy
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]
  ring

open BoundInfo Filter Topology in
/-- The trivial one-key protocol gives rate zero. -/
theorem d11_rate_nonneg : 0 ≤ secretKeyRate tableI := by
  let π : (n : ℕ) → KeyProtocol (Fin 2) (Fin 2) n := fun n =>
    { a := 1, b := 1, rounds := 0, M := 1, K := 1, pA := fun _ => 1, pB := fun _ => 1
      msgA := fun _ _ _ _ => 0, msgB := fun _ _ _ _ => 0
      keyA := fun _ _ _ => 0, keyB := fun _ _ _ => 0 }
  have hZ : IsChannel eveChannelZ :=
    d11_compose_channel _ _ d11_latent_channel d11_bec_channel
  have hlaw : ∀ n, ∑ e, (π n).law tableI ((0, 0), e) = 1 := by
    intro n
    rw [d11_tableI, Fintype.sum_prod_type, Finset.sum_comm]
    have h1 : ∑ t : Fin n → Fin 2 × Fin 2, ∏ i, tableIMarginal (t i) = 1 := by
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
      exact Finset.prod_eq_one fun i _ => d11_marg_law.2
    rw [Fintype.sum_unique]
    refine (c2_marg tableIMarginal eveChannelZ hZ (π n) 0 0 _).trans ?_
    rw [← h1]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold c2G
    have hpr : ∀ ra rb f, (π n).Produces (fun i => (t i).1) (fun i => (t i).2) ra rb f :=
      fun ra rb f i => i.elim0
    simp [hpr, π]
  have hs : IsSecretKeySeq tableI π := by
    refine ⟨fun n => ⟨⟨fun _ => zero_le_one, by simp [π]⟩, ⟨fun _ => zero_le_one, by simp [π]⟩,
      Nat.one_pos⟩, ?_, ?_, ?_⟩
    · refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine Finset.sum_eq_zero fun w _ => if_neg (not_not.2 ?_)
      exact Subsingleton.elim (α := Fin 1) _ _
    · refine tendsto_const_nhds.congr fun n => ?_
      symm
      have : entropy ((π n).keyLawA tableI) = 0 := by
        change ∑ ka : Fin 1, Real.negMulLog (∑ kb : Fin 1, ∑ e, (π n).law tableI ((ka, kb), e)) /
          Real.log 2 = 0
        rw [Fin.sum_univ_one, Fin.sum_univ_one, hlaw n]; simp
      rw [this]
      change Real.logb 2 ((1 : ℕ) : ℝ) - 0 = 0
      simp
    · refine tendsto_const_nhds.congr fun n => ?_
      symm
      refine (d11_mi_one (fun q => ∑ kb : Fin 1, (π n).law tableI ((q.1, kb), q.2))).trans ?_
      simp only [Fin.sum_univ_one]
      rw [hlaw n]; simp
  refine le_trans ?_ (le_iSup_of_le π (le_iSup_of_le hs le_rfl))
  unfold keyRate
  have : ∀ n : ℕ, ((Real.logb 2 ((π n).K : ℝ) / (n : ℝ) : ℝ) : EReal) = 0 := by
    intro n
    change ((Real.logb 2 ((1 : ℕ) : ℝ) / (n : ℝ) : ℝ) : EReal) = 0
    simp
  simp only [this, liminf_const, le_refl]

open BoundInfo in
theorem solution :
    0 ≤ secretKeyRate tableI ∧
    secretKeyRate tableI ≤ secretKeyRate sourceJ ∧
    secretKeyRate sourceJ ≤ intrinsicInfo sourceJ ∧
    intrinsicInfo sourceJ ≤ ((condMutualInfo sourceJ : ℝ) : EReal) ∧
    condMutualInfo sourceJ = 0 ∧
    secretKeyRate tableI = 0 := by
  have h : secretKeyRate tableI ≤ secretKeyRate sourceJ := by
    rw [d11_tableI, d11_sourceJ]
    exact c2_main _ d11_marg_law _ _
      (d11_compose_channel _ _ d11_latent_channel d11_bec_channel)
      (d11_compose_channel _ _ d11_latent_channel d11_bsc_channel) d11_less_noisy
  exact ⟨d11_rate_nonneg, h, d11_rate_le_zero.trans d11_intrinsic_nonneg, d11_intrinsic_le, d11_cmi,
    le_antisymm (h.trans d11_rate_le_zero) d11_rate_nonneg⟩
