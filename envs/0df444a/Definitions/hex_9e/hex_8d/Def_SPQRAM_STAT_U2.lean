-- Prove2me | Definitions.hex_9e.hex_8d.Def_SPQRAM_STAT_U2
-- name    : SPQRAM_STAT_U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:26:22.235796+00:00
-- url     : https://prove2.me/theorems/9e8dd4de-1768-5cda-b4f0-fab3f96c4423
-- title:
--   Static imprecision proof library, part 2
-- statement:
--   Supporting library for the static-imprecision bound of the scalable passive QRAM (Theorem `static_query_bound`): channel structure of the static query and its factorization through pure states, with isometry lemmas for the encoding maps. It contains auxiliary definitions together with the lemmas proved about them; it is used only as a dependency of the static query bound.
-- source:
--   Scalable Passive QRAM mission; static imprecision theorem (noise robustness under static Hamiltonian errors)

import Definitions.hex_14.hex_b2.Def_SPQRAM_STAT_U1
import Mathlib

open scoped BigOperators Matrix ComplexOrder Kronecker
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

def IsCh {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (Φ : Map a b) : Prop :=
  ∃ N : WildeQIT.QChannel a b, ∀ X, Φ X = N.apply X

lemma isCh_comp {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq a] [DecidableEq b]
    (Φ : Map a b) (Ψ : Map b c) (hΦ : IsCh Φ) (hΨ : IsCh Ψ) : IsCh (fun X => Ψ (Φ X)) := by
  obtain ⟨N1, h1⟩ := hΦ
  obtain ⟨N2, h2⟩ := hΨ
  refine ⟨⟨N1.ι × N2.ι, fun p => N2.K p.2 * N1.K p.1, ?_⟩, fun X => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_mul]
    have : ∀ x : N1.ι, ∑ y : N2.ι, (N1.K x)ᴴ * (N2.K y)ᴴ * (N2.K y * N1.K x) =
        (N1.K x)ᴴ * (∑ y, (N2.K y)ᴴ * N2.K y) * N1.K x := by
      intro x
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [Matrix.mul_assoc]
    simp_rw [this, N2.complete, Matrix.mul_one]
    exact N1.complete
  · simp only [WildeQIT.QChannel.apply] at h1 h2 ⊢
    rw [h1, h2, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma isCh_conjugate {a b : Type} [Fintype a] [Fintype b] [DecidableEq a]
    (V : Matrix b a ℂ) (hV : Vᴴ * V = 1) : IsCh (conjugate V) := by
  refine ⟨⟨Unit, fun _ => V, by simpa using hV⟩, fun X => ?_⟩
  simp [WildeQIT.QChannel.apply, conjugate]

lemma isCh_extend {a b r : Type} [Fintype a] [Fintype b] [Fintype r] [DecidableEq a] [DecidableEq r]
    (Φ : Map a b) (hΦ : IsCh Φ) : IsCh (extend (r := r) Φ) := by
  classical
  obtain ⟨N, h⟩ := hΦ
  refine ⟨⟨N.ι, fun i => (1 : Matrix r r ℂ) ⊗ₖ N.K i, ?_⟩, fun X => ?_⟩
  · have : ∀ i, ((1 : Matrix r r ℂ) ⊗ₖ N.K i)ᴴ * ((1 : Matrix r r ℂ) ⊗ₖ N.K i) =
        (1 : Matrix r r ℂ) ⊗ₖ ((N.K i)ᴴ * N.K i) := by
      intro i
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; simp
    simp_rw [this]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    have hc := congrFun (congrFun N.complete p2) q2
    simp only [Matrix.sum_apply] at hc
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [← Finset.mul_sum, hc]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  · ext ⟨u1, u2⟩ ⟨v1, v2⟩
    simp only [extend]
    change Φ (Matrix.of fun i j => X (u1, i) (v1, j)) u2 v2 = _
    rw [h]
    simp only [WildeQIT.QChannel.apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, star_mul',
      Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm (γ := r)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm (γ := r)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma isCh_replace {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool) :
    IsCh (replace S c) := by
  classical
  let fill : (q → Bool) → (q → Bool) := fun u0 s => if s ∈ S then c s else u0 s
  let upd : (q → Bool) → ({s // s ∈ S} → Bool) → (q → Bool) :=
    fun u w s => if h : s ∈ S then w ⟨s, h⟩ else u s
  let K : ({s // s ∈ S} → Bool) → Matrix (q → Bool) (q → Bool) ℂ := fun w =>
    Matrix.of fun u u0 => if (fun s : {s // s ∈ S} => u0 s.1) = w ∧ u = fill u0 then 1 else 0
  have hK : ∀ w u u0, K w u u0 = if (∀ s ∈ S, u s = c s) ∧ u0 = upd u w then 1 else 0 := by
    intro w u u0
    simp only [K, Matrix.of_apply]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      subst h2
      refine ⟨fun s hs => by simp [fill, hs], ?_⟩
      funext s
      by_cases hs : s ∈ S
      · simp only [upd, hs, dif_pos]; rw [← h1]
      · simp [upd, fill, hs]
    · rintro ⟨h1, h2⟩
      subst h2
      refine ⟨by funext s; simp [upd, s.2], ?_⟩
      funext s
      by_cases hs : s ∈ S
      · simp [fill, hs, h1 s hs]
      · simp [fill, upd, hs]
  refine ⟨⟨({s // s ∈ S} → Bool), K, ?_⟩, fun X => ?_⟩
  · ext u0 u0'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
    simp only [ite_and]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : u0 = u0'
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h1 h2
      · exfalso; apply h
        funext s
        by_cases hs : s ∈ S
        · have := congrFun h1 ⟨s, hs⟩; simp at this; exact this.symm
        · have := congrFun h2 s; simpa [fill, hs] using this
      · rfl
      · rfl
  · ext u v
    have e1 : ∀ w, (K w * X * (K w)ᴴ) u v = if (∀ s ∈ S, u s = c s) ∧ (∀ s ∈ S, v s = c s) then
        X (upd u w) (upd v w) else 0 := by
      intro w
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK, apply_ite star, star_one,
        star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one]
      by_cases hu : ∀ s ∈ S, u s = c s
      · by_cases hv : ∀ s ∈ S, v s = c s
        · simp only [eq_true hu, eq_true hv, true_and, and_self, if_true, Finset.sum_ite_eq',
            Finset.mem_univ]
        · simp [hv]
      · simp [hu]
    simp only [WildeQIT.QChannel.apply, Matrix.sum_apply, e1]
    unfold replace
    by_cases hu : ∀ s ∈ S, u s = c s
    · by_cases hv : ∀ s ∈ S, v s = c s
      · have huv : ∀ s ∈ S, u s = c s ∧ v s = c s := fun s hs => ⟨hu s hs, hv s hs⟩
        rw [if_pos huv]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [if_pos ⟨hu, hv⟩]
      · have huv : ¬ ∀ s ∈ S, u s = c s ∧ v s = c s := fun h => hv (fun s hs => (h s hs).2)
        simp only [huv, hv, and_false, if_false, Finset.sum_const_zero]
    · have huv : ¬ ∀ s ∈ S, u s = c s ∧ v s = c s := fun h => hu (fun s hs => (h s hs).1)
      simp only [huv, hu, false_and, if_false, Finset.sum_const_zero]

lemma portEncoding_inj (n : ℕ) : Function.Injective (portEncoding n) := by
  intro l l' h
  have hb : ∀ k : Fin (n+1), (if hk : k.val < n then l.1 ⟨k.val, hk⟩ else l.2) =
      (if hk : k.val < n then l'.1 ⟨k.val, hk⟩ else l'.2) := by
    intro k
    have := congrFun h (k, true)
    simpa [portEncoding] using this
  apply Prod.ext
  · funext i
    have := hb ⟨i.val, by omega⟩
    simpa [i.2] using this
  · have := hb ⟨n, by omega⟩
    simpa using this

lemma isCh_decode (n : ℕ) {r : Type} [Fintype r] [DecidableEq r] :
    IsCh (decode (r := r) n) := by
  classical
  let valid : PortBasis n → Prop := fun p => ∃ l, p = portEncoding n l
  let K : Option (PortBasis n) → Matrix (Logical n × r) (PortBasis n × r) ℂ := fun o =>
    match o with
    | none => Matrix.of fun i j => if j.1 = portEncoding n i.1 ∧ j.2 = i.2 then 1 else 0
    | some p => Matrix.of fun i j =>
        if ¬ valid p ∧ i.1 = zeroLogical n ∧ j.1 = p ∧ j.2 = i.2 then 1 else 0
  refine ⟨⟨Option (PortBasis n), K, ?_⟩, fun X => ?_⟩
  · rw [Fintype.sum_option]
    ext a b
    rw [Matrix.one_apply]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      K, Matrix.of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
    by_cases hv : valid a.1
    · obtain ⟨l, hl⟩ := hv
      rw [Finset.sum_eq_single (l, a.2)]
      · rw [Finset.sum_eq_zero]
        · simp only [add_zero]
          by_cases hab : a = b
          · subst hab; simp [hl]
          · rw [if_neg hab]
            have : ¬ (b.1 = portEncoding n (l, a.2).1 ∧ b.2 = (l, a.2).2) := by
              rintro ⟨h1, h2⟩; exact hab (Prod.ext (by rw [hl, h1]) h2.symm)
            simp [this]
        · intro c _
          refine Finset.sum_eq_zero (fun i _ => ?_)
          have : ¬ (¬ valid c ∧ i.1 = zeroLogical n ∧ a.1 = c ∧ a.2 = i.2) := by
            rintro ⟨h1, -, h3, -⟩; exact h1 ⟨l, h3 ▸ hl⟩
          simp [this]
      · intro i _ hi
        have : ¬ (a.1 = portEncoding n i.1 ∧ a.2 = i.2) := by
          rintro ⟨h1, h2⟩
          apply hi
          have := (portEncoding_inj n) (hl.symm.trans h1)
          exact Prod.ext this.symm h2.symm
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero, zero_add, Finset.sum_eq_single a.1]
      · rw [Finset.sum_eq_single (zeroLogical n, a.2)]
        · by_cases hab : a = b
          · subst hab; simp [hv]
          · rw [if_neg hab]
            have : ¬ (¬ valid a.1 ∧ (zeroLogical n, a.2).1 = zeroLogical n ∧ b.1 = a.1 ∧
                b.2 = (zeroLogical n, a.2).2) := by
              rintro ⟨-, -, h3, h4⟩; exact hab (Prod.ext h3.symm h4.symm)
            have h' : ¬ (¬valid a.1 ∧ b.1 = a.1 ∧ b.2 = a.2) := by
              rintro ⟨-, h3, h4⟩; exact hab (Prod.ext h3.symm h4.symm)
            split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h2.1, h2.2.2.1, h2.2.2.2⟩ h'
        · intro i _ hi
          have : ¬ (¬ valid a.1 ∧ i.1 = zeroLogical n ∧ a.1 = a.1 ∧ a.2 = i.2) := by
            rintro ⟨-, h2, -, h4⟩; exact hi (Prod.ext h2 h4.symm)
          rw [if_neg this]
        · simp
      · intro c _ hc
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have : ¬ (¬ valid c ∧ i.1 = zeroLogical n ∧ a.1 = c ∧ a.2 = i.2) := by
          rintro ⟨-, -, h3, -⟩; exact hc h3.symm
        simp [this]
      · simp
      · intro i _
        have : ¬ (a.1 = portEncoding n i.1 ∧ a.2 = i.2) := by
          rintro ⟨h1, -⟩; exact hv ⟨i.1, h1⟩
        simp [this]
  · ext ⟨l, x⟩ ⟨l', x'⟩
    simp only [decode, WildeQIT.QChannel.apply, Fintype.sum_option, Matrix.add_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one,
      Fintype.sum_prod_type]
    congr 1
    · rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', ite_and]
    · by_cases hl : l = zeroLogical n ∧ l' = zeroLogical n
      · rw [if_pos hl]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hv : valid p
        · rw [if_pos hv]; simp [hv]
        · rw [if_neg hv]
          simp only [hv, not_false_eq_true, hl.1, hl.2, true_and]
          rw [Finset.sum_comm]
          simp [Finset.sum_ite_eq', ite_and]
      · rw [if_neg hl]
        symm
        refine Finset.sum_eq_zero (fun p _ => ?_)
        by_cases h1 : l = zeroLogical n
        · have h2 : l' ≠ zeroLogical n := fun h2 => hl ⟨h1, h2⟩
          simp [h2]
        · simp [h1]

def permMat {a b : Type} (e : b ≃ a) : Matrix b a ℂ := fun i j => if j = e i then 1 else 0

lemma permMat_iso {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (e : b ≃ a) :
    (permMat e)ᴴ * permMat e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp only [Equiv.apply_symm_apply, if_true]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg]; intro h'; exact h (by simp_all)
  · intro b _ hb
    rw [if_neg]; intro h; apply hb; rw [h]; simp
  · simp

lemma conjugate_permMat {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (e : b ≃ a) (X : Op a) :
    conjugate (permMat e) X = X.submatrix e e := by
  ext i j
  simp only [conjugate, Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, apply_ite star,
    star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.submatrix_apply]

lemma isCh_submatrix {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (e : b ≃ a) :
    IsCh (fun X : Op a => X.submatrix e e) := by
  obtain ⟨N, hN⟩ := isCh_conjugate (permMat e) (permMat_iso e)
  exact ⟨N, fun X => by rw [← hN, conjugate_permMat]⟩

lemma isCh_ptraceLeft {t a : Type} [Fintype t] [Fintype a] [DecidableEq t] [DecidableEq a] :
    IsCh (fun X : Op (t × a) => WildeQIT.partialTraceLeft X) := by
  let K : t → Matrix a (t × a) ℂ := fun s => Matrix.of fun i j => if j = (s, i) then 1 else 0
  refine ⟨⟨t, K, ?_⟩, fun X => ?_⟩
  · ext ⟨t1, i1⟩ ⟨t2, i2⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
    rw [Finset.sum_eq_single t1]
    · rw [Finset.sum_eq_single i1]
      · simp only [if_true]
        by_cases h : (t1, i1) = (t2, i2)
        · rw [if_pos h.symm, if_pos h]
        · rw [if_neg (fun e => h e.symm), if_neg h]
      · intro i _ hi; rw [if_neg]; intro e; exact hi (Prod.ext_iff.mp e).2.symm
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [if_neg]; intro e; exact hs (Prod.ext_iff.mp e).1.symm
    · simp
  · ext i j
    simp only [WildeQIT.partialTraceLeft, WildeQIT.QChannel.apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, K, apply_ite star, star_one, star_zero, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma isCh_extendRight {a b r : Type} [Fintype a] [Fintype b] [Fintype r] [DecidableEq a] [DecidableEq b]
    [DecidableEq r] (Φ : Map a b) (hΦ : IsCh Φ) :
    IsCh (fun (X : Op (a × r)) (i j : b × r) => Φ (fun x y => X (x, i.2) (y, j.2)) i.1 j.1) := by
  have h1 := isCh_submatrix (Equiv.prodComm r a)
  have h2 := isCh_extend (r := r) Φ hΦ
  have h3 := isCh_submatrix (Equiv.prodComm b r)
  have := isCh_comp _ _ (isCh_comp _ _ h1 h2) h3
  obtain ⟨N, hN⟩ := this
  refine ⟨N, fun X => ?_⟩
  rw [← hN]
  ext i j
  rfl

lemma xorAddress_invol {n : ℕ} (a b : Address n) : xorAddress n (xorAddress n a b) b = a := by
  funext i; simp [xorAddress]

def decEquiv (n : ℕ) : (Address n × (Logical n × Retained n)) ≃ (Address n × (Logical n × Retained n)) where
  toFun i := (i.2.1.1, ((xorAddress n i.1 i.2.1.1, i.2.1.2), i.2.2))
  invFun i := (xorAddress n i.2.1.1 i.1, ((i.1, i.2.1.2), i.2.2))
  left_inv i := by
    obtain ⟨t, ⟨a, b⟩, r⟩ := i
    simp only [Prod.mk.injEq, and_true]
    funext k; simp [xorAddress]
  right_inv i := by
    obtain ⟨t, ⟨a, b⟩, r⟩ := i
    simp only [Prod.mk.injEq, and_true, true_and]
    funext k; simp [xorAddress]

lemma recordedDecode_eq (n : ℕ) (X : Op (Recorded n)) :
    recordedDecode n X = WildeQIT.partialTraceLeft
      ((extend (decode (r := Retained n) n) X).submatrix (decEquiv n) (decEquiv n)) := by
  ext i j
  simp only [recordedDecode, WildeQIT.partialTraceLeft, Matrix.of_apply, Matrix.submatrix_apply,
    extend, decEquiv, Equiv.coe_fn_mk]

lemma isCh_recordedDecode (n : ℕ) : IsCh (recordedDecode n) := by
  have h := isCh_comp _ _ (isCh_comp _ _ (isCh_extend (r := Address n) _ (isCh_decode (r := Retained n) n))
    (isCh_submatrix (decEquiv n))) (isCh_ptraceLeft (t := Address n) (a := Logical n × Retained n))
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun X => by rw [recordedDecode_eq, ← hN]⟩

lemma recordEncoding_iso (n : ℕ) : (recordEncoding n)ᴴ * recordEncoding n = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, recordEncoding, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single (j.1.1, (portEncoding n j.1, j.2))]
  · simp only [and_self, if_true]
    by_cases h : j = j'
    · subst h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩
      apply h
      have := portEncoding_inj n h2
      exact Prod.ext this h3
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hb (Prod.ext h1 (Prod.ext h2 h3))
  · simp

lemma isCh_prepareRetained (n : ℕ) : IsCh (prepareRetained n) := by
  obtain ⟨N, hN⟩ := isCh_extendRight (r := Database n) (prepareCarrier n)
    (@isCh_replace (Auxiliary n) _ (interfacesDecidableEq _) _ _)
  exact ⟨N, fun X => by rw [← hN]; rfl⟩

lemma isCh_resetRetained (n : ℕ) : IsCh (resetRetained n) := by
  obtain ⟨N, hN⟩ := isCh_extendRight (r := Database n) (resetCarriers n)
    (@isCh_replace (Auxiliary n) _ (interfacesDecidableEq _) _ _)
  exact ⟨N, fun X => by rw [← hN]; rfl⟩

theorem ch_channel (n : ℕ) :
    ∃ N : WildeQIT.QChannel (Recorded n) (Logical n × Retained n), ∀ X, Ch n X = N.apply X := by
  obtain ⟨N, hN⟩ := isCh_comp (recordedDecode n) (extend (r := Logical n) (resetRetained n))
    (isCh_recordedDecode n) (isCh_extend _ (isCh_resetRetained n))
  exact ⟨N, fun X => by rw [← hN]; rfl⟩

lemma evolve_inst {a : Type} [Fintype a] (i1 i2 : DecidableEq a) (H : Op a) (t : ℝ) :
    @evolve a _ i1 H t = @evolve a _ i2 H t := by
  congr; exact Subsingleton.elim _ _

lemma isCh_query_gen (n : ℕ) (V : Op (Recorded n)) (hV : Vᴴ * V = 1) :
    IsCh (fun X => Ch n (conjugate V (conjugate (recordEncoding n) (extend (r := Logical n) (prepareRetained n) X)))) := by
  have h1 := isCh_extend (r := Logical n) _ (isCh_prepareRetained n)
  have h2 := isCh_conjugate _ (recordEncoding_iso n)
  have h3 := isCh_conjugate _ hV
  have h12 := isCh_comp (extend (r := Logical n) (prepareRetained n)) (conjugate (recordEncoding n)) h1 h2
  have h123 := isCh_comp (fun X => conjugate (recordEncoding n) (extend (r := Logical n) (prepareRetained n) X))
    (conjugate V) h12 h3
  exact isCh_comp (fun X => conjugate V
      (conjugate (recordEncoding n) (extend (r := Logical n) (prepareRetained n) X))) (Ch n) h123 (ch_channel n)

theorem query_channel {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) :
    ∃ N : WildeQIT.QChannel (Logical n × Retained n) (Logical n × Retained n),
      ∀ X, staticQuery E Ω Δ X = N.apply X := by
  have hU := evolve_unitary _ (herm_realized E Ω Δ) (Real.pi / Ω)
  obtain ⟨N, hN⟩ := isCh_query_gen n _ hU
  refine ⟨N, fun X => ?_⟩
  rw [← hN X]
  unfold staticQuery Ch
  congr
  all_goals exact Subsingleton.elim _ _

end ScalablePassiveQRAM.Device.STAT

open scoped BigOperators Matrix ComplexOrder
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device.STAT
open ScalablePassiveQRAM.Device
attribute [local instance] statHermDecidable statHermDecidableEq

lemma extend_conjugate_pure {R a b : Type} [Fintype a] (M : Matrix b a ℂ) (ψ : R × a → ℂ) :
    extend (conjugate M) (Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec (lift M ψ) (star (lift M ψ)) := by
  ext u v
  simp only [extend, conjugate]
  change (M * Matrix.of (fun i j => ψ (u.1,i) * star (ψ (v.1,j))) * Mᴴ) u.2 v.2 = _
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    lift, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

lemma lift_mul {R a b c : Type} [Fintype a] [Fintype b] (A : Matrix c b ℂ) (B : Matrix b a ℂ)
    (φ : R × a → ℂ) : lift (A * B) φ = lift A (lift B φ) := by
  funext i
  simp only [lift, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _; ring

lemma setOp_mulVec {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool)
    (ψ : (q → Bool) → ℂ) (u : q → Bool) :
    (setOp S c *ᵥ ψ) u = if (∀ s ∈ S, u s = c s) then ψ (fun s => if s ∈ S then false else u s) else 0 := by
  simp only [Matrix.mulVec, dotProduct, setOp, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_ite_eq']; simp
  · simp

lemma setOp_false_vac {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (ψ : (q → Bool) → ℂ)
    (hψ : ∀ u, ψ u ≠ 0 → ∀ s ∈ S, u s = false) : setOp S (fun _ => false) *ᵥ ψ = ψ := by
  funext u
  rw [setOp_mulVec]
  split_ifs with h
  · congr 1; funext s; split_ifs with hs
    · exact (h s hs).symm
    · rfl
  · by_contra hne
    exact h (hψ u (Ne.symm hne))

lemma replace_set {q : Type} [Fintype q] [DecidableEq q] (S : Finset q)
    (c c' : q → Bool) (ψ1 ψ2 : (q → Bool) → ℂ) :
    replace S c' (Matrix.vecMulVec (setOp S c *ᵥ ψ1) (star (setOp S c *ᵥ ψ2))) =
      Matrix.vecMulVec (setOp S c' *ᵥ ψ1) (star (setOp S c' *ᵥ ψ2)) := by
  ext u v
  simp only [replace, Matrix.vecMulVec_apply, Pi.star_apply, setOp_mulVec]
  have hclr : ∀ (x : q → Bool) (w : {s // s ∈ S} → Bool),
      (fun s => if s ∈ S then false else if h : s ∈ S then w ⟨s, h⟩ else x s) =
        (fun s => if s ∈ S then false else x s) := by
    intro x w; funext s; by_cases hs : s ∈ S <;> simp [hs]
  have hset : ∀ (x : q → Bool) (w : {s // s ∈ S} → Bool),
      (∀ s ∈ S, (if h : s ∈ S then w ⟨s, h⟩ else x s) = c s) ↔ w = fun s => c s.1 := by
    intro x w
    constructor
    · intro h; funext s; have := h s.1 s.2; simpa [s.2] using this
    · intro h s hs; subst h; simp [hs]
  simp only [hset, hclr]
  by_cases hu : ∀ s ∈ S, u s = c' s
  · by_cases hv : ∀ s ∈ S, v s = c' s
    · have huv : ∀ s ∈ S, u s = c' s ∧ v s = c' s := fun s hs => ⟨hu s hs, hv s hs⟩
      rw [if_pos huv, if_pos hu, if_pos hv]
      rw [Finset.sum_eq_single (fun s => c s.1)]
      · simp
      · intro w _ hw
        rw [if_neg hw]; simp
      · simp
    · have huv : ¬ ∀ s ∈ S, u s = c' s ∧ v s = c' s := fun h => hv (fun s hs => (h s hs).2)
      rw [if_neg huv, if_neg hv]; simp
  · have huv : ¬ ∀ s ∈ S, u s = c' s ∧ v s = c' s := fun h => hu (fun s hs => (h s hs).1)
    rw [if_neg huv, if_neg hu]; simp

lemma replace_inst {q : Type} [Fintype q] (i1 i2 : DecidableEq q) :
    @replace q _ i1 = @replace q _ i2 := by
  cases Subsingleton.elim i1 i2; rfl

lemma replace_set2 {q : Type} [Fintype q] (i1 : DecidableEq q) [inst : DecidableEq q] (S : Finset q)
    (c c' : q → Bool) (ψ1 ψ2 : (q → Bool) → ℂ) :
    @replace q _ i1 S c' (Matrix.vecMulVec (setOp S c *ᵥ ψ1) (star (setOp S c *ᵥ ψ2))) =
      Matrix.vecMulVec (setOp S c' *ᵥ ψ1) (star (setOp S c' *ᵥ ψ2)) := by
  rw [replace_inst i1 inst]; exact @replace_set q _ inst S c c' ψ1 ψ2

lemma lift_auxLift {n : ℕ} {R : Type} (A : Op (AuxBasis n)) (φ : R × (Logical n × Retained n) → ℂ)
    (r : R) (l : Logical n) (a : AuxBasis n) (d : Database n) :
    lift (auxLift A) φ (r, (l, (a, d))) = (A *ᵥ (fun x => φ (r, (l, (x, d))))) a := by
  simp only [lift, auxLift, Matrix.mulVec, dotProduct, ite_and]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp only [if_true]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma prep_pure {n : ℕ} {R : Type} (φ : R × (Logical n × Retained n) → ℂ)
    (hφ : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false) :
    extend (extend (r := Logical n) (prepareRetained n)) (Matrix.vecMulVec φ (star φ)) =
      Matrix.vecMulVec (lift (P0 n) φ) (star (lift (P0 n) φ)) := by
  ext ⟨r, l, a, d⟩ ⟨r', l', a', d'⟩
  simp only [extend, prepareRetained, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [P0, lift_auxLift, lift_auxLift]
  set ψ1 : AuxBasis n → ℂ := fun x => φ (r, (l, (x, d)))
  set ψ2 : AuxBasis n → ℂ := fun x => φ (r', (l', (x, d')))
  have h1 : ∀ u, ψ1 u ≠ 0 → ∀ s ∈ rootCarrier n 0, u s = false := fun u hu => hφ _ hu
  have h2 : ∀ u, ψ2 u ≠ 0 → ∀ s ∈ rootCarrier n 0, u s = false := fun u hu => hφ _ hu
  have key := replace_set2 (interfacesDecidableEq _) (rootCarrier n 0) (fun _ => false) (startCarrier n) ψ1 ψ2
  rw [setOp_false_vac _ _ h1, setOp_false_vac _ _ h2] at key
  have e : (fun x y => φ (r, (l, (x, d))) * star (φ (r', (l', (y, d'))))) =
      Matrix.vecMulVec ψ1 (star ψ2) := by
    ext x y; simp [Matrix.vecMulVec_apply, ψ1, ψ2]
  rw [e]
  unfold prepareCarrier
  have k2 := congrFun (congrFun key a) a'
  simp only [Matrix.vecMulVec_apply, Pi.star_apply] at k2
  convert k2 using 5

lemma reset_pure {n : ℕ} {R : Type} (ζ : R × (Logical n × Retained n) → ℂ)
    (hζ : ∀ i, ζ i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false) :
    extend (extend (r := Logical n) (resetRetained n))
        (Matrix.vecMulVec (lift (FL n) ζ) (star (lift (FL n) ζ))) =
      Matrix.vecMulVec ζ (star ζ) := by
  ext ⟨r, l, a, d⟩ ⟨r', l', a', d'⟩
  simp only [extend, resetRetained, Matrix.vecMulVec_apply, Pi.star_apply]
  set ψ1 : AuxBasis n → ℂ := fun x => ζ (r, (l, (x, d)))
  set ψ2 : AuxBasis n → ℂ := fun x => ζ (r', (l', (x, d')))
  have h1 : ∀ u, ψ1 u ≠ 0 → ∀ s ∈ rootSet n, u s = false := fun u hu => hζ _ hu
  have h2 : ∀ u, ψ2 u ≠ 0 → ∀ s ∈ rootSet n, u s = false := fun u hu => hζ _ hu
  have key := replace_set2 (interfacesDecidableEq _) (rootSet n) (endCarrier n) (fun _ => false) ψ1 ψ2
  rw [setOp_false_vac _ _ h1, setOp_false_vac _ _ h2] at key
  have e : (fun x y => lift (FL n) ζ (r, (l, (x, d))) * star (lift (FL n) ζ (r', (l', (y, d'))))) =
      Matrix.vecMulVec (setOp (rootSet n) (endCarrier n) *ᵥ ψ1)
        (star (setOp (rootSet n) (endCarrier n) *ᵥ ψ2)) := by
    ext x y; simp only [Matrix.vecMulVec_apply, FL, lift_auxLift, Pi.star_apply]; rfl
  rw [e]
  unfold resetCarriers
  have k2 := congrFun (congrFun key a) a'
  simp only [Matrix.vecMulVec_apply, Pi.star_apply] at k2
  convert k2 using 5
  all_goals (unfold rootSet; congr; exact Subsingleton.elim _ _)

lemma liftW_enc {n : ℕ} {R : Type} (ξ : R × (Logical n × Retained n) → ℂ) (r : R) (x : Address n)
    (l : Logical n) (ret : Retained n) :
    lift (recordEncoding n) ξ (r, (x, (portEncoding n l, ret))) = if l.1 = x then ξ (r, (l, ret)) else 0 := by
  simp only [lift, recordEncoding, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (l, ret)]
  · simp only [and_true]; split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1
  · intro j _ hj
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hj (Prod.ext (portEncoding_inj n h2).symm h3.symm)
  · simp

lemma liftW_inv {n : ℕ} {R : Type} (ξ : R × (Logical n × Retained n) → ℂ) (r : R) (x : Address n)
    (p : PortBasis n) (ret : Retained n) (hp : ¬ ∃ l, p = portEncoding n l) :
    lift (recordEncoding n) ξ (r, (x, (p, ret))) = 0 := by
  simp only [lift, recordEncoding, ite_mul, one_mul, zero_mul]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  exact hp ⟨j.1, h2⟩

lemma xor_self_iff {n : ℕ} (t a : Address n) : xorAddress n t a = a ↔ t = fun _ => false := by
  constructor
  · intro h; funext i; have := congrFun h i; simp only [xorAddress] at this; revert this
    cases t i <;> cases a i <;> simp
  · intro h; subst h; funext i; simp [xorAddress]

lemma xor_zero {n : ℕ} (a : Address n) : xorAddress n (fun _ => false) a = a := by
  funext i; simp [xorAddress]

lemma recdec_pure {n : ℕ} {R : Type} (ξ : R × (Logical n × Retained n) → ℂ) :
    extend (recordedDecode n)
        (Matrix.vecMulVec (lift (recordEncoding n) ξ) (star (lift (recordEncoding n) ξ))) =
      Matrix.vecMulVec ξ (star ξ) := by
  ext ⟨r, ⟨a, b⟩, ret⟩ ⟨r', ⟨a', b'⟩, ret'⟩
  simp only [extend, recordedDecode, decode, Matrix.vecMulVec_apply, Pi.star_apply]
  have hinv : ∀ (t : Address n),
      (if (xorAddress n t a, b) = zeroLogical n ∧ (xorAddress n t a', b') = zeroLogical n then
        ∑ p : PortBasis n, (if (∃ l, p = portEncoding n l) then 0 else
          lift (recordEncoding n) ξ (r, (a, (p, ret))) *
            star (lift (recordEncoding n) ξ (r', (a', (p, ret'))))) else 0) = 0 := by
    intro t
    split_ifs
    · refine Finset.sum_eq_zero (fun p _ => ?_)
      split_ifs with hp
      · rfl
      · rw [liftW_inv ξ r a p ret hp, zero_mul]
    · rfl
  simp only [hinv, add_zero, liftW_enc]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [xor_zero]
  · intro t _ ht
    rw [if_neg (fun h => ht ((xor_self_iff t a).mp h)), zero_mul]
  · simp

theorem decode_factor (n : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    (ζ : R × (Logical n × Retained n) → ℂ)
    (hζ : ∀ i, ζ i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false) :
    extend (Ch n) (Matrix.vecMulVec (lift (Gop n) ζ) (star (lift (Gop n) ζ))) =
      Matrix.vecMulVec ζ (star ζ) := by
  have e : ∀ Y : Op (R × Recorded n), extend (Ch n) Y =
      extend (extend (r := Logical n) (resetRetained n)) (extend (recordedDecode n) Y) := fun Y => rfl
  rw [e, Gop, lift_mul, recdec_pure, reset_pure ζ hζ]

theorem query_factor {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) {R : Type} [Fintype R] [DecidableEq R]
    (φ : R × (Logical n × Retained n) → ℂ)
    (hφ : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false) :
    extend (staticQuery E Ω Δ) (Matrix.vecMulVec φ (star φ)) =
      extend (Ch n) (Matrix.vecMulVec (lift (Mop E Ω Δ) φ) (star (lift (Mop E Ω Δ) φ))) := by
  have e : ∀ Y : Op (R × (Logical n × Retained n)), extend (staticQuery E Ω Δ) Y =
      extend (Ch n) (extend (conjugate (evolve (realizedHamiltonian E Ω Δ) (Real.pi / Ω)))
        (extend (conjugate (recordEncoding n)) (extend (extend (r := Logical n) (prepareRetained n)) Y))) := by
    intro Y
    unfold staticQuery
    conv_lhs => rw [evolve_inst _ inferInstance]
    rfl
  rw [e, prep_pure φ hφ, extend_conjugate_pure, extend_conjugate_pure, ← lift_mul, ← lift_mul, Mop]

lemma auxLift_mulVec {n : ℕ} (A : Op (AuxBasis n)) (v : Logical n × Retained n → ℂ)
    (l : Logical n) (a : AuxBasis n) (d : Database n) :
    (auxLift A *ᵥ v) (l, (a, d)) = (A *ᵥ (fun x => v (l, (x, d)))) a := by
  have := lift_auxLift (R := Unit) A (fun i => v i.2) () l a d
  simpa [lift, Matrix.mulVec, dotProduct] using this

lemma auxLift_conjT {n : ℕ} (A : Op (AuxBasis n)) : (auxLift A)ᴴ = auxLift Aᴴ := by
  ext i j
  simp only [auxLift, Matrix.conjTranspose_apply]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h, star_zero]

lemma setOp_adj {q : Type} [Fintype q] [DecidableEq q] (S : Finset q) (c : q → Bool)
    (ψ : (q → Bool) → ℂ) (hψ : ∀ u, ψ u ≠ 0 → ∀ s ∈ S, u s = false) :
    (setOp S c)ᴴ *ᵥ (setOp S c *ᵥ ψ) = ψ := by
  funext u'
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  simp only [← Matrix.mulVec.eq_1, ← dotProduct.eq_1]
  have h2 : ∀ u, (setOp S c *ᵥ ψ) u = if (∀ s ∈ S, u s = c s) then ψ (fun s => if s ∈ S then false else u s) else 0 :=
    setOp_mulVec S c ψ
  simp only [dotProduct, h2, setOp, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  let u0 : q → Bool := fun s => if s ∈ S then c s else u' s
  have hu0 : ∀ s ∈ S, u0 s = c s := fun s hs => by simp [u0, hs]
  by_cases hv : ∀ s ∈ S, u' s = false
  · have hclr : (fun s => if s ∈ S then false else u0 s) = u' := by
      funext s; by_cases hs : s ∈ S
      · simp [hs, hv s hs]
      · simp [u0, hs]
    rw [Finset.sum_eq_single u0]
    · rw [if_pos ⟨hu0, hclr.symm⟩, if_pos hu0, hclr]
    · intro u _ hu
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hu; funext s; by_cases hs : s ∈ S
      · rw [h1 s hs, hu0 s hs]
      · have := congrFun h2 s; simp only [hs, if_false] at this; simp [u0, hs, this]
    · simp
  · have hz : ψ u' = 0 := by
      by_contra h; exact hv (hψ u' h)
    rw [hz]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [if_neg]
    rintro ⟨-, h2⟩
    apply hv; intro s hs; rw [h2]; simp [hs]

lemma lift_iso {R a b : Type} [Fintype R] [Fintype a] [Fintype b] [DecidableEq a]
    (M : Matrix b a ℂ) (φ : R × a → ℂ)
    (h : ∀ r, (Mᴴ * M) *ᵥ (fun j => φ (r, j)) = fun j => φ (r, j)) :
    vnorm (lift M φ) = vnorm φ := by
  unfold vnorm; congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro r _
  have hl : (fun i => lift M φ (r, i)) = M *ᵥ (fun j => φ (r, j)) := rfl
  have key : star (M *ᵥ (fun j => φ (r, j))) ⬝ᵥ (M *ᵥ (fun j => φ (r, j))) =
      star (fun j => φ (r, j)) ⬝ᵥ (fun j => φ (r, j)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h r]
  rw [← hl, ← vsq_eq, ← vsq_eq] at key
  exact_mod_cast key

theorem iso_G (n : ℕ) {R : Type} [Fintype R] [DecidableEq R]
    (ζ : R × (Logical n × Retained n) → ℂ)
    (hζ : ∀ i, ζ i ≠ 0 → ∀ q ∈ rootSet n, i.2.2.1 q = false) :
    vnorm (lift (Gop n) ζ) = vnorm ζ := by
  apply lift_iso
  intro r
  rw [Gop, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (recordEncoding n)ᴴ,
    recordEncoding_iso, Matrix.one_mul, ← Matrix.mulVec_mulVec, FL, auxLift_conjT]
  funext ⟨l, a, d⟩
  rw [auxLift_mulVec]
  have : (fun x => (auxLift (setOp (rootSet n) (endCarrier n)) *ᵥ fun j => ζ (r, j)) (l, x, d)) =
      setOp (rootSet n) (endCarrier n) *ᵥ (fun x => ζ (r, (l, (x, d)))) := by
    funext x; rw [auxLift_mulVec]
  rw [this]
  convert congrFun (setOp_adj (rootSet n) (endCarrier n) (fun x => ζ (r, (l, (x, d)))) (fun u hu => hζ _ hu)) a using 3

theorem iso_M {n : ℕ} (E : StaticErrors n) (Ω Δ : ℝ) {R : Type} [Fintype R] [DecidableEq R]
    (φ : R × (Logical n × Retained n) → ℂ)
    (hφ : ∀ i, φ i ≠ 0 → ∀ q ∈ rootCarrier n 0, i.2.2.1 q = false) :
    vnorm (lift (Mop E Ω Δ) φ) = vnorm φ := by
  apply lift_iso
  intro r
  have hU := evolve_unitary _ (herm_realized E Ω Δ) (Real.pi / Ω)
  have hMM : (Mop E Ω Δ)ᴴ * Mop E Ω Δ = (P0 n)ᴴ * P0 n := by
    rw [Mop, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (evolve (realizedHamiltonian E Ω Δ) (Real.pi / Ω))ᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc (recordEncoding n)ᴴ, recordEncoding_iso, Matrix.one_mul]
  rw [hMM, ← Matrix.mulVec_mulVec, P0, auxLift_conjT]
  funext ⟨l, a, d⟩
  rw [auxLift_mulVec]
  have : (fun x => (auxLift (setOp (rootCarrier n 0) (startCarrier n)) *ᵥ fun j => φ (r, j)) (l, x, d)) =
      setOp (rootCarrier n 0) (startCarrier n) *ᵥ (fun x => φ (r, (l, (x, d)))) := by
    funext x; rw [auxLift_mulVec]
  rw [this]
  convert congrFun (setOp_adj (rootCarrier n 0) (startCarrier n) (fun x => φ (r, (l, (x, d)))) (fun u hu => hφ _ hu)) a using 3

end ScalablePassiveQRAM.Device.STAT


