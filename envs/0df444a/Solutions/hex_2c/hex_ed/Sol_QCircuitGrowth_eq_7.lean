-- Prove2me | solution 1 for QCircuitGrowth.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:23:16.915005+00:00
-- url     : https://prove2.me/submissions/ff6c9942-0284-4eae-afb6-03476504a04c

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates
import Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
import Theorems.hex_53.hex_9e.Thm_QCircuitGrowth_sec2_zero_set_null
import Theorems.hex_7c.hex_95.Thm_Algebra_ringKrullDim_eq_toENat_trdeg_of_finiteType

open MeasureTheory

open QCircuitGrowth

namespace E7

open Matrix

/-! ### Polynomial maps in real coordinates -/

section Poly

variable {n : ℕ}

/-- `f` is a polynomial map: every real coordinate of `f x` is a real polynomial in the
coordinates `crd x`. -/
def IsPolyMat {X σ : Type} (crd : X → σ → ℝ) (f : X → MatN n) : Prop :=
  ∃ P : Qubits n × Qubits n × Bool → MvPolynomial σ ℝ,
    ∀ x c, MvPolynomial.eval (crd x) (P c) = realCoord (f x) c

lemma isPolyMat_one {X σ : Type} (crd : X → σ → ℝ) : IsPolyMat (n := n) crd (fun _ => 1) :=
  ⟨fun c => MvPolynomial.C (realCoord (1 : MatN n) c), fun x c => by simp⟩

lemma isPolyMat_mul {X σ : Type} {crd : X → σ → ℝ} {f g : X → MatN n}
    (hf : IsPolyMat crd f) (hg : IsPolyMat crd g) :
    IsPolyMat crd (fun x => f x * g x) := by
  obtain ⟨Pf, hPf⟩ := hf
  obtain ⟨Pg, hPg⟩ := hg
  refine ⟨fun c => if c.2.2 then
      ∑ k, (Pf (c.1, k, false) * Pg (k, c.2.1, true) + Pf (c.1, k, true) * Pg (k, c.2.1, false))
    else
      ∑ k, (Pf (c.1, k, false) * Pg (k, c.2.1, false) - Pf (c.1, k, true) * Pg (k, c.2.1, true)),
    fun x c => ?_⟩
  obtain ⟨a, b, s⟩ := c
  cases s
  · simp only [Bool.false_eq_true, if_false, map_sum, map_sub, map_mul, hPf, hPg, realCoord,
      if_true, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  · simp only [if_true, map_sum, map_add, map_mul, hPf, hPg, realCoord, Bool.false_eq_true,
      if_false, Matrix.mul_apply, Complex.im_sum, Complex.mul_im]

lemma isPolyMat_prod {X σ : Type} {crd : X → σ → ℝ} {L : ℕ} (f : Fin L → X → MatN n)
    (hf : ∀ l, IsPolyMat crd (f l)) :
    IsPolyMat crd (fun x => (List.ofFn fun l => f l x).prod) := by
  induction L with
  | zero => simpa using isPolyMat_one crd
  | succ L ih =>
    have h := isPolyMat_mul (hf 0) (ih (fun l => f l.succ) (fun l => hf l.succ))
    simpa [List.ofFn_succ, List.prod_cons] using h

lemma isPolyMat_embed {X : Type} {m : ℕ} (crd : X → Fin m × Fin 4 × Fin 4 × Bool → ℝ)
    (M : X → Fin m → Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ x t a b, crd x (t, a, b, false) = (M x t a b).re ∧ crd x (t, a, b, true) = (M x t a b).im)
    (i j : Fin n) (t : Fin m) : IsPolyMat crd (fun x => embed i j (M x t)) := by
  refine ⟨fun c => if ∀ l, l ≠ i → l ≠ j → c.1 l = c.2.1 l then
      MvPolynomial.X (t, enc (c.1 i) (c.1 j), enc (c.2.1 i) (c.2.1 j), c.2.2) else 0,
    fun x c => ?_⟩
  obtain ⟨a, b, s⟩ := c
  simp only [realCoord, embed, Matrix.of_apply]
  cases s <;> split_ifs <;> simp_all

lemma isPolyMat_constructMat {X : Type} (B : Architecture n) (k : ℕ)
    (crd : X → Fin (k * B.size) × Fin 4 × Fin 4 × Bool → ℝ)
    (M : X → Fin (k * B.size) → Matrix (Fin 4) (Fin 4) ℂ)
    (hM : ∀ x t a b, crd x (t, a, b, false) = (M x t a b).re ∧ crd x (t, a, b, true) = (M x t a b).im) :
    IsPolyMat crd (fun x => constructMat B k (M x)) := by
  unfold constructMat blockMat
  apply isPolyMat_prod
  intro j
  apply isPolyMat_prod
  intro t
  exact isPolyMat_embed crd M hM _ _ _

lemma isPolyMat_F (B : Architecture n) (k : ℕ) : IsPolyMat configCoord (F B k) :=
  isPolyMat_constructMat B k configCoord (fun x i => (x i : Matrix (Fin 4) (Fin 4) ℂ))
    (fun x t a b => by simp [configCoord])

lemma eval_bind₁' {σ τ : Type} (g : τ → ℝ) (h : σ → MvPolynomial τ ℝ) (φ : MvPolynomial σ ℝ) :
    MvPolynomial.eval g (MvPolynomial.bind₁ h φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval g (h i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

end Poly

lemma mem_vanishing {n : ℕ} (A : Set (MatN n)) (p : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) :
    p ∈ vanishing A ↔ ∀ a ∈ A, MvPolynomial.eval (realCoord a) p = 0 := by
  unfold vanishing
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h a ha
    exact h _ ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

lemma dimSet_le_of_vanishing_le {n : ℕ} {A A' : Set (MatN n)} (h : vanishing A ≤ vanishing A') :
    dimSet A' ≤ dimSet A :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)


instance haarProd_prob (m : ℕ) : IsProbabilityMeasure (haarProd m) := by
  unfold haarProd; infer_instance

/-! ### Vanishing ideals of images of polynomial maps are prime -/

/-- A map `SU(4)^m → ℝ^τ` whose coordinates are real polynomials in the real coordinates. -/
def IsPolyFun {m : ℕ} {τ : Type} (H : Config m → τ → ℝ) : Prop :=
  ∃ Q : τ → MvPolynomial (Fin m × Fin 4 × Fin 4 × Bool) ℝ,
    ∀ x c, H x c = MvPolynomial.eval (configCoord x) (Q c)

lemma vanishingIdeal_range_isPrime {m : ℕ} {τ : Type} (H : Config m → τ → ℝ) (hH : IsPolyFun H) :
    (MvPolynomial.vanishingIdeal ℝ (Set.range H)).IsPrime := by
  obtain ⟨Q, hQ⟩ := hH
  have key : ∀ (p : MvPolynomial τ ℝ) x, MvPolynomial.eval (H x) p =
      MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ Q p) := by
    intro p x
    rw [eval_bind₁', show (fun c => MvPolynomial.eval (configCoord x) (Q c)) = H x from
      funext fun c => (hQ x c).symm]
  have hmem : ∀ p, p ∈ MvPolynomial.vanishingIdeal ℝ (Set.range H) ↔
      ∀ x, MvPolynomial.eval (H x) p = 0 := by
    intro p
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro h x; exact h _ ⟨x, rfl⟩
    · rintro h _ ⟨x, rfl⟩; exact h x
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial τ ℝ) ∈ MvPolynomial.vanishingIdeal ℝ (Set.range H) := by
      rw [htop]; exact Submodule.mem_top
    rw [hmem] at h1
    simpa using h1 (fun _ => 1)
  · intro p q hpq
    by_contra hcon
    push Not at hcon
    obtain ⟨hp, hq⟩ := hcon
    rw [hmem] at hp hq hpq
    push Not at hp hq
    obtain ⟨xp, hxp⟩ := hp
    obtain ⟨xq, hxq⟩ := hq
    have hnp := sec2_zero_set_null m (MvPolynomial.bind₁ Q p) ⟨xp, by rw [← key]; exact hxp⟩
    have hnq := sec2_zero_set_null m (MvPolynomial.bind₁ Q q) ⟨xq, by rw [← key]; exact hxq⟩
    have hcover : (Set.univ : Set (Config m)) ⊆
        {x | MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ Q p) = 0} ∪
          {x | MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ Q q) = 0} := by
      intro x _
      have := hpq x
      rw [map_mul, mul_eq_zero, key, key] at this
      exact this
    have h1 := (measure_mono (μ := haarProd m) hcover).trans (measure_union_le _ _)
    rw [measure_univ, hnp, hnq, add_zero] at h1
    exact absurd h1 (by norm_num)

/-! ### Dimension equals transcendence degree for these coordinate rings -/

/-- The coordinate ring `ℝ[X]/I(A)`. -/
abbrev CR {n : ℕ} (A : Set (MatN n)) := MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A

lemma dimSet_eq_trdeg {n : ℕ} (A : Set (MatN n)) [(vanishing A).IsPrime] :
    dimSet A = (Cardinal.toENat (Algebra.trdeg ℝ (CR A)) : WithBot ℕ∞) :=
  Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType ℝ (CR A)

/-! ### Coordinates of a product of matrices -/

/-- The real coordinates of `a * b` as polynomials in those of `a` (left) and `b` (right). -/
noncomputable def mulPoly {n : ℕ} (c : Qubits n × Qubits n × Bool) :
    MvPolynomial ((Qubits n × Qubits n × Bool) ⊕ (Qubits n × Qubits n × Bool)) ℝ :=
  if c.2.2 then
    ∑ k, (MvPolynomial.X (Sum.inl (c.1, k, false)) * MvPolynomial.X (Sum.inr (k, c.2.1, true)) +
      MvPolynomial.X (Sum.inl (c.1, k, true)) * MvPolynomial.X (Sum.inr (k, c.2.1, false)))
  else
    ∑ k, (MvPolynomial.X (Sum.inl (c.1, k, false)) * MvPolynomial.X (Sum.inr (k, c.2.1, false)) -
      MvPolynomial.X (Sum.inl (c.1, k, true)) * MvPolynomial.X (Sum.inr (k, c.2.1, true)))

lemma eval_mulPoly {n : ℕ} (a b : MatN n) (c : Qubits n × Qubits n × Bool) :
    MvPolynomial.eval (Sum.elim (realCoord a) (realCoord b)) (mulPoly c) = realCoord (a * b) c := by
  obtain ⟨i, j, s⟩ := c
  cases s
  · simp [mulPoly, realCoord, Matrix.mul_apply, Complex.re_sum, Complex.mul_re]
  · simp [mulPoly, realCoord, Matrix.mul_apply, Complex.im_sum, Complex.mul_im]

/-! ### Transcendence degree of the coordinate ring of a product set -/

section Product

variable {n : ℕ}

/-- Pairs `(a, b) ∈ A × B` in real coordinates (left copy for `a`, right copy for `b`). -/
def pairSet (A B : Set (MatN n)) :
    Set ((Qubits n × Qubits n × Bool) ⊕ (Qubits n × Qubits n × Bool) → ℝ) :=
  Set.image2 (fun a b => Sum.elim (realCoord a) (realCoord b)) A B

/-- The coordinate ring of `A × B`. -/
abbrev RAB (A B : Set (MatN n)) :=
  MvPolynomial ((Qubits n × Qubits n × Bool) ⊕ (Qubits n × Qubits n × Bool)) ℝ ⧸
    MvPolynomial.vanishingIdeal ℝ (pairSet A B)

lemma mem_vanishing_pair (A B : Set (MatN n))
    (p : MvPolynomial ((Qubits n × Qubits n × Bool) ⊕ (Qubits n × Qubits n × Bool)) ℝ) :
    p ∈ MvPolynomial.vanishingIdeal ℝ (pairSet A B) ↔
      ∀ a ∈ A, ∀ b ∈ B, MvPolynomial.eval (Sum.elim (realCoord a) (realCoord b)) p = 0 := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro h a ha b hb
    exact h _ ⟨a, ha, b, hb, rfl⟩
  · rintro h _ ⟨a, ha, b, hb, rfl⟩
    exact h a ha b hb

lemma vanL (A B : Set (MatN n)) :
    vanishing A ≤ (MvPolynomial.vanishingIdeal ℝ (pairSet A B)).comap
      (MvPolynomial.rename (R := ℝ) (Sum.inl : _ → (Qubits n × Qubits n × Bool) ⊕ _)) := by
  intro p hp
  rw [Ideal.mem_comap, mem_vanishing_pair]
  intro a ha b hb
  rw [MvPolynomial.eval_rename, Sum.elim_comp_inl]
  exact (mem_vanishing A p).1 hp a ha

lemma vanR (A B : Set (MatN n)) :
    vanishing B ≤ (MvPolynomial.vanishingIdeal ℝ (pairSet A B)).comap
      (MvPolynomial.rename (R := ℝ) (Sum.inr : _ → (Qubits n × Qubits n × Bool) ⊕ _)) := by
  intro p hp
  rw [Ideal.mem_comap, mem_vanishing_pair]
  intro a ha b hb
  rw [MvPolynomial.eval_rename, Sum.elim_comp_inr]
  exact (mem_vanishing B p).1 hp b hb

/-- The left factor `ℝ[A] → ℝ[A × B]`. -/
noncomputable def ιL (A B : Set (MatN n)) : CR A →ₐ[ℝ] RAB A B :=
  Ideal.quotientMapₐ _ (MvPolynomial.rename Sum.inl) (vanL A B)

/-- The right factor `ℝ[B] → ℝ[A × B]`. -/
noncomputable def ιR (A B : Set (MatN n)) : CR B →ₐ[ℝ] RAB A B :=
  Ideal.quotientMapₐ _ (MvPolynomial.rename Sum.inr) (vanR A B)

lemma ιL_injective (A B : Set (MatN n)) (hB : B.Nonempty) : Function.Injective (ιL A B) := by
  obtain ⟨b, hb⟩ := hB
  refine Ideal.quotientMap_injective' (H := vanL A B) (fun p hp => ?_)
  rw [Ideal.mem_comap, mem_vanishing_pair] at hp
  rw [mem_vanishing]
  intro a ha
  have := hp a ha b hb
  rw [show (MvPolynomial.rename Sum.inl).toRingHom p = MvPolynomial.rename Sum.inl p from rfl,
    MvPolynomial.eval_rename, Sum.elim_comp_inl] at this
  exact this

lemma ιR_injective (A B : Set (MatN n)) (hA : A.Nonempty) : Function.Injective (ιR A B) := by
  obtain ⟨a, ha⟩ := hA
  refine Ideal.quotientMap_injective' (H := vanR A B) (fun p hp => ?_)
  rw [Ideal.mem_comap, mem_vanishing_pair] at hp
  rw [mem_vanishing]
  intro b hb
  have := hp a ha b hb
  rw [show (MvPolynomial.rename Sum.inr).toRingHom p = MvPolynomial.rename Sum.inr p from rfl,
    MvPolynomial.eval_rename, Sum.elim_comp_inr] at this
  exact this

lemma ιL_mk (A B : Set (MatN n)) (p : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) :
    ιL A B (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl p) := rfl

lemma ιR_mk (A B : Set (MatN n)) (p : MvPolynomial (Qubits n × Qubits n × Bool) ℝ) :
    ιR A B (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inr p) := rfl

lemma vanM (A B : Set (MatN n)) :
    vanishing (Set.image2 (· * ·) A B) ≤ (MvPolynomial.vanishingIdeal ℝ (pairSet A B)).comap
      (MvPolynomial.bind₁ mulPoly) := by
  intro p hp
  rw [Ideal.mem_comap, mem_vanishing_pair]
  intro a ha b hb
  rw [eval_bind₁']
  simp_rw [eval_mulPoly]
  exact (mem_vanishing _ p).1 hp _ ⟨a, ha, b, hb, rfl⟩

/-- Pull-back along multiplication `ℝ[A·B] → ℝ[A × B]`. -/
noncomputable def φM (A B : Set (MatN n)) : CR (Set.image2 (· * ·) A B) →ₐ[ℝ] RAB A B :=
  Ideal.quotientMapₐ _ (MvPolynomial.bind₁ mulPoly) (vanM A B)

lemma φM_injective (A B : Set (MatN n)) : Function.Injective (φM A B) := by
  refine Ideal.quotientMap_injective' (H := vanM A B) (fun p hp => ?_)
  rw [Ideal.mem_comap, mem_vanishing_pair] at hp
  rw [mem_vanishing]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have := hp a ha b hb
  rw [show (MvPolynomial.bind₁ mulPoly).toRingHom p = MvPolynomial.bind₁ mulPoly p from rfl,
    eval_bind₁'] at this
  simp_rw [eval_mulPoly] at this
  exact this

/-- Algebraicity over the image of a transcendence basis. -/
lemma isAlgebraic_transport {Z : Type} [CommRing Z] [Algebra ℝ Z] {T : Type} [CommRing T]
    [IsDomain T] [Algebra ℝ T] (ι : Z →ₐ[ℝ] T) (hι : Function.Injective ι) (s : Set Z)
    (hs : IsTranscendenceBasis ℝ ((↑) : s → Z)) (t : Set T) (hsub : ι '' s ⊆ t) (a : Z) :
    IsAlgebraic (Algebra.adjoin ℝ t) (ι a) := by
  have hZ : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range ((↑) : s → Z))) Z := hs.isAlgebraic
  rw [Subtype.range_coe] at hZ
  obtain ⟨p, hp0, hpa⟩ := hZ.isAlgebraic a
  have hmapK : ∀ y ∈ Algebra.adjoin ℝ s, ι y ∈ Algebra.adjoin ℝ t := by
    intro y hy
    have : ι y ∈ (Algebra.adjoin ℝ s).map ι := ⟨y, hy, rfl⟩
    rw [AlgHom.map_adjoin] at this
    exact Algebra.adjoin_mono hsub this
  let ψ : Algebra.adjoin ℝ s →+* Algebra.adjoin ℝ t :=
    (ι.toRingHom.comp (Algebra.adjoin ℝ s).val.toRingHom).codRestrict (Algebra.adjoin ℝ t)
      (fun y => hmapK y y.2)
  have hψ : Function.Injective ψ := by
    intro y z hyz
    have : ι y = ι z := congrArg Subtype.val hyz
    exact Subtype.val_injective (hι this)
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).2 hp0, ?_⟩
  have hcomp : (algebraMap (Algebra.adjoin ℝ t) T).comp ψ =
      ι.toRingHom.comp (algebraMap (Algebra.adjoin ℝ s) Z) := by
    ext y
    rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  rw [Polynomial.aeval_def] at hpa
  exact (Polynomial.hom_eval₂ p (algebraMap (Algebra.adjoin ℝ s) Z) ι.toRingHom a).symm.trans
    (by rw [hpa, map_zero])

theorem trdeg_image2_mul_le (A B : Set (MatN n)) (hA : A.Nonempty) (hB : B.Nonempty)
    [(vanishing A).IsPrime] [(vanishing B).IsPrime]
    [(MvPolynomial.vanishingIdeal ℝ (pairSet A B)).IsPrime] :
    Algebra.trdeg ℝ (CR (Set.image2 (· * ·) A B)) ≤
      Algebra.trdeg ℝ (CR A) + Algebra.trdeg ℝ (CR B) := by
  classical
  have : @FaithfulSMul ℝ (CR A) Algebra.toSMul :=
    (faithfulSMul_iff_algebraMap_injective ℝ (CR A)).mpr (algebraMap ℝ (CR A)).injective
  have : @FaithfulSMul ℝ (CR B) Algebra.toSMul :=
    (faithfulSMul_iff_algebraMap_injective ℝ (CR B)).mpr (algebraMap ℝ (CR B)).injective
  obtain ⟨sA, hsA⟩ := exists_isTranscendenceBasis ℝ (CR A)
  obtain ⟨sB, hsB⟩ := exists_isTranscendenceBasis ℝ (CR B)
  set t : Set (RAB A B) := ιL A B '' sA ∪ ιR A B '' sB with ht
  have hgen : ∀ v, IsAlgebraic (Algebra.adjoin ℝ t)
      (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℝ (pairSet A B)) (MvPolynomial.X v)) := by
    rintro (c | c)
    · have e : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℝ (pairSet A B))
          (MvPolynomial.X (Sum.inl c)) = ιL A B (Ideal.Quotient.mk _ (MvPolynomial.X c)) := by
        rw [ιL_mk, MvPolynomial.rename_X]
      rw [e]
      exact isAlgebraic_transport (ιL A B) (ιL_injective A B hB) sA hsA t Set.subset_union_left _
    · have e : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℝ (pairSet A B))
          (MvPolynomial.X (Sum.inr c)) = ιR A B (Ideal.Quotient.mk _ (MvPolynomial.X c)) := by
        rw [ιR_mk, MvPolynomial.rename_X]
      rw [e]
      exact isAlgebraic_transport (ιR A B) (ιR_injective A B hA) sB hsB t Set.subset_union_right _
  haveI halg : Algebra.IsAlgebraic (Algebra.adjoin ℝ t) (RAB A B) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction P using MvPolynomial.induction_on with
    | C a =>
      have e : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℝ (pairSet A B)) (MvPolynomial.C a) =
          algebraMap (Algebra.adjoin ℝ t) (RAB A B) (algebraMap ℝ (Algebra.adjoin ℝ t) a) := rfl
      rw [e]
      exact isAlgebraic_algebraMap _
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p v hp => rw [map_mul]; exact hp.mul (hgen v)
  have h1 := trdeg_le_of_injective (φM A B) (φM_injective A B)
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℝ t
  have h3 : Cardinal.mk t ≤ Cardinal.mk sA + Cardinal.mk sB :=
    (Cardinal.mk_union_le _ _).trans (add_le_add Cardinal.mk_image_le Cardinal.mk_image_le)
  rw [hsA.cardinalMk_eq_trdeg, hsB.cardinalMk_eq_trdeg] at h3
  exact h1.trans (h2.trans h3)

theorem dimSet_image2_mul_le (A B : Set (MatN n)) (hA : A.Nonempty) (hB : B.Nonempty)
    [(vanishing A).IsPrime] [(vanishing B).IsPrime]
    [(MvPolynomial.vanishingIdeal ℝ (pairSet A B)).IsPrime]
    [(vanishing (Set.image2 (· * ·) A B)).IsPrime] :
    dimSet (Set.image2 (· * ·) A B) ≤ dimSet A + dimSet B := by
  rw [dimSet_eq_trdeg, dimSet_eq_trdeg A, dimSet_eq_trdeg B]
  have h : Cardinal.toENat (Algebra.trdeg ℝ (CR (Set.image2 (· * ·) A B))) ≤
      Cardinal.toENat (Algebra.trdeg ℝ (CR A) + Algebra.trdeg ℝ (CR B)) :=
    Cardinal.toENat.monotone' (trdeg_image2_mul_le A B hA hB)
  rw [map_add] at h
  exact_mod_cast h

end Product

/-! ### Splitting a `(k₁ + k₂)`-block circuit -/

/-- The first `k₁` blocks of a `(k₁ + k₂)`-block configuration. -/
def cfgL {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) (x : Config ((k₁ + k₂) * B.size)) :
    Config (k₁ * B.size) :=
  fun i => x (finProdFinEquiv (Fin.castAdd k₂ (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))

/-- The last `k₂` blocks of a `(k₁ + k₂)`-block configuration. -/
def cfgR {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) (x : Config ((k₁ + k₂) * B.size)) :
    Config (k₂ * B.size) :=
  fun i => x (finProdFinEquiv (Fin.natAdd k₁ (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))

lemma F_add {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) (x : Config ((k₁ + k₂) * B.size)) :
    F B (k₁ + k₂) x = F B k₁ (cfgL B k₁ k₂ x) * F B k₂ (cfgR B k₁ k₂ x) := by
  simp only [F, constructMat]
  rw [List.ofFn_add, List.prod_append]
  congr 2
  · refine congrArg List.ofFn (funext fun j => ?_)
    refine congrArg (blockMat B) (funext fun t => ?_)
    simp only [cfgL, Equiv.symm_apply_apply]
    rfl
  · refine congrArg List.ofFn (funext fun j => ?_)
    refine congrArg (blockMat B) (funext fun t => ?_)
    simp only [cfgR, Equiv.symm_apply_apply]

lemma UB_add_subset {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) :
    UB B (k₁ + k₂) ⊆ Set.image2 (· * ·) (UB B k₁) (UB B k₂) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨cfgL B k₁ k₂ x, rfl⟩, _, ⟨cfgR B k₁ k₂ x, rfl⟩, (F_add B k₁ k₂ x).symm⟩

/-! ### Primality for the sets of the second proof -/

section Prime

variable {n : ℕ}

lemma vanishing_range_isPrime {M : ℕ} (G : Config M → MatN n) (hG : IsPolyMat configCoord G) :
    (vanishing (Set.range G)).IsPrime := by
  unfold vanishing
  rw [← Set.range_comp]
  obtain ⟨P, hP⟩ := hG
  exact vanishingIdeal_range_isPrime (fun x => realCoord (G x)) ⟨P, fun x c => (hP x c).symm⟩

/-- The first `M₁` coordinates of `SU(4)^{M₁+M₂}`. -/
def fstC {M₁ M₂ : ℕ} (x : Config (M₁ + M₂)) : Config M₁ := fun i => x (Fin.castAdd M₂ i)

/-- The last `M₂` coordinates of `SU(4)^{M₁+M₂}`. -/
def sndC {M₁ M₂ : ℕ} (x : Config (M₁ + M₂)) : Config M₂ := fun j => x (Fin.natAdd M₁ j)

lemma fstC_append {M₁ M₂ : ℕ} (x₁ : Config M₁) (x₂ : Config M₂) :
    fstC (Fin.append x₁ x₂) = x₁ := by
  funext i; simp [fstC]

lemma sndC_append {M₁ M₂ : ℕ} (x₁ : Config M₁) (x₂ : Config M₂) :
    sndC (Fin.append x₁ x₂) = x₂ := by
  funext j; simp [sndC]

lemma polyL {M₁ M₂ : ℕ} (G : Config M₁ → MatN n) (hG : IsPolyMat configCoord G) :
    ∃ Q : Qubits n × Qubits n × Bool → MvPolynomial (Fin (M₁ + M₂) × Fin 4 × Fin 4 × Bool) ℝ,
      ∀ x c, realCoord (G (fstC x)) c = MvPolynomial.eval (configCoord x) (Q c) := by
  obtain ⟨P, hP⟩ := hG
  refine ⟨fun c => MvPolynomial.rename (fun c' => (Fin.castAdd M₂ c'.1, c'.2)) (P c), fun x c => ?_⟩
  rw [MvPolynomial.eval_rename, ← hP]
  rfl

lemma polyR {M₁ M₂ : ℕ} (G : Config M₂ → MatN n) (hG : IsPolyMat configCoord G) :
    ∃ Q : Qubits n × Qubits n × Bool → MvPolynomial (Fin (M₁ + M₂) × Fin 4 × Fin 4 × Bool) ℝ,
      ∀ x c, realCoord (G (sndC x)) c = MvPolynomial.eval (configCoord x) (Q c) := by
  obtain ⟨P, hP⟩ := hG
  refine ⟨fun c => MvPolynomial.rename (fun c' => (Fin.natAdd M₁ c'.1, c'.2)) (P c), fun x c => ?_⟩
  rw [MvPolynomial.eval_rename, ← hP]
  rfl

lemma pairSet_isPrime {M₁ M₂ : ℕ} (G₁ : Config M₁ → MatN n) (G₂ : Config M₂ → MatN n)
    (h₁ : IsPolyMat configCoord G₁) (h₂ : IsPolyMat configCoord G₂) :
    (MvPolynomial.vanishingIdeal ℝ (pairSet (Set.range G₁) (Set.range G₂))).IsPrime := by
  obtain ⟨Q₁, hQ₁⟩ := polyL (M₂ := M₂) G₁ h₁
  obtain ⟨Q₂, hQ₂⟩ := polyR (M₁ := M₁) G₂ h₂
  have e : pairSet (Set.range G₁) (Set.range G₂) =
      Set.range (fun x : Config (M₁ + M₂) =>
        Sum.elim (realCoord (G₁ (fstC x))) (realCoord (G₂ (sndC x)))) := by
    ext f
    constructor
    · rintro ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩
      exact ⟨Fin.append x₁ x₂, by simp only [fstC_append, sndC_append]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨fstC x, rfl⟩, _, ⟨sndC x, rfl⟩, rfl⟩
  rw [e]
  refine vanishingIdeal_range_isPrime _ ⟨Sum.elim Q₁ Q₂, fun x c => ?_⟩
  rcases c with c | c
  · simp [hQ₁]
  · simp [hQ₂]

lemma image2_isPrime {M₁ M₂ : ℕ} (G₁ : Config M₁ → MatN n) (G₂ : Config M₂ → MatN n)
    (h₁ : IsPolyMat configCoord G₁) (h₂ : IsPolyMat configCoord G₂) :
    (vanishing (Set.image2 (· * ·) (Set.range G₁) (Set.range G₂))).IsPrime := by
  obtain ⟨Q₁, hQ₁⟩ := polyL (M₂ := M₂) G₁ h₁
  obtain ⟨Q₂, hQ₂⟩ := polyR (M₁ := M₁) G₂ h₂
  have e : realCoord '' Set.image2 (· * ·) (Set.range G₁) (Set.range G₂) =
      Set.range (fun x : Config (M₁ + M₂) => realCoord (G₁ (fstC x) * G₂ (sndC x))) := by
    ext f
    constructor
    · rintro ⟨_, ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, rfl⟩, rfl⟩, rfl⟩
      exact ⟨Fin.append x₁ x₂, by simp only [fstC_append, sndC_append]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨_, ⟨fstC x, rfl⟩, _, ⟨sndC x, rfl⟩, rfl⟩, rfl⟩
  unfold vanishing
  rw [e]
  refine vanishingIdeal_range_isPrime _
    ⟨fun c => MvPolynomial.bind₁ (Sum.elim Q₁ Q₂) (mulPoly c), fun x c => ?_⟩
  show realCoord (G₁ (fstC x) * G₂ (sndC x)) c =
    MvPolynomial.eval (configCoord x) (MvPolynomial.bind₁ (Sum.elim Q₁ Q₂) (mulPoly c))
  rw [← eval_mulPoly, eval_bind₁']
  rw [show (fun i => MvPolynomial.eval (configCoord x) (Sum.elim Q₁ Q₂ i)) =
      Sum.elim (realCoord (G₁ (fstC x))) (realCoord (G₂ (sndC x))) from
    funext fun v => by rcases v with v | v <;> simp [hQ₁, hQ₂]]

end Prime

lemma vanishing_anti {n : ℕ} {S T : Set (MatN n)} (h : S ⊆ T) : vanishing T ≤ vanishing S := by
  intro p hp
  rw [mem_vanishing] at hp ⊢
  exact fun a ha => hp a (h ha)

theorem main {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) :
    dimB B (k₁ + k₂) ≤ dimB B k₁ + dimB B k₂ := by
  have hP₁ := isPolyMat_F B k₁
  have hP₂ := isPolyMat_F B k₂
  haveI : (vanishing (UB B k₁)).IsPrime := vanishing_range_isPrime (F B k₁) hP₁
  haveI : (vanishing (UB B k₂)).IsPrime := vanishing_range_isPrime (F B k₂) hP₂
  haveI : (MvPolynomial.vanishingIdeal ℝ (pairSet (UB B k₁) (UB B k₂))).IsPrime :=
    pairSet_isPrime (F B k₁) (F B k₂) hP₁ hP₂
  haveI : (vanishing (Set.image2 (· * ·) (UB B k₁) (UB B k₂))).IsPrime :=
    image2_isPrime (F B k₁) (F B k₂) hP₁ hP₂
  have hne : ∀ k, (UB B k).Nonempty := fun k => ⟨_, ⟨fun _ => 1, rfl⟩⟩
  calc dimB B (k₁ + k₂) ≤ dimSet (Set.image2 (· * ·) (UB B k₁) (UB B k₂)) :=
        dimSet_le_of_vanishing_le (vanishing_anti (UB_add_subset B k₁ k₂))
    _ ≤ dimSet (UB B k₁) + dimSet (UB B k₂) := dimSet_image2_mul_le _ _ (hne k₁) (hne k₂)

end E7

open E7 in
/-- Eq. (7) (arXiv:2205.05668v1, p. 2): subadditivity `d^B(k₁ + k₂) ≤ d^B(k₁) + d^B(k₂)`. -/
theorem solution {n : ℕ} (B : Architecture n) (k₁ k₂ : ℕ) :
    dimB B (k₁ + k₂) ≤ dimB B k₁ + dimB B k₂ :=
  E7.main B k₁ k₂
