-- Prove2me | solution 1 for AlMaktryGunay2026.intro_example
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:03:17.716086+00:00
-- url     : https://prove2.me/submissions/737f7d2b-287e-4a76-b7ca-21a2227723c3

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace AlMaktryGunay2026

open Polynomial
theorem jordanJ_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    jordanJ n R i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := rfl

theorem jordanJ_pow_apply (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) (i j : Fin n) :
    (jordanJ n R ^ k) i j = if (j : ℕ) = (i : ℕ) + k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have : ¬ ((j : ℕ) = (i : ℕ) + 0) := fun e => h (Fin.ext (by omega))
      rw [if_neg h, if_neg this]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, jordanJ_apply, mul_ite, ite_mul, one_mul, zero_mul, mul_zero]
    by_cases h : (j : ℕ) = (i : ℕ) + (k + 1)
    · have hl : (i : ℕ) + k < n := by omega
      rw [Finset.sum_eq_single ⟨(i : ℕ) + k, hl⟩]
      · have h2 : (j : ℕ) = (i : ℕ) + k + 1 := by omega
        simp [h2, Nat.add_assoc]
      · intro b _ hb
        have : ¬ ((b : ℕ) = (i : ℕ) + k) := fun e => hb (Fin.ext e)
        simp [this]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hb : (b : ℕ) = (i : ℕ) + k
      · have : ¬ ((j : ℕ) = (b : ℕ) + 1) := by omega
        simp [this]
      · simp [hb]

theorem lemma_2_6 (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (∀ (k : ℕ) (i j : Fin n),
      (jordanJ n R ^ k) i j = if (j : ℕ) = (i : ℕ) + k then 1 else 0) ∧
    jordanJ n R ^ n = 0 ∧ ∀ k : ℕ, 0 < k → k < n → jordanJ n R ^ k ≠ 0 := by
  refine ⟨jordanJ_pow_apply n R, ?_, ?_⟩
  · ext i j
    rw [jordanJ_pow_apply]
    have : ¬ ((j : ℕ) = (i : ℕ) + n) := by omega
    simp [this]
  · intro k hk0 hkn h
    have := congrFun (congrFun h ⟨0, by omega⟩) ⟨k, hkn⟩
    rw [jordanJ_pow_apply] at this
    simp at this

theorem jordanJ_mem_Ut (n : ℕ) (R : Type*) [CommRing R] : jordanJ n R ∈ Ut n R := by
  intro i j hij
  rw [jordanJ_apply]
  have : ¬ ((j : ℕ) = (i : ℕ) + 1) := by
    have : (j : ℕ) < (i : ℕ) := hij
    omega
  simp [this]

theorem aeval_X_sub_C_jordan (F : Type*) [Field F] (n : ℕ) (a : F) (k : ℕ) :
    aeval (algebraMap F (Matrix (Fin n) (Fin n) F) a + jordanJ n F) ((X - C a) ^ k) =
      jordanJ n F ^ k := by
  rw [map_pow, map_sub, aeval_X, aeval_C]
  congr 1
  abel

theorem lemma_3_1 (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) (a : F) :
    minpoly F (algebraMap F (Matrix (Fin n) (Fin n) F) a + jordanJ n F) = (X - C a) ^ n := by
  have _hpos : 0 < n := hn
  set A := algebraMap F (Matrix (Fin n) (Fin n) F) a + jordanJ n F with hAdef
  have hJn : jordanJ n F ^ n = 0 := (lemma_2_6 n F).2.1
  have hdvd : minpoly F A ∣ (X - C a) ^ n := by
    apply minpoly.dvd
    rw [hAdef, aeval_X_sub_C_jordan, hJn]
  obtain ⟨i, hin, hassoc⟩ := (dvd_prime_pow (Polynomial.prime_X_sub_C a) n).1 hdvd
  have hint : IsIntegral F A := IsIntegral.of_finite F A
  have hmon : (minpoly F A).Monic := minpoly.monic hint
  have heq : minpoly F A = (X - C a) ^ i :=
    eq_of_monic_of_associated hmon ((monic_X_sub_C a).pow i) hassoc
  have hzero : jordanJ n F ^ i = 0 := by
    have := minpoly.aeval F A
    rw [heq, hAdef, aeval_X_sub_C_jordan] at this
    exact this
  rcases Nat.lt_or_ge i n with hi | hi
  · exfalso
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have : (1 : Matrix (Fin n) (Fin n) F) ≠ 0 := by
        intro h1
        have := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩
        simp at this
      exact this (by simpa using hzero)
    · exact (lemma_2_6 n F).2.2 i h0 hi hzero
  · rw [heq, show i = n by omega]

theorem upper_pow_mem (R : Type*) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (hA : A ∈ Ut n R) (k : ℕ) : A ^ k ∈ Ut n R :=
  Matrix.BlockTriangular.pow hA k

theorem aeval_apply_eq_sum (R : Type*) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (f : R[X]) (i j : Fin n) :
    (aeval A f) i j = ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (A ^ k) i j := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  simp [Matrix.smul_apply]

theorem aeval_mem_Ut (R : Type*) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (hA : A ∈ Ut n R) (f : R[X]) : aeval A f ∈ Ut n R := by
  intro i j hij
  rw [aeval_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [upper_pow_mem R n A hA k hij, mul_zero]

theorem upper_pow_diag (R : Type*) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (hA : A ∈ Ut n R) (k : ℕ) (i : Fin n) : (A ^ k) i i = A i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [upper_pow_mem R n A hA k h, zero_mul]
      · rw [hA h, mul_zero]
    · simp

theorem lemma_4_1 (R : Type*) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (hA : A ∈ Ut n R) (f : R[X]) (i : Fin n) : (aeval A f) i i = f.eval (A i i) := by
  rw [aeval_apply_eq_sum, eval_eq_sum_range]
  simp only [upper_pow_diag R n A hA]

theorem prod_X_sub_C_univ (F : Type*) [Field F] [Fintype F] :
    ∏ a : F, (X - C a) = (X ^ Fintype.card F - X : F[X]) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hmon : (X ^ Fintype.card F - X : F[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hq
  have hroots := FiniteField.roots_X_pow_card_sub_X F
  have hcard : (X ^ Fintype.card F - X : F[X]).roots.card =
      (X ^ Fintype.card F - X : F[X]).natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq F hq]
    simp
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [hroots] at this
  rw [← this, Finset.prod_eq_multiset_prod]

theorem dvd_of_forall_X_sub_C_pow_dvd (F : Type*) [Field F] [Fintype F] (n : ℕ) (f : F[X])
    (h : ∀ a : F, (X - C a) ^ n ∣ f) : (X ^ Fintype.card F - X) ^ n ∣ f := by
  rw [← prod_X_sub_C_univ, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact (pairwise_coprime_X_sub_C (s := fun x : F => x) Function.injective_id hab).pow
  · intro a _
    exact h a

theorem X_sub_C_dvd_X_pow_card_sub_X (F : Type*) [Field F] [Fintype F] (c : F) :
    X - C c ∣ (X ^ Fintype.card F - X : F[X]) := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]

theorem theorem_3_2 (F : Type*) [Field F] [Fintype F] (n : ℕ) (f : F[X]) :
    (∀ A ∈ Ut n F, aeval A f = 0) ↔ (X ^ Fintype.card F - X) ^ n ∣ f := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    apply dvd_of_forall_X_sub_C_pow_dvd
    intro a
    rw [← lemma_3_1 F n hn a]
    apply minpoly.dvd
    apply h
    intro i j hij
    have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    rw [Matrix.add_apply, jordanJ_mem_Ut n F hij, add_zero, Algebra.algebraMap_eq_smul_one]
    simp [Matrix.one_apply_ne hne]
  · rintro ⟨g, rfl⟩ A hA
    have hc : A.charpoly ∣ (X ^ Fintype.card F - X) ^ n := by
      rw [Matrix.charpoly_of_isUpperTriangular A hA]
      calc ∏ i, (X - C (A i i)) ∣ ∏ _i : Fin n, (X ^ Fintype.card F - X : F[X]) :=
            Finset.prod_dvd_prod_of_dvd _ _ fun i _ => X_sub_C_dvd_X_pow_card_sub_X F (A i i)
        _ = (X ^ Fintype.card F - X) ^ n := by simp
    obtain ⟨h, hh⟩ := hc
    rw [map_mul, hh, map_mul, Matrix.aeval_self_charpoly, zero_mul, zero_mul]

theorem aeval_DU_mk (R : Type*) [CommRing R] (n : ℕ) (p f : R[X]) :
    aeval (AdjoinRoot.mk (X ^ n : R[X]) p) f = AdjoinRoot.mk (X ^ n : R[X]) (f.comp p) := by
  rw [← AdjoinRoot.aeval_eq p, ← aeval_comp, AdjoinRoot.aeval_eq]

theorem X_dvd_pow_card_sub (F : Type*) [Field F] [Fintype F] (p : F[X]) :
    X ∣ p ^ Fintype.card F - p := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_pow, FiniteField.pow_card, sub_self]

theorem corollary_3_3 (F : Type*) [Field F] [Fintype F] (n : ℕ) (f : F[X]) :
    (∀ u : DU n F, aeval u f = 0) ↔ (X ^ Fintype.card F - X) ^ n ∣ f := by
  constructor
  · intro h
    apply dvd_of_forall_X_sub_C_pow_dvd
    intro a
    have := h (AdjoinRoot.mk (X ^ n) (X + C a))
    rw [aeval_DU_mk, AdjoinRoot.mk_eq_zero] at this
    exact X_sub_C_pow_dvd_iff.2 this
  · rintro ⟨g, rfl⟩ u
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective u
    rw [aeval_DU_mk, AdjoinRoot.mk_eq_zero, mul_comp, pow_comp, sub_comp, X_pow_comp, X_comp]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (X_dvd_pow_card_sub F p) n) _

theorem scalarFn_eq_iff (F : Type*) [Field F] [Fintype F] (n : ℕ) (f g : F[X]) :
    scalarFn n f = scalarFn n g ↔ (X ^ Fintype.card F - X) ^ n ∣ f - g := by
  rw [← theorem_3_2]
  constructor
  · intro h A hA
    have := congrFun h ⟨A, hA⟩
    simp only [scalarFn] at this
    rw [map_sub, this, sub_self]
  · intro h
    funext A
    have := h A.1 A.2
    rw [map_sub, sub_eq_zero] at this
    exact this

theorem nullPoly_monic (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    ((X ^ Fintype.card F - X : F[X]) ^ n).Monic := by
  apply Monic.pow
  apply monic_X_pow_sub
  rw [degree_X]
  exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)

theorem nullPoly_natDegree (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    ((X ^ Fintype.card F - X : F[X]) ^ n).natDegree = n * Fintype.card F := by
  rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]

theorem nullPoly_degree (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    ((X ^ Fintype.card F - X : F[X]) ^ n).degree = ((n * Fintype.card F : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (nullPoly_monic F n).ne_zero, nullPoly_natDegree]

theorem card_adjoinRoot_monic (F : Type*) [Field F] [Fintype F] (g : F[X]) (hg : g.Monic) :
    Nat.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
  let b := (AdjoinRoot.powerBasis' hg).basis
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, AdjoinRoot.powerBasis'_dim]

theorem modByMonic_rel (F : Type*) [Field F] [Fintype F] (n : ℕ) (f : F[X]) :
    scalarFn n (f %ₘ ((X ^ Fintype.card F - X) ^ n)) = scalarFn n f := by
  rw [scalarFn_eq_iff]
  refine ⟨-(f /ₘ ((X ^ Fintype.card F - X) ^ n)), ?_⟩
  have := modByMonic_add_div f ((X ^ Fintype.card F - X : F[X]) ^ n)
  rw [mul_neg]
  linear_combination this

theorem theorem_3_4 (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (∀ f : F[X], ∃! r : F[X],
      r.degree < ((n * Fintype.card F : ℕ) : WithBot ℕ) ∧ scalarFn n r = scalarFn n f) ∧
    Nat.card (Set.range (scalarFn n (F := F))) = Fintype.card F ^ (n * Fintype.card F) := by
  have hmon := nullPoly_monic F n
  have hdeg := nullPoly_degree F n
  refine ⟨fun f => ⟨f %ₘ ((X ^ Fintype.card F - X) ^ n), ⟨?_, modByMonic_rel F n f⟩, ?_⟩, ?_⟩
  · rw [← hdeg]; exact degree_modByMonic_lt f hmon
  · rintro r ⟨hr, hrf⟩
    have h1 : (X ^ Fintype.card F - X) ^ n ∣ r - f %ₘ ((X ^ Fintype.card F - X) ^ n) := by
      rw [← scalarFn_eq_iff, hrf, modByMonic_rel]
    have h2 : (r - f %ₘ ((X ^ Fintype.card F - X) ^ n)).degree <
        ((X ^ Fintype.card F - X : F[X]) ^ n).degree := by
      rw [hdeg]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hr ?_)
      rw [← hdeg]; exact degree_modByMonic_lt f hmon
    exact sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h1 h2)
  · rw [← nullPoly_natDegree F n, ← card_adjoinRoot_monic F _ hmon]
    have key : ∀ p q : F[X], scalarFn n p = scalarFn n q ↔
        AdjoinRoot.mk ((X ^ Fintype.card F - X) ^ n) p =
          AdjoinRoot.mk ((X ^ Fintype.card F - X) ^ n) q := by
      intro p q
      rw [scalarFn_eq_iff, AdjoinRoot.mk_eq_mk]
    apply Nat.card_congr
    exact {
      toFun := fun y => AdjoinRoot.mk _ y.2.choose
      invFun := fun z => ⟨scalarFn n (AdjoinRoot.mk_surjective z).choose, ⟨_, rfl⟩⟩
      left_inv := by
        rintro ⟨y, hy⟩
        apply Subtype.ext
        exact ((key _ _).2 (AdjoinRoot.mk_surjective _).choose_spec).trans hy.choose_spec
      right_inv := by
        intro z
        change AdjoinRoot.mk _ (Exists.choose (⟨_, rfl⟩ : ∃ p, scalarFn n p =
          scalarFn n (AdjoinRoot.mk_surjective z).choose)) = z
        rw [(key _ _).1 (Exists.choose_spec (⟨_, rfl⟩ : ∃ p, scalarFn n p =
          scalarFn n (AdjoinRoot.mk_surjective z).choose)),
          (AdjoinRoot.mk_surjective z).choose_spec] }

/-- The constant-term map `DU_n(R) → R`, `a_0 + a_1 t + ⋯ ↦ a_0` (for `n ≥ 1`). -/
noncomputable def epsDU (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) : DU n R →ₐ[R] R :=
  AdjoinRoot.liftAlgHom (X ^ n : R[X]) (AlgHom.id R R) 0
    (by rw [eval₂_X_pow, zero_pow (by omega)])

theorem epsDU_mk (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (p : R[X]) :
    epsDU R n hn (AdjoinRoot.mk (X ^ n) p) = p.eval 0 := by
  simp only [epsDU, AdjoinRoot.liftAlgHom_mk]
  rfl

theorem epsDU_aeval (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : DU n R) (f : R[X]) :
    epsDU R n hn (aeval u f) = f.eval (epsDU R n hn u) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

theorem isNilpotent_of_epsDU (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : DU n R)
    (hu : epsDU R n hn u = 0) : IsNilpotent u := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective u
  rw [epsDU_mk] at hu
  have hX : X ∣ p := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact hu
  refine ⟨n, ?_⟩
  rw [← map_pow, AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow_of_dvd hX n

theorem isUnit_of_epsDU (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (u : DU n R)
    (hu : IsUnit (epsDU R n hn u)) : IsUnit u := by
  have hnil : IsNilpotent (u - algebraMap R (DU n R) (epsDU R n hn u)) := by
    apply isNilpotent_of_epsDU R n hn
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have := hnil.isUnit_add_right_of_commute (hu.map (algebraMap R (DU n R))) (Commute.all _ _)
  rwa [sub_add_cancel] at this

theorem DU_injective (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (f : R[X])
    (hinj : Function.Injective (fun r : R => f.eval r))
    (hunit : ∀ r : R, IsUnit (f.derivative.eval r)) :
    Function.Injective (fun u : DU n R => aeval u f) := by
  intro u v huv
  simp only at huv
  have he : epsDU R n hn u = epsDU R n hn v := by
    apply hinj
    simp only
    rw [← epsDU_aeval, ← epsDU_aeval, huv]
  obtain ⟨k, hk⟩ := binomExpansion (f.map (algebraMap R (DU n R))) v (u - v)
  rw [add_sub_cancel, eval_map_algebraMap, eval_map_algebraMap, derivative_map,
    eval_map_algebraMap, huv] at hk
  have hdz : epsDU R n hn (u - v) = 0 := by rw [map_sub, he, sub_self]
  have hU : IsUnit (aeval v (derivative f) + k * (u - v)) := by
    apply isUnit_of_epsDU R n hn
    rw [map_add, map_mul, hdz, mul_zero, add_zero, epsDU_aeval]
    exact hunit _
  have h0 : (aeval v (derivative f) + k * (u - v)) * (u - v) = 0 := by
    linear_combination (-1 : DU n R) * hk
  exact sub_eq_zero.1 ((hU.mul_right_eq_zero).1 h0)

instance DU_finite (F : Type*) [Field F] [Fintype F] (n : ℕ) : Finite (DU n F) := by
  have : Module.Finite F (DU n F) := (AdjoinRoot.powerBasis' (monic_X_pow n)).finite
  exact Module.finite_of_finite F

theorem DU_crit_of_bij (F : Type*) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n) (f : F[X])
    (hb : Function.Bijective (fun u : DU n F => aeval u f)) :
    Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0 := by
  have h1 : 1 ≤ n := by omega
  have hs : Function.Surjective (fun a : F => f.eval a) := by
    intro b
    obtain ⟨u, hu⟩ := hb.2 (algebraMap F (DU n F) b)
    refine ⟨epsDU F n h1 u, ?_⟩
    simp only at hu ⊢
    rw [← epsDU_aeval, hu, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨⟨Finite.injective_iff_surjective.2 hs, hs⟩, ?_⟩
  intro a ha
  set y : DU n F := AdjoinRoot.mk (X ^ n) (X ^ (n - 1)) with hy
  have hy0 : y ≠ 0 := by
    rw [hy, Ne, AdjoinRoot.mk_eq_zero]
    intro hd
    have := natDegree_le_of_dvd hd (pow_ne_zero _ X_ne_zero)
    rw [natDegree_X_pow, natDegree_X_pow] at this
    omega
  have hy2 : y ^ 2 = 0 := by
    rw [hy, ← map_pow, AdjoinRoot.mk_eq_zero, ← pow_mul]
    exact pow_dvd_pow X (by omega)
  have := aeval_add_of_sq_eq_zero f (algebraMap F (DU n F) a) y hy2
  rw [aeval_algebraMap_apply_eq_algebraMap_eval (p := derivative f), ha, map_zero, zero_mul,
    add_zero] at this
  have := hb.1 this
  exact hy0 (by simpa using this)

theorem perm_transfer (F : Type*) [Field F] {A B : Type*} [Ring A] [Algebra F A] [Ring B]
    [Algebra F B] (S : Set A) (T : Set B) (hS : S.Finite) (hT : T.Finite)
    (hTc : ∀ g : F[X], Set.MapsTo (fun b => aeval b g) T T)
    (hN : ∀ g : F[X], (∀ a ∈ S, aeval a g = 0) → ∀ b ∈ T, aeval b g = 0)
    (f : F[X]) (hf : IsPermOn S f) : IsPermOn T f := by
  set φ : A → A := fun a => aeval a f with hφ
  let P : ℕ → F[X] := fun k => (fun p : F[X] => f.comp p)^[k] X
  have hP : ∀ (k : ℕ) (c : A), aeval c (P k) = (fun x : A => aeval x f)^[k] c := by
    intro k c
    induction k with
    | zero => simp [P]
    | succ k ih =>
      simp only [P] at ih ⊢
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aeval_comp, ih]
  have : Finite S := hS.to_subtype
  let σ : Equiv.Perm S := Equiv.ofBijective _ hf.bijective
  have hσ : ∀ (k : ℕ) (x : S), ((σ ^ k) x : A) = φ^[k] x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  set m := orderOf σ with hm
  have hm0 : 0 < m := orderOf_pos σ
  have hnull : ∀ a ∈ S, aeval a (P m - X) = 0 := by
    intro a ha
    rw [map_sub, aeval_X, hP, ← hφ, ← hσ m ⟨a, ha⟩, hm, pow_orderOf_eq_one]
    simp
  have hT1 : ∀ b ∈ T, aeval b (P m) = b := by
    intro b hb
    have := hN _ hnull b hb
    rwa [map_sub, aeval_X, sub_eq_zero] at this
  have hsurj : Set.SurjOn (fun b => aeval b f) T T := by
    intro b hb
    refine ⟨aeval b (P (m - 1)), hTc _ hb, ?_⟩
    have hPm : P m = f.comp (P (m - 1)) := by
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hm', Nat.add_sub_cancel]
      exact Function.iterate_succ_apply' _ _ _
    simp only
    rw [← aeval_comp, ← hPm, hT1 b hb]
  exact (hT.surjOn_iff_bijOn_of_mapsTo (hTc f)).1 hsurj

theorem theorem_4_5 (F : Type*) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n) (f : F[X]) :
    (IsPermOn (Ut n F) f ↔
      Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0) ∧
    (Function.Bijective (fun u : DU n F => aeval u f) ↔
      Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0) := by
  have hDU : Function.Bijective (fun u : DU n F => aeval u f) ↔
      Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0 := by
    refine ⟨DU_crit_of_bij F n hn f, fun ⟨hb, hd⟩ => ?_⟩
    exact Finite.injective_iff_bijective.1
      (DU_injective F n (by omega) f hb.1 fun r => isUnit_iff_ne_zero.2 (hd r))
  refine ⟨?_, hDU⟩
  rw [← hDU, ← Set.bijOn_univ]
  have hUtfin : (Ut n F).Finite := Set.toFinite _
  constructor
  · intro h
    exact perm_transfer F (Ut n F) Set.univ hUtfin Set.finite_univ
      (fun g => Set.mapsTo_univ _ _)
      (fun g hg b _ => (corollary_3_3 F n g).2 ((theorem_3_2 F n g).1 hg) b) f h
  · intro h
    exact perm_transfer F Set.univ (Ut n F) Set.finite_univ hUtfin
      (fun g A hA => aeval_mem_Ut F n A hA g)
      (fun g hg A hA => (theorem_3_2 F n g).2 ((corollary_3_3 F n g).1 fun u => hg u trivial)
        A hA) f h

theorem aeval_dual (R : Type*) [CommRing R] (f : R[X]) (x : DualNumber R) :
    aeval x f = TrivSqZeroExt.inl (f.eval x.fst) +
      TrivSqZeroExt.inr (f.derivative.eval x.fst * x.snd) := by
  have hsq : (TrivSqZeroExt.inr x.snd : DualNumber R) ^ 2 = 0 := by
    rw [pow_two, TrivSqZeroExt.inr_mul_inr]
  have h := aeval_add_of_sq_eq_zero f (algebraMap R (DualNumber R) x.fst)
    (TrivSqZeroExt.inr x.snd) hsq
  rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_fst_add_inr_snd_eq] at h
  rw [h, ← TrivSqZeroExt.algebraMap_eq_inl, aeval_algebraMap_apply_eq_algebraMap_eval,
    aeval_algebraMap_apply_eq_algebraMap_eval, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.inl_mul_inr, smul_eq_mul]

theorem lemma_4_2 (R : Type*) [CommRing R] (f : R[X]) :
    Function.Bijective (fun u : DualNumber R => aeval u f) ↔
      Function.Bijective (fun r : R => f.eval r) ∧ ∀ r : R, IsUnit (f.derivative.eval r) := by
  constructor
  · intro hb
    have hinj : Function.Injective (fun r : R => f.eval r) := by
      intro a c hac
      have := hb.1 (a₁ := TrivSqZeroExt.inl a) (a₂ := TrivSqZeroExt.inl c) (by
        simp only
        rw [← TrivSqZeroExt.algebraMap_eq_inl, aeval_algebraMap_apply_eq_algebraMap_eval,
          aeval_algebraMap_apply_eq_algebraMap_eval]
        exact congrArg _ hac)
      exact TrivSqZeroExt.inl_injective this
    refine ⟨⟨hinj, fun b => ?_⟩, fun r => ?_⟩
    · obtain ⟨x, hx⟩ := hb.2 (TrivSqZeroExt.inl b)
      refine ⟨x.fst, ?_⟩
      have := congrArg TrivSqZeroExt.fst hx
      simp only [aeval_dual] at this
      simpa using this
    · obtain ⟨x, hx⟩ := hb.2 (TrivSqZeroExt.inl (f.eval r) + TrivSqZeroExt.inr 1)
      have h1 := congrArg TrivSqZeroExt.fst hx
      have h2 := congrArg TrivSqZeroExt.snd hx
      simp only [aeval_dual, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero] at h1
      simp only [aeval_dual, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add] at h2
      have hr : x.fst = r := hinj h1
      rw [hr] at h2
      exact IsUnit.of_mul_eq_one _ h2
  · rintro ⟨hb, hu⟩
    constructor
    · intro x y hxy
      simp only at hxy
      rw [aeval_dual, aeval_dual] at hxy
      have h1 := congrArg TrivSqZeroExt.fst hxy
      have h2 := congrArg TrivSqZeroExt.snd hxy
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero] at h1
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add] at h2
      have hfst : x.fst = y.fst := hb.1 h1
      rw [hfst] at h2
      have hsnd : x.snd = y.snd := (hu y.fst).mul_left_cancel h2
      exact TrivSqZeroExt.ext hfst hsnd
    · intro z
      obtain ⟨c, hc⟩ := hb.2 z.fst
      obtain ⟨v, hv⟩ := hu c
      refine ⟨TrivSqZeroExt.inl c + TrivSqZeroExt.inr (↑v⁻¹ * z.snd), ?_⟩
      simp only
      rw [aeval_dual]
      apply TrivSqZeroExt.ext
      · simpa using hc
      · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero]
        rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]

theorem remark_5_4 (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    (Matrix.single i₀ i₁ (1 : R)).IsUpperTriangular ∧
    (Matrix.single i₁ i₀ (1 : R)).IsLowerTriangular ∧
    ¬ (Matrix.single i₀ i₁ (1 : R) + Matrix.single i₁ i₀ 1).IsUpperTriangular ∧
    ¬ (Matrix.single i₀ i₁ (1 : R) + Matrix.single i₁ i₀ 1).IsLowerTriangular := by
  intro i₀ i₁
  have h01 : i₀ < i₁ := by simp [i₀, i₁, Fin.lt_def]
  have hne : i₀ ≠ i₁ := ne_of_lt h01
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have : ¬ (i₀ = i ∧ i₁ = j) := by
      rintro ⟨rfl, rfl⟩
      exact absurd (lt_trans h01 hij) (lt_irrefl _)
    simp [this]
  · intro i j hij
    have : ¬ (i₁ = i ∧ i₀ = j) := by
      rintro ⟨rfl, rfl⟩
      exact absurd (lt_trans h01 hij) (lt_irrefl _)
    simp [this]
  · intro h
    have := h (i := i₁) (j := i₀) h01
    simp [hne, hne.symm] at this
  · intro h
    have := h (i := i₀) (j := i₁) h01
    simp [hne, hne.symm] at this

theorem ordEval_eq_sum {k : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f : MvPolynomial (Fin k) R) (r : Fin k → A) (s : Finset (Fin k →₀ ℕ))
    (hs : f.support ⊆ s) :
    ordEval f r = ∑ m ∈ s, algebraMap R A (f.coeff m) * (List.ofFn fun i => r i ^ m i).prod := by
  unfold ordEval
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, zero_mul]

theorem ordEval_add {k : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f g : MvPolynomial (Fin k) R) (r : Fin k → A) :
    ordEval (f + g) r = ordEval f r + ordEval g r := by
  classical
  rw [ordEval_eq_sum (f + g) r (f.support ∪ g.support) MvPolynomial.support_add,
    ordEval_eq_sum f r (f.support ∪ g.support) Finset.subset_union_left,
    ordEval_eq_sum g r (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, map_add, add_mul]

theorem ordEval_zero {k : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r : Fin k → A) : ordEval (0 : MvPolynomial (Fin k) R) r = 0 := by
  simp [ordEval]

theorem ordEval_neg {k : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f : MvPolynomial (Fin k) R) (r : Fin k → A) : ordEval (-f) r = -ordEval f r := by
  unfold ordEval
  rw [MvPolynomial.support_neg, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_neg, map_neg, neg_mul]

theorem ordEval_sub {k : ℕ} {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (f g : MvPolynomial (Fin k) R) (r : Fin k → A) :
    ordEval (f - g) r = ordEval f r - ordEval g r := by
  rw [sub_eq_add_neg, ordEval_add, ordEval_neg, ← sub_eq_add_neg]

theorem ordEval_monomial {k : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (m : Fin k →₀ ℕ) (c : R) (r : Fin k → A) :
    ordEval (MvPolynomial.monomial m c) r =
      algebraMap R A c * (List.ofFn fun i => r i ^ m i).prod := by
  classical
  rw [ordEval_eq_sum _ r {m} MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem ordEval_sum {k : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin k) R) (r : Fin k → A) :
    ordEval (∑ i ∈ s, g i) r = ∑ i ∈ s, ordEval (g i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordEval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ordEval_add, ih]

theorem ofFn_two {A : Type*} [Monoid A] (r : Fin 2 → A) (m : Fin 2 →₀ ℕ) :
    (List.ofFn fun i => r i ^ m i).prod = r 0 ^ m 0 * r 1 ^ m 1 := by
  simp [List.ofFn_succ]

theorem ordEval_monomial_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (s : Fin 2 →₀ ℕ) (c : R) (f : MvPolynomial (Fin 2) R) (r : Fin 2 → A) :
    ordEval (MvPolynomial.monomial s c * f) r =
      algebraMap R A c * (r 0 ^ s 0 * ordEval f r * r 1 ^ s 1) := by
  classical
  have hsub : (MvPolynomial.monomial s c * f).support ⊆ f.support.image (s + ·) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hm
    split_ifs at hm with hle
    · rw [Finset.mem_image]
      refine ⟨m - s, ?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff]
        intro h0
        exact hm (by rw [h0, mul_zero])
      · exact add_tsub_cancel_of_le hle
    · exact absurd rfl hm
  rw [ordEval_eq_sum _ r _ hsub, Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
  unfold ordEval
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_monomial_mul, ofFn_two, ofFn_two, map_mul]
  simp only [Finsupp.coe_add, Pi.add_apply, pow_add]
  have hc := Algebra.commutes (R := R) (f.coeff m) (r 0 ^ s 0)
  have hp : r 1 ^ s 1 * r 1 ^ m 1 = r 1 ^ m 1 * r 1 ^ s 1 := pow_mul_comm _ _ _
  simp only [mul_assoc]
  rw [hp, ← mul_assoc (algebraMap R A (f.coeff m)) (r 0 ^ s 0), hc]
  simp only [mul_assoc]

theorem theorem_5_7 (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    ∃ I : Ideal (MvPolynomial (Fin 2) R),
      ∀ f, f ∈ I ↔ ∀ r : Fin 2 → A, ordEval f r = 0 := by
  classical
  refine ⟨{
    carrier := {f | ∀ r : Fin 2 → A, ordEval f r = 0}
    add_mem' := fun {f g} hf hg r => by rw [ordEval_add, hf r, hg r, add_zero]
    zero_mem' := fun r => ordEval_zero r
    smul_mem' := fun g f hf r => by
      rw [smul_eq_mul, MvPolynomial.as_sum g, Finset.sum_mul, ordEval_sum]
      apply Finset.sum_eq_zero
      intro s _
      rw [ordEval_monomial_mul, hf r, mul_zero, zero_mul, mul_zero] }, fun f => Iff.rfl⟩

theorem intro_example_arch (R : Type*) [CommRing R] [Nontrivial R] :
    let E₁₁ : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 0 1
    let E₁₂ : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
    let x : MvPolynomial (Fin 2) R := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) R := MvPolynomial.X 1
    (x - y) * (x + y) = x ^ 2 - y ^ 2 ∧
    ordEval (x ^ 2 - y ^ 2) ![E₁₁, E₁₂] = E₁₁ ∧
    ordEval (x - y) ![E₁₁, E₁₂] * ordEval (x + y) ![E₁₁, E₁₂] = E₁₁ + E₁₂ ∧
    E₁₁ ≠ E₁₁ + E₁₂ := by
  intro E₁₁ E₁₂ x y
  have hx : ∀ e : ℕ, x ^ e = MvPolynomial.monomial (Finsupp.single 0 e) 1 := by
    intro e; simp [x, MvPolynomial.X_pow_eq_monomial]
  have hy : ∀ e : ℕ, y ^ e = MvPolynomial.monomial (Finsupp.single 1 e) 1 := by
    intro e; simp [y, MvPolynomial.X_pow_eq_monomial]
  have ex : ∀ e : ℕ, ordEval (x ^ e) ![E₁₁, E₁₂] = E₁₁ ^ e := by
    intro e; rw [hx, ordEval_monomial, ofFn_two]; simp
  have ey : ∀ e : ℕ, ordEval (y ^ e) ![E₁₁, E₁₂] = E₁₂ ^ e := by
    intro e; rw [hy, ordEval_monomial, ofFn_two]; simp
  have e1 : ordEval x ![E₁₁, E₁₂] = E₁₁ := by simpa using ex 1
  have e2 : ordEval y ![E₁₁, E₁₂] = E₁₂ := by simpa using ey 1
  have m11 : E₁₁ * E₁₁ = E₁₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁, Matrix.mul_apply, Fin.sum_univ_two]
  have m12 : E₁₁ * E₁₂ = E₁₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁, E₁₂, Matrix.mul_apply, Fin.sum_univ_two]
  have m21 : E₁₂ * E₁₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁, E₁₂, Matrix.mul_apply, Fin.sum_univ_two]
  have m22 : E₁₂ * E₁₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₂, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · rw [ordEval_sub, ex, ey, pow_two, pow_two, m11, m22, sub_zero]
  · rw [ordEval_sub, ordEval_add, e1, e2, sub_mul, mul_add, mul_add, m11, m12, m21, m22]
    abel
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [E₁₁, E₁₂] at this

/-- The quotient map `DU_n(R) → DU_2(R) ≅ R[ε]` sending `t ↦ ε` (for `n ≥ 2`). -/
noncomputable def toDual (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    DU n R →ₐ[R] DualNumber R :=
  AdjoinRoot.liftAlgHom (X ^ n : R[X]) (Algebra.ofId R (DualNumber R)) DualNumber.eps
    (by
      rw [eval₂_X_pow]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [pow_add, pow_two, DualNumber.eps_mul_eps, mul_zero])

theorem toDual_root (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    toDual R n hn (AdjoinRoot.root (X ^ n)) = DualNumber.eps := by
  simp [toDual]

theorem root_pow_n (R : Type*) [CommRing R] (n : ℕ) :
    (AdjoinRoot.root (X ^ n : R[X])) ^ n = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

theorem dvd_root_of_epsDU (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (v : DU n R)
    (hv : epsDU R n hn v = 0) : ∃ c, v = AdjoinRoot.root (X ^ n) * c := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [epsDU_mk] at hv
  obtain ⟨q, hq⟩ : X ∣ p := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact hv
  exact ⟨AdjoinRoot.mk _ q, by rw [hq, map_mul, AdjoinRoot.mk_X]⟩

theorem epsDU_algebraMap (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (r : R) :
    epsDU R n hn (algebraMap R (DU n R) r) = r := by
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

theorem DU_surjective (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (f : R[X])
    (hsurj : Function.Surjective (fun r : R => f.eval r))
    (hunit : ∀ r : R, IsUnit (f.derivative.eval r)) :
    Function.Surjective (fun u : DU n R => aeval u f) := by
  intro w
  set θ : DU n R := AdjoinRoot.root (X ^ n) with hθ
  have key : ∀ j : ℕ, ∃ x : DU n R, ∃ c : DU n R, w - aeval x f = θ ^ (j + 1) * c := by
    intro j
    induction j with
    | zero =>
      obtain ⟨r, hr⟩ := hsurj (epsDU R n hn w)
      refine ⟨algebraMap R (DU n R) r, ?_⟩
      rw [zero_add, pow_one, hθ]
      apply dvd_root_of_epsDU R n hn
      simp only at hr
      rw [map_sub, epsDU_aeval, epsDU_algebraMap, hr, sub_self]
    | succ j ih =>
      obtain ⟨x, c, hc⟩ := ih
      have hU : IsUnit (aeval x (derivative f)) := by
        apply isUnit_of_epsDU R n hn
        rw [epsDU_aeval]
        exact hunit _
      obtain ⟨d, hd⟩ := hU.exists_right_inv
      set h : DU n R := θ ^ (j + 1) * c * d with hh
      obtain ⟨k, hk⟩ := binomExpansion (f.map (algebraMap R (DU n R))) x h
      rw [eval_map_algebraMap, eval_map_algebraMap, derivative_map,
        eval_map_algebraMap] at hk
      refine ⟨x + h, -(θ ^ j * c ^ 2 * d ^ 2 * k), ?_⟩
      rw [hk]
      have e1 : aeval x (derivative f) * h = θ ^ (j + 1) * c := by
        rw [hh]
        linear_combination (θ ^ (j + 1) * c) * hd
      linear_combination hc - e1
  obtain ⟨x, c, hc⟩ := key n
  refine ⟨x, ?_⟩
  simp only
  have : θ ^ (n + 1) = 0 := by rw [pow_succ, hθ, root_pow_n, zero_mul]
  rw [this, zero_mul, sub_eq_zero] at hc
  exact hc.symm

theorem proposition_4_3 (R : Type*) [CommRing R] (n : ℕ) (hn : 2 ≤ n) (f : R[X]) :
    Function.Bijective (fun u : DU n R => aeval u f) ↔
      Function.Bijective (fun r : R => f.eval r) ∧ ∀ r : R, IsUnit (f.derivative.eval r) := by
  have h1 : 1 ≤ n := by omega
  constructor
  · intro hb
    have hinj : Function.Injective (fun r : R => f.eval r) := by
      intro a c hac
      have := hb.1 (a₁ := algebraMap R (DU n R) a) (a₂ := algebraMap R (DU n R) c) (by
        simp only
        rw [aeval_algebraMap_apply_eq_algebraMap_eval,
          aeval_algebraMap_apply_eq_algebraMap_eval]
        exact congrArg _ hac)
      have := congrArg (epsDU R n h1) this
      rwa [epsDU_algebraMap, epsDU_algebraMap] at this
    have hs : Function.Surjective (fun r : R => f.eval r) := by
      intro b
      obtain ⟨u, hu⟩ := hb.2 (algebraMap R (DU n R) b)
      refine ⟨epsDU R n h1 u, ?_⟩
      simp only at hu ⊢
      rw [← epsDU_aeval, hu, epsDU_algebraMap]
    refine ⟨⟨hinj, hs⟩, fun r => ?_⟩
    obtain ⟨u, hu⟩ := hb.2 (algebraMap R (DU n R) (f.eval r) + AdjoinRoot.root (X ^ n))
    simp only at hu
    have hd := congrArg (toDual R n hn) hu
    rw [← aeval_algHom_apply, map_add, AlgHom.commutes, toDual_root, aeval_dual] at hd
    have hfst := congrArg TrivSqZeroExt.fst hd
    have hsnd := congrArg TrivSqZeroExt.snd hd
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      TrivSqZeroExt.algebraMap_eq_inl, DualNumber.fst_eps, DualNumber.snd_eps] at hfst hsnd
    have hr : (toDual R n hn u).fst = r := hinj hfst
    rw [hr] at hsnd
    exact IsUnit.of_mul_eq_one _ hsnd
  · rintro ⟨hb, hunit⟩
    exact ⟨DU_injective R n h1 f hb.1 hunit, DU_surjective R n h1 f hb.2 hunit⟩

theorem sq_dvd_of_root_deriv {R : Type*} [CommRing R] (h : R[X]) (r : R)
    (h0 : h.eval r = 0) (h1 : h.derivative.eval r = 0) : (X - C r) ^ 2 ∣ h := by
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 h0
  have hg : g.eval r = 0 := by
    simpa [derivative_mul] using h1
  obtain ⟨k, rfl⟩ := dvd_iff_isRoot.2 hg
  exact ⟨k, by ring⟩

theorem hermite_unique (F : Type*) [Field F] [Fintype F] (f g : F[X])
    (hf : f.degree < ((2 * Fintype.card F : ℕ) : WithBot ℕ))
    (hg : g.degree < ((2 * Fintype.card F : ℕ) : WithBot ℕ))
    (h0 : ∀ r, f.eval r = g.eval r) (h1 : ∀ r, f.derivative.eval r = g.derivative.eval r) :
    f = g := by
  have hd : (X ^ Fintype.card F - X : F[X]) ^ 2 ∣ f - g := by
    apply dvd_of_forall_X_sub_C_pow_dvd
    intro a
    apply sq_dvd_of_root_deriv
    · rw [eval_sub, h0, sub_self]
    · rw [derivative_sub, eval_sub, h1, sub_self]
  have hlt : (f - g).degree < ((X ^ Fintype.card F - X : F[X]) ^ 2).degree := by
    rw [nullPoly_degree]
    exact lt_of_le_of_lt (degree_sub_le f g) (max_lt hf hg)
  exact sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hd hlt)

/-- The Hermite data map `p ↦ (p(·), p'(·))` on polynomials of degree `< 2q`. -/
noncomputable def hermiteMap (F : Type*) [Field F] [Fintype F] :
    degreeLT F (2 * Fintype.card F) →ₗ[F] (F → F) × (F → F) where
  toFun p := (fun r => (p : F[X]).eval r, fun r => (derivative (p : F[X])).eval r)
  map_add' p q := by
    ext r <;> simp
  map_smul' c p := by
    ext r <;> simp

theorem hermiteMap_bijective (F : Type*) [Field F] [Fintype F] :
    Function.Bijective (hermiteMap F) := by
  have hinj : Function.Injective (hermiteMap F) := by
    intro p q hpq
    apply Subtype.ext
    apply hermite_unique F _ _ (mem_degreeLT.1 p.2) (mem_degreeLT.1 q.2)
    · intro r
      exact congrFun (congrArg Prod.fst hpq) r
    · intro r
      exact congrFun (congrArg Prod.snd hpq) r
  have : FiniteDimensional F (degreeLT F (2 * Fintype.card F)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv F (2 * Fintype.card F)).symm
  have hdim : Module.finrank F (degreeLT F (2 * Fintype.card F)) =
      Module.finrank F ((F → F) × (F → F)) := by
    rw [(degreeLTEquiv F (2 * Fintype.card F)).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    ring
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

theorem lemma_4_9 (F : Type*) [Field F] [Fintype F] :
    (∀ F₁ F₂ : F → F, ∃! f : F[X], f.degree < ((2 * Fintype.card F : ℕ) : WithBot ℕ) ∧
      (∀ r, f.eval r = F₁ r) ∧ ∀ r, f.derivative.eval r = F₂ r) ∧
    Nat.card {f : F[X] // f.degree < ((2 * Fintype.card F : ℕ) : WithBot ℕ) ∧
      Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0} =
      (Fintype.card F).factorial * (Fintype.card F - 1) ^ Fintype.card F := by
  classical
  have hb := hermiteMap_bijective F
  refine ⟨fun F₁ F₂ => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hb.2 (F₁, F₂)
    refine ⟨(p : F[X]), ⟨mem_degreeLT.1 p.2, fun r => ?_, fun r => ?_⟩, ?_⟩
    · exact congrFun (congrArg Prod.fst hp) r
    · exact congrFun (congrArg Prod.snd hp) r
    · rintro g ⟨hg, hg0, hg1⟩
      apply hermite_unique F _ _ hg (mem_degreeLT.1 p.2)
      · intro r
        rw [hg0]
        exact (congrFun (congrArg Prod.fst hp) r).symm
      · intro r
        rw [hg1]
        exact (congrFun (congrArg Prod.snd hp) r).symm
  · let e := Equiv.ofBijective _ hb
    let E : {f : F[X] // f.degree < ((2 * Fintype.card F : ℕ) : WithBot ℕ) ∧
        Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0} ≃
        {g : (F → F) × (F → F) // Function.Bijective g.1 ∧ ∀ a, g.2 a ≠ 0} :=
      { toFun := fun f => ⟨e ⟨f.1, mem_degreeLT.2 f.2.1⟩, f.2.2⟩
        invFun := fun g => ⟨(e.symm g.1 : F[X]), mem_degreeLT.1 (e.symm g.1).2, by
          have h := e.apply_symm_apply g.1
          refine ⟨?_, ?_⟩
          · have := g.2.1
            rw [← h] at this
            exact this
          · have := g.2.2
            rw [← h] at this
            exact this⟩
        left_inv := fun f => by
          apply Subtype.ext
          simp only [Equiv.symm_apply_apply]
        right_inv := fun g => by
          apply Subtype.ext
          simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
    rw [Nat.card_congr E]
    let E2 : {g : (F → F) × (F → F) // Function.Bijective g.1 ∧ ∀ a, g.2 a ≠ 0} ≃
        Equiv.Perm F × (F → {x : F // x ≠ 0}) :=
      { toFun := fun g => (Equiv.ofBijective _ g.2.1, fun a => ⟨g.1.2 a, g.2.2 a⟩)
        invFun := fun p => ⟨(p.1, fun a => (p.2 a).1), p.1.bijective, fun a => (p.2 a).2⟩
        left_inv := fun g => rfl
        right_inv := fun p => by
          ext <;> rfl }
    rw [Nat.card_congr E2, Nat.card_prod, Nat.card_fun]
    simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]

theorem eval_nullPoly_root (F : Type*) [Field F] [Fintype F] (a : F) :
    (X ^ Fintype.card F - X : F[X]).eval a = 0 := by
  rw [eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]

theorem crit_congr (F : Type*) [Field F] [Fintype F] (f g : F[X])
    (h : (X ^ Fintype.card F - X : F[X]) ^ 2 ∣ f - g) :
    (Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0) ↔
      (Function.Bijective (fun a : F => g.eval a) ∧ ∀ a : F, g.derivative.eval a ≠ 0) := by
  obtain ⟨k, hk⟩ := h
  have hf : f = g + (X ^ Fintype.card F - X : F[X]) ^ 2 * k := by rw [← hk]; ring
  have h0 : ∀ a, f.eval a = g.eval a := by
    intro a
    rw [hf, eval_add, eval_mul, eval_pow, eval_nullPoly_root]
    ring
  have h1 : ∀ a, f.derivative.eval a = g.derivative.eval a := by
    intro a
    rw [hf, derivative_add, derivative_mul, derivative_pow, eval_add, eval_add, eval_mul,
      eval_mul, eval_mul, eval_mul, eval_pow, eval_pow, eval_nullPoly_root]
    ring
  have hfun : (fun a : F => f.eval a) = fun a => g.eval a := funext h0
  rw [hfun]
  simp only [h1]

theorem natDegree_null2_mul (F : Type*) [Field F] [Fintype F] (s : F[X]) (hs : s ≠ 0) :
    ((X ^ Fintype.card F - X : F[X]) ^ 2 * s).natDegree = 2 * Fintype.card F + s.natDegree := by
  rw [(nullPoly_monic F 2).natDegree_mul' hs, nullPoly_natDegree]

theorem degree_lt_of_natDegree {F : Type*} [Field F] (p : F[X]) (m : ℕ) (h : p.natDegree < m) :
    p.degree < (m : WithBot ℕ) := by
  by_cases hp : p = 0
  · rw [hp, degree_zero]; exact WithBot.bot_lt_coe m
  · rw [degree_eq_natDegree hp]; exact_mod_cast h

theorem split_count (F : Type*) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {r : F[X] // r.degree < ((n * Fintype.card F : ℕ) : WithBot ℕ) ∧
      Function.Bijective (fun a : F => r.eval a) ∧ ∀ a : F, r.derivative.eval a ≠ 0} =
    Nat.card {f : F[X] // f.degree < ((2 * Fintype.card F : ℕ) : WithBot ℕ) ∧
      Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0} *
      Fintype.card F ^ ((n - 2) * Fintype.card F) := by
  classical
  set q := Fintype.card F with hq
  set N : F[X] := (X ^ q - X) ^ 2 with hN
  have hNm : N.Monic := nullPoly_monic F 2
  have hNd : N.degree = ((2 * q : ℕ) : WithBot ℕ) := nullPoly_degree F 2
  have hq1 : 0 < q := Fintype.card_pos
  have hdiv : ∀ r : F[X], N ∣ r - r %ₘ N := by
    intro r
    refine ⟨r /ₘ N, ?_⟩
    have := modByMonic_add_div r N
    linear_combination (-1 : F[X]) * this
  have hdeg_div : ∀ r : F[X], r.degree < ((n * q : ℕ) : WithBot ℕ) →
      (r /ₘ N).degree < (((n - 2) * q : ℕ) : WithBot ℕ) := by
    intro r hr
    by_cases hs : r /ₘ N = 0
    · rw [hs, degree_zero]; exact WithBot.bot_lt_coe _
    have hsum := modByMonic_add_div r N
    have hne : N * (r /ₘ N) ≠ 0 := mul_ne_zero hNm.ne_zero hs
    have hlt : (N * (r /ₘ N)).degree < ((n * q : ℕ) : WithBot ℕ) := by
      have : N * (r /ₘ N) = r - r %ₘ N := by linear_combination hsum
      rw [this]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hr ?_)
      refine lt_of_lt_of_le (degree_modByMonic_lt r hNm) ?_
      rw [hNd]
      exact_mod_cast Nat.mul_le_mul_right q hn
    rw [degree_eq_natDegree hne] at hlt
    have h2 := natDegree_null2_mul F (r /ₘ N) hs
    rw [← hq, ← hN] at h2
    have h3 : (N * (r /ₘ N)).natDegree < n * q := by exact_mod_cast hlt
    apply degree_lt_of_natDegree
    have : (n - 2) * q = n * q - 2 * q := by rw [Nat.sub_mul]
    omega
  have hdeg_add : ∀ h s : F[X], h.degree < ((2 * q : ℕ) : WithBot ℕ) →
      s.degree < (((n - 2) * q : ℕ) : WithBot ℕ) →
      (h + N * s).degree < ((n * q : ℕ) : WithBot ℕ) := by
    intro h s hh hs
    have hle : ((2 * q : ℕ) : WithBot ℕ) ≤ ((n * q : ℕ) : WithBot ℕ) := by
      exact_mod_cast Nat.mul_le_mul_right q hn
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_lt_of_le hh hle) ?_)
    by_cases hs0 : s = 0
    · rw [hs0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    have h2 := natDegree_null2_mul F s hs0
    rw [← hq, ← hN] at h2
    have hsn : s.natDegree < (n - 2) * q := by
      rw [degree_eq_natDegree hs0] at hs; exact_mod_cast hs
    apply degree_lt_of_natDegree
    have : (n - 2) * q = n * q - 2 * q := by rw [Nat.sub_mul]
    have : 2 * q ≤ n * q := Nat.mul_le_mul_right q hn
    omega
  have hmod_add : ∀ h s : F[X], h.degree < ((2 * q : ℕ) : WithBot ℕ) →
      (h + N * s) /ₘ N = s ∧ (h + N * s) %ₘ N = h := by
    intro h s hh
    exact div_modByMonic_unique s h hNm ⟨rfl, by rw [hNd]; exact hh⟩
  let E : {r : F[X] // r.degree < ((n * q : ℕ) : WithBot ℕ) ∧
      Function.Bijective (fun a : F => r.eval a) ∧ ∀ a : F, r.derivative.eval a ≠ 0} ≃
      {f : F[X] // f.degree < ((2 * q : ℕ) : WithBot ℕ) ∧
        Function.Bijective (fun a : F => f.eval a) ∧ ∀ a : F, f.derivative.eval a ≠ 0} ×
      degreeLT F ((n - 2) * q) :=
    { toFun := fun r => (⟨r.1 %ₘ N, by rw [← hNd]; exact degree_modByMonic_lt _ hNm,
          (crit_congr F r.1 (r.1 %ₘ N) (hdiv r.1)).1 r.2.2⟩,
        ⟨r.1 /ₘ N, mem_degreeLT.2 (hdeg_div r.1 r.2.1)⟩)
      invFun := fun p => ⟨p.1.1 + N * p.2.1, hdeg_add _ _ p.1.2.1 (mem_degreeLT.1 p.2.2),
        (crit_congr F (p.1.1 + N * p.2.1) p.1.1 ⟨p.2.1, by ring⟩).2 p.1.2.2⟩
      left_inv := fun r => by
        apply Subtype.ext
        simp only
        rw [modByMonic_add_div]
      right_inv := fun p => by
        obtain ⟨h1, h2⟩ := hmod_add p.1.1 p.2.1 p.1.2.1
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact h2
        · exact h1 }
  rw [Nat.card_congr E, Nat.card_prod]
  congr 1
  rw [Nat.card_congr (degreeLTEquiv F ((n - 2) * q)).toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem theorem_4_10 (F : Type*) [Field F] [Fintype F] (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {G : Ut n F → Matrix (Fin n) (Fin n) F //
        ∃ f : F[X], IsPermOn (Ut n F) f ∧ scalarFn n f = G} =
      (Fintype.card F).factorial * (Fintype.card F - 1) ^ Fintype.card F *
        Fintype.card F ^ ((n - 2) * Fintype.card F) := by
  classical
  rw [← (lemma_4_9 F).2, ← split_count F n hn]
  set q := Fintype.card F with hq
  set N : F[X] := (X ^ q - X) ^ n with hN
  have hNm : N.Monic := nullPoly_monic F n
  have hNd : N.degree = ((n * q : ℕ) : WithBot ℕ) := nullPoly_degree F n
  have hN2 : (X ^ q - X : F[X]) ^ 2 ∣ N := pow_dvd_pow _ hn
  let φ : {r : F[X] // r.degree < ((n * q : ℕ) : WithBot ℕ) ∧
      Function.Bijective (fun a : F => r.eval a) ∧ ∀ a : F, r.derivative.eval a ≠ 0} →
      {G : Ut n F → Matrix (Fin n) (Fin n) F //
        ∃ f : F[X], IsPermOn (Ut n F) f ∧ scalarFn n f = G} :=
    fun r => ⟨scalarFn n r.1, r.1, ((theorem_4_5 F n hn r.1).1).2 r.2.2, rfl⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro r s hrs
      have h := congrArg Subtype.val hrs
      simp only [φ] at h
      rw [scalarFn_eq_iff] at h
      apply Subtype.ext
      apply sub_eq_zero.1
      apply eq_zero_of_dvd_of_degree_lt h
      rw [nullPoly_degree]
      exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt r.2.1 s.2.1)
    · rintro ⟨G, f, hf, rfl⟩
      have hd : N ∣ f - f %ₘ N := ⟨f /ₘ N, by
        have := modByMonic_add_div f N
        linear_combination (-1 : F[X]) * this⟩
      refine ⟨⟨f %ₘ N, by rw [← hNd]; exact degree_modByMonic_lt _ hNm,
        (crit_congr F f (f %ₘ N) (hN2.trans hd)).1 (((theorem_4_5 F n hn f).1).1 hf)⟩, ?_⟩
      apply Subtype.ext
      exact modByMonic_rel F n f
  exact (Nat.card_congr (Equiv.ofBijective φ hφ)).symm

/-! Tests: non-vacuity, negative tests and small instances matching `examples/nums.out`. -/

theorem test_crit_x3_add_x :
    Function.Bijective (fun a : ZMod 3 => (X ^ 3 + X : (ZMod 3)[X]).eval a) ∧
      ∀ a : ZMod 3, (X ^ 3 + X : (ZMod 3)[X]).derivative.eval a ≠ 0 := by
  have h1 : (fun a : ZMod 3 => (X ^ 3 + X : (ZMod 3)[X]).eval a) = fun a => a ^ 3 + a := by
    funext a; simp
  have h2 : ∀ a : ZMod 3, (X ^ 3 + X : (ZMod 3)[X]).derivative.eval a = 3 * a ^ 2 + 1 := by
    intro a
    simp only [derivative_add, derivative_X_pow, derivative_X, eval_add, eval_mul, eval_pow,
      eval_X, eval_C, eval_one]
    norm_num
  rw [h1]
  refine ⟨by decide, fun a => ?_⟩
  rw [h2]
  revert a
  decide

/-- Non-vacuity of Theorem 4.5: `x^3 + x` permutes `Ut_2(F_3)` (Example 4.7). -/
theorem test_perm_x3_add_x : IsPermOn (Ut 2 (ZMod 3)) (X ^ 3 + X : (ZMod 3)[X]) :=
  ((theorem_4_5 (ZMod 3) 2 le_rfl _).1).2 test_crit_x3_add_x

/-- Negative test: `x^3` permutes `F_3` but its derivative vanishes, so it does not
permute `Ut_2(F_3)`. -/
theorem test_not_perm_x3 : ¬ IsPermOn (Ut 2 (ZMod 3)) (X ^ 3 : (ZMod 3)[X]) := by
  intro h
  have := (((theorem_4_5 (ZMod 3) 2 le_rfl _).1).1 h).2 0
  apply this
  simp

/-- Negative test: `x^2` is not a permutation of `F_3`, so not of `Ut_2(F_3)` either. -/
theorem test_not_perm_x2 : ¬ IsPermOn (Ut 2 (ZMod 3)) (X ^ 2 : (ZMod 3)[X]) := by
  intro h
  have := ((((theorem_4_5 (ZMod 3) 2 le_rfl _).1).1 h).1).1
  have h12 : (fun a : ZMod 3 => (X ^ 2 : (ZMod 3)[X]).eval a) 1 =
      (fun a : ZMod 3 => (X ^ 2 : (ZMod 3)[X]).eval a) 2 := by
    simp only [eval_pow, eval_X]
    decide
  exact absurd (this h12) (by decide)

/-- Theorem 4.10 at `q = 2`, `n = 2`: two permutation functions (nums.out: 2). -/
theorem test_count_2_2 :
    Nat.card {G : Ut 2 (ZMod 2) → Matrix (Fin 2) (Fin 2) (ZMod 2) //
        ∃ f : (ZMod 2)[X], IsPermOn (Ut 2 (ZMod 2)) f ∧ scalarFn 2 f = G} = 2 := by
  rw [theorem_4_10 (ZMod 2) 2 le_rfl, ZMod.card]
  rfl

/-- Theorem 4.10 at `q = 3`, `n = 2`: 48 (nums.out: 48). -/
theorem test_count_3_2 :
    Nat.card {G : Ut 2 (ZMod 3) → Matrix (Fin 2) (Fin 2) (ZMod 3) //
        ∃ f : (ZMod 3)[X], IsPermOn (Ut 2 (ZMod 3)) f ∧ scalarFn 2 f = G} = 48 := by
  rw [theorem_4_10 (ZMod 3) 2 le_rfl, ZMod.card]
  rfl

/-- Theorem 4.10 at `q = 2`, `n = 3`: 8 (nums.out: 8); a wrong value is rejected. -/
theorem test_count_2_3 :
    Nat.card {G : Ut 3 (ZMod 2) → Matrix (Fin 3) (Fin 3) (ZMod 2) //
        ∃ f : (ZMod 2)[X], IsPermOn (Ut 3 (ZMod 2)) f ∧ scalarFn 3 f = G} = 8 ∧
    Nat.card {G : Ut 3 (ZMod 2) → Matrix (Fin 3) (Fin 3) (ZMod 2) //
        ∃ f : (ZMod 2)[X], IsPermOn (Ut 3 (ZMod 2)) f ∧ scalarFn 3 f = G} ≠ 9 := by
  rw [theorem_4_10 (ZMod 2) 3 (by norm_num), ZMod.card]
  exact ⟨rfl, by decide⟩

end AlMaktryGunay2026

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open AlMaktryGunay2026 in
theorem solution (R : Type*) [CommRing R] [Nontrivial R] :
    let E₁₁ : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 0 1
    let E₁₂ : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
    let x : MvPolynomial (Fin 2) R := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) R := MvPolynomial.X 1
    (x - y) * (x + y) = x ^ 2 - y ^ 2 ∧
    ordEval (x ^ 2 - y ^ 2) ![E₁₁, E₁₂] = E₁₁ ∧
    ordEval (x - y) ![E₁₁, E₁₂] * ordEval (x + y) ![E₁₁, E₁₂] = E₁₁ + E₁₂ ∧
    E₁₁ ≠ E₁₁ + E₁₂ := by
  apply AlMaktryGunay2026.intro_example_arch <;> assumption
