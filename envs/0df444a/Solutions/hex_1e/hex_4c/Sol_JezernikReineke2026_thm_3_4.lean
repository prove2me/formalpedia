-- Prove2me | solution 1 for JezernikReineke2026.thm_3_4
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-17T06:48:17.377942+00:00
-- url     : https://prove2.me/submissions/f99215f7-c844-478d-ad62-757497299f55

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open JezernikReineke2026 Module Finset

section
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

instance jr_finite_sub (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Finite V] :
    Finite (Submodule K V) :=
  Finite.of_injective (fun U => (U : Set V)) SetLike.coe_injective

lemma jr_two_le : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
  exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)

/-- Number of `d`-dimensional subspaces, via linearly independent tuples. -/
lemma jr_card_sub (V : Type*) [AddCommGroup V] [Module F V] [Finite V] (d : ℕ)
    (hd : d ≤ finrank F V) :
    Nat.card {U : Submodule F V // finrank F U = d} *
        ∏ i : Fin d, (Fintype.card F ^ d - Fintype.card F ^ i.val) =
      ∏ i : Fin d, (Fintype.card F ^ finrank F V - Fintype.card F ^ i.val) := by
  classical
  have : Fintype (Submodule F V) := Fintype.ofFinite _
  have e : {s : Fin d → V // LinearIndependent F s} ≃
      Σ U : {U : Submodule F V // finrank F U = d}, {t : Fin d → U.1 // LinearIndependent F t} :=
    { toFun := fun s =>
        ⟨⟨Submodule.span F (Set.range s.1), by
            rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩,
          ⟨fun i => ⟨s.1 i, Submodule.subset_span ⟨i, rfl⟩⟩,
            LinearIndependent.of_comp (Submodule.subtype _) s.2⟩⟩
      invFun := fun p => ⟨fun i => (p.2.1 i : V),
        p.2.2.map' p.1.1.subtype (Submodule.ker_subtype _)⟩
      left_inv := fun s => rfl
      right_inv := by
        rintro ⟨⟨U, hU⟩, ⟨t, ht⟩⟩
        have hsp : Submodule.span F (Set.range fun i => (t i : V)) = U := by
          have h1 : LinearIndependent F (fun i => (t i : V)) :=
            ht.map' U.subtype (Submodule.ker_subtype _)
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact (t i).2
          · rw [finrank_span_eq_card h1, Fintype.card_fin, hU]
        have aux : ∀ (U' : Submodule F V) (h' : finrank F U' = d) (t' : Fin d → U')
            (ht' : LinearIndependent F t'), U' = U → (∀ i, (t' i : V) = (t i : V)) →
            (⟨⟨U', h'⟩, ⟨t', ht'⟩⟩ : Σ U : {U : Submodule F V // finrank F U = d},
              {t : Fin d → U.1 // LinearIndependent F t}) = ⟨⟨U, hU⟩, ⟨t, ht⟩⟩ := by
          intro U' h' t' ht' hUU htt
          subst hUU
          have : t' = t := funext fun i => Subtype.ext (htt i)
          subst this
          rfl
        exact aux _ _ _ _ hsp (fun _ => rfl) }
  have h := Nat.card_congr e
  rw [card_linearIndependent hd, Nat.card_sigma] at h
  have h2 : ∀ U : {U : Submodule F V // finrank F U = d},
      Nat.card {t : Fin d → U.1 // LinearIndependent F t} =
        ∏ i : Fin d, (Fintype.card F ^ d - Fintype.card F ^ i.val) := by
    intro U
    have := card_linearIndependent (K := F) (V := U.1) (k := d) (le_of_eq U.2.symm)
    rw [U.2] at this
    exact this
  simp only [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card]
  exact h.symm

noncomputable def jrA (q : ℝ) (m j : ℕ) : ℝ := ∏ i ∈ range j, (1 - q ^ i / q ^ m)

noncomputable def jrP (q : ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, (1 - (q ^ (i + 1))⁻¹)⁻¹

lemma jr_card_sub_real (V : Type*) [AddCommGroup V] [Module F V] [Finite V] (m j : ℕ)
    (hm : finrank F V = m) (hj : j ≤ m) :
    (Nat.card {U : Submodule F V // finrank F U = j} : ℝ) =
      (Fintype.card F : ℝ) ^ (j * (m - j)) * jrA (Fintype.card F) m j * jrP (Fintype.card F) j := by
  have hq := jr_two_le F
  have h := jr_card_sub F V j (hm ▸ hj)
  rw [hm] at h
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hcast : ∀ a : ℕ, j ≤ a →
      ((∏ i : Fin j, (Fintype.card F ^ a - Fintype.card F ^ i.val) : ℕ) : ℝ)
        = ∏ i ∈ range j, ((Fintype.card F : ℝ) ^ a - (Fintype.card F : ℝ) ^ i) := by
    intro a ha
    rw [Fin.prod_univ_eq_prod_range (fun i => Fintype.card F ^ a - Fintype.card F ^ i) j,
      Nat.cast_prod]
    refine prod_congr rfl fun i hi => ?_
    have : i ≤ a := le_of_lt (lt_of_lt_of_le (mem_range.mp hi) ha)
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) this)]
    push_cast; ring
  have hR := congrArg (fun x : ℕ => (x : ℝ)) h
  simp only [Nat.cast_mul] at hR
  rw [hcast j le_rfl, hcast m hj] at hR
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq0 : 0 < q := by linarith
  have hlt : ∀ i ∈ range j, q ^ i / q ^ j < 1 := by
    intro i hi
    rw [div_lt_one (pow_pos hq0 _)]
    exact pow_lt_pow_right₀ (by linarith) (mem_range.mp hi)
  have hden : (∏ i ∈ range j, (q ^ j - q ^ i)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    have : q ^ i < q ^ j := pow_lt_pow_right₀ (by linarith) (mem_range.mp hi)
    exact sub_ne_zero.mpr this.ne'
  have hP : jrP q j = ∏ i ∈ range j, (1 - q ^ i / q ^ j)⁻¹ := by
    unfold jrP
    rw [← prod_range_reflect (fun i => (1 - q ^ i / q ^ j)⁻¹) j]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have : q ^ j = q ^ (j - 1 - i) * q ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    have h0 : q ^ (j - 1 - i) ≠ 0 := (pow_pos hq0 _).ne'
    rw [this, div_mul_cancel_left₀ h0]
  have key : (∏ i ∈ range j, (q ^ m - q ^ i)) =
      (q ^ (j * (m - j)) * jrA q m j * jrP q j) * ∏ i ∈ range j, (q ^ j - q ^ i) := by
    have hpow : q ^ (j * (m - j)) = ∏ i ∈ range j, q ^ (m - j) := by
      rw [prod_const, card_range, ← pow_mul, Nat.mul_comm]
    rw [hP, hpow]
    unfold jrA
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h1 : 1 - q ^ i / q ^ j ≠ 0 := by
      have := hlt i hi
      exact sub_ne_zero.mpr this.ne'
    have h2 : q ^ m = q ^ (m - j) * q ^ j := by
      rw [← pow_add]; congr 1; omega
    have hj0 : q ^ j ≠ 0 := (pow_pos hq0 _).ne'
    have hm0 : q ^ (m - j) ≠ 0 := (pow_pos hq0 _).ne'
    have h3 : q ^ j - q ^ i = q ^ j * (1 - q ^ i / q ^ j) := by
      field_simp
    rw [h3, h2]
    generalize hx : 1 - q ^ i / q ^ j = x at h1 ⊢
    field_simp
  rw [key] at hR
  exact mul_right_cancel₀ hden hR

lemma jr_card_mat (n : ℕ) (U W : Submodule F (Fin n → F)) :
    Nat.card {M : Matrix (Fin n) (Fin n) F // U.map (Matrix.toLin' M) ≤ W} *
        Fintype.card F ^ (finrank F U * (n - finrank F W)) =
      Fintype.card F ^ (n * n) := by
  classical
  let φ : Matrix (Fin n) (Fin n) F →ₗ[F] (U →ₗ[F] ((Fin n → F) ⧸ W)) :=
    { toFun := fun M => W.mkQ ∘ₗ Matrix.toLin' M ∘ₗ U.subtype
      map_add' := fun a b => by
        ext x
        simp
      map_smul' := fun c a => by
        ext x
        simp }
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨h, hh⟩ := Module.projective_lifting_property W.mkQ g (Submodule.mkQ_surjective W)
    obtain ⟨f, hf⟩ := LinearMap.exists_extend h
    refine ⟨LinearMap.toMatrix' f, ?_⟩
    change W.mkQ ∘ₗ Matrix.toLin' (LinearMap.toMatrix' f) ∘ₗ U.subtype = g
    rw [Matrix.toLin'_toMatrix', hf, hh]
  have e : {M : Matrix (Fin n) (Fin n) F // U.map (Matrix.toLin' M) ≤ W} ≃ LinearMap.ker φ := by
    refine Equiv.subtypeEquivRight fun M => ?_
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      change W.mkQ (Matrix.toLin' M x.1) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h (Submodule.mem_map_of_mem x.2)
    · intro h
      rintro _ ⟨x, hx, rfl⟩
      have := LinearMap.congr_fun h ⟨x, hx⟩
      change W.mkQ (Matrix.toLin' M x) = 0 at this
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  have hr : finrank F (LinearMap.range φ) = finrank F U * (n - finrank F W) := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap,
      Submodule.finrank_quotient, finrank_fin_fun]
  have htot := LinearMap.finrank_range_add_finrank_ker φ
  rw [hr, Module.finrank_matrix, finrank_self, mul_one, Fintype.card_fin] at htot
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    ← pow_add, Nat.add_comm, htot]

lemma jr_card_pairs (n d e : ℕ) (hde : d ≤ e) (hen : e ≤ n) :
    (Nat.card {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        finrank F p.1 = d ∧ finrank F p.2 = e ∧ p.1 ≤ p.2} : ℝ) =
      ((Fintype.card F : ℝ) ^ (e * (n - e)) * jrA (Fintype.card F) n e * jrP (Fintype.card F) e) *
      ((Fintype.card F : ℝ) ^ (d * (e - d)) * jrA (Fintype.card F) e d * jrP (Fintype.card F) d) := by
  classical
  have : Fintype (Submodule F (Fin n → F)) := Fintype.ofFinite _
  have eq1 : {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
        finrank F p.1 = d ∧ finrank F p.2 = e ∧ p.1 ≤ p.2} ≃
      Σ W : {W : Submodule F (Fin n → F) // finrank F W = e},
        {U : Submodule F W.1 // finrank F U = d} :=
    { toFun := fun p => ⟨⟨p.1.2, p.2.2.1⟩, ⟨p.1.1.comap p.1.2.subtype, by
          rw [(Submodule.comapSubtypeEquivOfLe p.2.2.2).finrank_eq]; exact p.2.1⟩⟩
      invFun := fun s => ⟨(s.2.1.map s.1.1.subtype, s.1.1),
          by rw [Submodule.finrank_map_subtype_eq]; exact s.2.2, s.1.2,
          Submodule.map_subtype_le _ _⟩
      left_inv := by
        rintro ⟨⟨U, W⟩, h1, h2, h3⟩
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        change (U.comap W.subtype).map W.subtype = U
        rw [Submodule.map_comap_subtype]
        exact inf_eq_right.mpr h3
      right_inv := by
        rintro ⟨⟨W, hW⟩, ⟨U, hU⟩⟩
        have : (U.map W.subtype).comap W.subtype = U :=
          Submodule.comap_map_eq_of_injective (Submodule.injective_subtype W) U
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        exact this }
  rw [Nat.card_congr eq1, Nat.card_sigma, Nat.cast_sum]
  have h2 : ∀ W : {W : Submodule F (Fin n → F) // finrank F W = e},
      (Nat.card {U : Submodule F W.1 // finrank F U = d} : ℝ) =
      (Fintype.card F : ℝ) ^ (d * (e - d)) * jrA (Fintype.card F) e d * jrP (Fintype.card F) d :=
    fun W => jr_card_sub_real F W.1 e d W.2 hde
  simp only [h2, sum_const, card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card,
    jr_card_sub_real F (Fin n → F) n e (finrank_fin_fun F) hen]

lemma jr_mean (k n d e : ℕ) (hde : d ≤ e) (hen : e ≤ n) :
    mean F k n (fun T => (numSubreps F T d e : ℝ)) =
      (Fintype.card F : ℝ) ^ (Eform k n d e) *
        (jrA (Fintype.card F) n e * jrA (Fintype.card F) e d) *
        (jrP (Fintype.card F) e * jrP (Fintype.card F) d) := by
  classical
  have : Fintype (Submodule F (Fin n → F)) := Fintype.ofFinite _
  have hq := jr_two_le F
  have hq0 : (0 : ℝ) < Fintype.card F := by linarith
  set P := (univ : Finset (Submodule F (Fin n → F) × Submodule F (Fin n → F))).filter
    (fun p => finrank F p.1 = d ∧ finrank F p.2 = e ∧ p.1 ≤ p.2) with hPdef
  have hPcard : (P.card : ℝ) =
      ((Fintype.card F : ℝ) ^ (e * (n - e)) * jrA (Fintype.card F) n e * jrP (Fintype.card F) e) *
      ((Fintype.card F : ℝ) ^ (d * (e - d)) * jrA (Fintype.card F) e d * jrP (Fintype.card F) d) := by
    rw [← jr_card_pairs F n d e hde hen, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnum : ∀ T : Fin k → Matrix (Fin n) (Fin n) F,
      (numSubreps F T d e : ℝ) =
        ∑ p ∈ P, if (∀ i, p.1.map (Matrix.toLin' (T i)) ≤ p.2) then (1 : ℝ) else 0 := by
    intro T
    rw [sum_boole, hPdef, filter_filter]
    unfold numSubreps IsSubrep
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 2
    apply filter_congr
    intro p _
    constructor
    · rintro ⟨a, b, c, d'⟩; exact ⟨⟨a, b, c⟩, d'⟩
    · rintro ⟨⟨a, b, c⟩, d'⟩; exact ⟨a, b, c, d'⟩
  have hcount : ∀ p ∈ P,
      (∑ T : Fin k → Matrix (Fin n) (Fin n) F,
        if (∀ i, p.1.map (Matrix.toLin' (T i)) ≤ p.2) then (1 : ℝ) else 0) =
      (Fintype.card (Fin k → Matrix (Fin n) (Fin n) F) : ℝ) /
        (Fintype.card F : ℝ) ^ (k * d * (n - e)) := by
    intro p hp
    rw [hPdef, mem_filter] at hp
    obtain ⟨_, h1, h2, _⟩ := hp
    rw [sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypePiEquivPi
        (p := fun _ : Fin k => fun M : Matrix (Fin n) (Fin n) F => p.1.map (Matrix.toLin' M) ≤ p.2)),
      Nat.card_pi, prod_const, card_univ, Fintype.card_fin]
    have hm := jr_card_mat F n p.1 p.2
    rw [h1, h2] at hm
    have hall : Fintype.card (Fin k → Matrix (Fin n) (Fin n) F) =
        (Fintype.card F ^ (n * n)) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
        Nat.card_eq_fintype_card, Module.finrank_matrix, finrank_self, mul_one, Fintype.card_fin]
    rw [eq_div_iff (pow_ne_zero _ hq0.ne'), hall]
    have hk : k * d * (n - e) = (d * (n - e)) * k := by ring
    rw [hk, pow_mul]
    have := congrArg (fun x : ℕ => ((x ^ k : ℕ) : ℝ)) hm
    simp only [mul_pow, Nat.cast_mul, Nat.cast_pow] at this ⊢
    exact this
  have hE : (Fintype.card F : ℝ) ^ (Eform k n d e) =
      (Fintype.card F : ℝ) ^ (e * (n - e)) * (Fintype.card F : ℝ) ^ (d * (e - d)) /
        (Fintype.card F : ℝ) ^ (k * d * (n - e)) := by
    have : Eform k n d e =
        ((e * (n - e) + d * (e - d) : ℕ) : ℝ) - ((k * d * (n - e) : ℕ) : ℝ) := by
      unfold Eform
      push_cast [Nat.cast_sub hde, Nat.cast_sub hen]
      ring
    rw [this, Real.rpow_sub hq0, Real.rpow_natCast, Real.rpow_natCast, pow_add]
  have hN : (Fintype.card (Fin k → Matrix (Fin n) (Fin n) F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold mean
  simp only [hnum]
  rw [sum_comm, sum_congr rfl hcount, sum_const, nsmul_eq_mul, hPcard, hE]
  field_simp

lemma jr_A_le_one (q : ℝ) (hq : 2 ≤ q) (m j : ℕ) (hj : j ≤ m) :
    0 ≤ jrA q m j ∧ jrA q m j ≤ 1 := by
  have h : ∀ i ∈ range j, 0 ≤ 1 - q ^ i / q ^ m ∧ 1 - q ^ i / q ^ m ≤ 1 := by
    intro i hi
    have hi' := mem_range.mp hi
    have h1 : q ^ i / q ^ m ≤ 1 := by
      rw [div_le_one (pow_pos (by linarith) _)]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : 0 ≤ q ^ i / q ^ m := div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    constructor <;> linarith
  exact ⟨prod_nonneg fun i hi => (h i hi).1, prod_le_one (fun i hi => (h i hi).1) fun i hi => (h i hi).2⟩

lemma jr_A_ge (q : ℝ) (hq : 2 ≤ q) (m j : ℕ) (hj : j ≤ m) :
    1 - q ^ j / q ^ m ≤ jrA q m j := by
  induction j with
  | zero =>
      have : (0:ℝ) ≤ q ^ 0 / q ^ m := div_nonneg (by norm_num) (pow_nonneg (by linarith) _)
      simp only [jrA, range_zero, prod_empty]
      linarith
  | succ j ih =>
      have ih' := ih (by omega)
      have hx1 : q ^ j / q ^ m ≤ 1 := by
        rw [div_le_one (pow_pos (by linarith) _)]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      have hx0 : 0 ≤ q ^ j / q ^ m := div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      have hstep : q ^ (j + 1) / q ^ m = q * (q ^ j / q ^ m) := by rw [pow_succ]; ring
      have hsucc : jrA q m (j + 1) = jrA q m j * (1 - q ^ j / q ^ m) := by
        unfold jrA; rw [prod_range_succ]
      have h1 : (1 - q ^ j / q ^ m) * (1 - q ^ j / q ^ m) ≤ jrA q m j * (1 - q ^ j / q ^ m) :=
        mul_le_mul_of_nonneg_right ih' (by linarith)
      rw [hsucc, hstep]
      nlinarith [mul_le_mul_of_nonneg_right hq hx0, sq_nonneg (q ^ j / q ^ m)]

lemma jr_factor (q : ℝ) (hq : 2 ≤ q) (i : ℕ) :
    0 ≤ (q ^ (i + 1))⁻¹ ∧ (q ^ (i + 1))⁻¹ ≤ 1 / 2 := by
  have h2 : (2:ℝ) ≤ q ^ (i + 1) := le_trans hq (le_self_pow₀ (by linarith) (by omega))
  refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) h2

lemma jr_P_one_le (q : ℝ) (hq : 2 ≤ q) (i : ℕ) : 1 ≤ (1 - (q ^ (i + 1))⁻¹)⁻¹ := by
  obtain ⟨h0, h1⟩ := jr_factor q hq i
  exact (one_le_inv₀ (by linarith)).mpr (by linarith)

lemma jr_P_mono (q : ℝ) (hq : 2 ≤ q) : Monotone (jrP q) := by
  refine monotone_nat_of_le_succ fun j => ?_
  unfold jrP
  rw [prod_range_succ]
  exact le_mul_of_one_le_right
    (prod_nonneg fun i _ => le_trans zero_le_one (jr_P_one_le q hq i)) (jr_P_one_le q hq j)

lemma jr_P_nonneg (q : ℝ) (hq : 2 ≤ q) (j : ℕ) : 0 ≤ jrP q j :=
  prod_nonneg fun i _ => le_trans zero_le_one (jr_P_one_le q hq i)

lemma jr_P_bdd (q : ℝ) (hq : 2 ≤ q) : BddAbove (Set.range (jrP q)) := by
  have key : ∀ j, jrP q j ≤ Real.exp (2 * (1 - (q ^ j)⁻¹)) := by
    intro j
    induction j with
    | zero => simp [jrP]
    | succ j ih =>
        obtain ⟨h0, h1⟩ := jr_factor q hq j
        have hf : (1 - (q ^ (j + 1))⁻¹)⁻¹ ≤ Real.exp (2 * (q ^ (j + 1))⁻¹) := by
          refine le_trans ?_ (Real.add_one_le_exp _)
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          nlinarith
        have hs : jrP q (j + 1) = jrP q j * (1 - (q ^ (j + 1))⁻¹)⁻¹ := by
          unfold jrP; rw [prod_range_succ]
        rw [hs]
        refine le_trans (mul_le_mul ih hf (le_trans zero_le_one (jr_P_one_le q hq j))
          (Real.exp_pos _).le) ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        have h2 : 2 * (q ^ (j + 1))⁻¹ ≤ (q ^ j)⁻¹ := by
          have hp : (0:ℝ) ≤ (q ^ j)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
          have : (q ^ (j + 1))⁻¹ = (q ^ j)⁻¹ * q⁻¹ := by rw [pow_succ, mul_inv]
          have hqi : q⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hq
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_left hqi hp]
        linarith
  refine ⟨Real.exp 2, ?_⟩
  rintro _ ⟨j, rfl⟩
  refine le_trans (key j) (Real.exp_le_exp.mpr ?_)
  have : (0:ℝ) ≤ (q ^ j)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  linarith

lemma jr_Cq_eq (q : ℝ) : Cq q = ⨆ N, jrP q N := by
  unfold Cq jrP
  refine iSup_congr fun N => prod_congr rfl fun i _ => ?_
  rw [zpow_neg]
  norm_cast

end

lemma jr_l31 (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    (∀ n d e : ℕ, d ≤ e → e ≤ n →
      mean F k n (fun T => (numSubreps F T d e : ℝ)) ≤
        Cq (Fintype.card F) ^ 2 * (Fintype.card F : ℝ) ^ (Eform k n d e)) ∧
    ∀ δ > 0, ∃ N : ℕ, ∀ n d e : ℕ, d ≤ e → e ≤ n → N ≤ d → N ≤ e - d → N ≤ n - e →
      (1 - δ) * (Cq (Fintype.card F) ^ 2 * (Fintype.card F : ℝ) ^ (Eform k n d e)) ≤
        mean F k n (fun T => (numSubreps F T d e : ℝ)) := by
  have hq := jr_two_le F
  have hC := jr_Cq_eq (Fintype.card F : ℝ)
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq0 : 0 < q := by linarith
  have hbdd := jr_P_bdd q hq
  have hPle : ∀ j, jrP q j ≤ Cq q := fun j => hC ▸ le_ciSup hbdd j
  have hC1 : 1 ≤ Cq q := by
    have := hPle 0
    simpa [jrP] using this
  have hC0 : 0 ≤ Cq q := by linarith
  constructor
  · intro n d e hde hen
    rw [jr_mean F k n d e hde hen, ← hqdef]
    have hE : 0 ≤ q ^ (Eform k n d e) := Real.rpow_nonneg hq0.le _
    have a1 := jr_A_le_one q hq n e hen
    have a2 := jr_A_le_one q hq e d hde
    have hA : jrA q n e * jrA q e d ≤ 1 := mul_le_one₀ a1.2 a2.1 a2.2
    have hA0 : 0 ≤ jrA q n e * jrA q e d := mul_nonneg a1.1 a2.1
    have hPP : jrP q e * jrP q d ≤ Cq q ^ 2 := by
      rw [sq]; exact mul_le_mul (hPle e) (hPle d) (jr_P_nonneg q hq d) hC0
    have hPP0 : 0 ≤ jrP q e * jrP q d := mul_nonneg (jr_P_nonneg q hq e) (jr_P_nonneg q hq d)
    calc q ^ (Eform k n d e) * (jrA q n e * jrA q e d) * (jrP q e * jrP q d)
        ≤ q ^ (Eform k n d e) * 1 * Cq q ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hE) hPP hPP0 (by rw [mul_one]; exact hE)
      _ = Cq q ^ 2 * q ^ (Eform k n d e) := by ring
  · intro δ hδ
    set η : ℝ := min (δ / 4) (1 / 4) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
    have hη4 : η ≤ 1 / 4 := min_le_right _ _
    have hηδ : 4 * η ≤ δ := by
      have : η ≤ δ / 4 := min_le_left _ _
      linarith
    obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hη0 (show q⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by linarith))
    have hlt : (1 - η) * Cq q < ⨆ N, jrP q N := by
      rw [← hC]
      nlinarith [mul_pos hη0 (lt_of_lt_of_le one_pos hC1)]
    obtain ⟨N1, hN1⟩ := exists_lt_of_lt_ciSup hlt
    refine ⟨max N0 N1, fun n d e hde hen hNd hNed hNne => ?_⟩
    rw [jr_mean F k n d e hde hen, ← hqdef]
    have hE : 0 ≤ q ^ (Eform k n d e) := Real.rpow_nonneg hq0.le _
    have hA : ∀ m j : ℕ, j ≤ m → N0 ≤ m - j → 1 - η ≤ jrA q m j := by
      intro m j hj hN
      refine le_trans ?_ (jr_A_ge q hq m j hj)
      have h1 : q ^ j / q ^ m = q⁻¹ ^ (m - j) := by
        have : q ^ m = q ^ j * q ^ (m - j) := by rw [← pow_add]; congr 1; omega
        rw [this, inv_pow, div_mul_cancel_left₀ (pow_pos hq0 _).ne']
      have h2 : q⁻¹ ^ (m - j) ≤ q⁻¹ ^ N0 :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hq0.le) (inv_le_one_of_one_le₀ (by linarith)) hN
      rw [h1]
      linarith
    have hP : ∀ j, N1 ≤ j → (1 - η) * Cq q ≤ jrP q j := fun j hj =>
      le_trans hN1.le (jr_P_mono q hq hj)
    have a1 := hA n e hen (le_trans (le_max_left _ _) hNne)
    have a2 := hA e d hde (le_trans (le_max_left _ _) hNed)
    have p1 := hP e (le_trans (le_max_right _ _) (le_trans hNd hde))
    have p2 := hP d (le_trans (le_max_right _ _) hNd)
    have h1η : 0 ≤ 1 - η := by linarith
    have hAA : (1 - η) * (1 - η) ≤ jrA q n e * jrA q e d :=
      mul_le_mul a1 a2 h1η (le_trans h1η a1)
    have hPP : ((1 - η) * Cq q) * ((1 - η) * Cq q) ≤ jrP q e * jrP q d :=
      mul_le_mul p1 p2 (mul_nonneg h1η hC0) (jr_P_nonneg q hq e)
    have h4 : 1 - δ ≤ (1 - η) ^ 4 := by
      have := one_add_mul_le_pow (show (-2:ℝ) ≤ -η by linarith) 4
      push_cast at this
      rw [← sub_eq_add_neg] at this
      linarith
    have hX : 0 ≤ Cq q ^ 2 * q ^ (Eform k n d e) := mul_nonneg (sq_nonneg _) hE
    calc (1 - δ) * (Cq q ^ 2 * q ^ (Eform k n d e))
        ≤ (1 - η) ^ 4 * (Cq q ^ 2 * q ^ (Eform k n d e)) := mul_le_mul_of_nonneg_right h4 hX
      _ = q ^ (Eform k n d e) * ((1 - η) * (1 - η)) * (((1 - η) * Cq q) * ((1 - η) * Cq q)) := by
          ring
      _ ≤ q ^ (Eform k n d e) * (jrA q n e * jrA q e d) * (jrP q e * jrP q d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAA hE) hPP
            (mul_nonneg (mul_nonneg h1η hC0) (mul_nonneg h1η hC0))
            (mul_nonneg hE (le_trans (mul_nonneg h1η h1η) hAA))

lemma jr_eps (k : ℕ) (hk : 2 ≤ k) :
    0 < epsOpt k ∧ epsOpt k < 1 ∧ epsOpt k < epsHat k ∧ epsOpt k + epsHat k = k + 1 ∧
      epsOpt k * epsHat k = k - 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hD : (0:ℝ) ≤ (k : ℝ) ^ 2 - 2 * k + 5 := by nlinarith
  have hs2 := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg ((k : ℝ) ^ 2 - 2 * k + 5)
  unfold epsHat epsOpt
  set s := Real.sqrt ((k : ℝ) ^ 2 - 2 * k + 5) with hs
  have h1 : (k:ℝ) - 1 < s := by nlinarith
  have h2 : s < (k:ℝ) + 1 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by ring, by nlinarith⟩

lemma jr_E (k : ℕ) (hk : 2 ≤ k) (n d w : ℕ) (h2 : 2 * d ≤ n) (hw : (w:ℝ) ≤ epsOpt k * d) :
    Eform k n d ((d + w : ℕ) : ℝ) ≤
      -((d:ℝ) * ((epsHat k - epsOpt k) * (epsOpt k * d - w) + (1 - epsOpt k) * ((n:ℝ) - 2 * d))) := by
  obtain ⟨a0, a1, ab, hs, hp⟩ := jr_eps k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0:ℝ) ≤ (n:ℝ) - 2 * d := by
    have : ((2 * d : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at this; linarith
  set a := epsOpt k
  set b := epsHat k
  have key : Eform k n d ((d + w : ℕ) : ℝ) =
      -((a * d - w) * (b * d - w)) - ((n:ℝ) - 2 * d) * (((k:ℝ) - 1) * d - w) := by
    have e1 : (a * (d:ℝ) - w) * (b * d - w) = (a * b) * (d:ℝ)^2 - (a + b) * d * w + (w:ℝ)^2 := by
      ring
    rw [e1, hp, hs]
    unfold Eform
    push_cast
    ring
  have hu : 0 ≤ a * d - w := by linarith
  have h3 : (b - a) * d ≤ b * d - w := by nlinarith
  have h4 : (1 - a) * d ≤ ((k:ℝ) - 1) * d - w := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (k:ℝ) - 1 by linarith) hd]
  have m1 := mul_le_mul_of_nonneg_left h3 hu
  have m2 := mul_le_mul_of_nonneg_left h4 hn
  rw [key]
  nlinarith

lemma jr_fail_nonneg (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) (ε : ℝ) :
    0 ≤ failProb F k n ε :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma jr_fail_le (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    failProb F k n ε ≤ ∑ d ∈ Icc 1 (n / 2), ∑ w ∈ range (⌊ε * d⌋₊ + 1),
      mean F k n (fun T => (numSubreps F T d (d + w) : ℝ)) := by
  classical
  have hcount : ∀ T : Fin k → Matrix (Fin n) (Fin n) F, ¬ IsExpander F T ε →
      (1:ℝ) ≤ ∑ d ∈ Icc 1 (n / 2), ∑ w ∈ range (⌊ε * d⌋₊ + 1),
        (numSubreps F T d (d + w) : ℝ) := by
    intro T hT
    unfold IsExpander at hT
    push Not at hT
    obtain ⟨U, hU, hlt⟩ := hT
    set W := expandSpan F T U with hW
    have hUW : U ≤ W := le_sup_left
    have hde : finrank F U ≤ finrank F W := Submodule.finrank_mono hUW
    have hd1 : 1 ≤ finrank F U := by
      by_contra h
      have h0 : finrank F U = 0 := by omega
      rw [h0] at hlt
      simp only [Nat.cast_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (Nat.cast_nonneg _))
    have hw : finrank F W - finrank F U ≤ ⌊ε * (finrank F U : ℝ)⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub hde]
      linarith
    have hsub : IsSubrep F T U W :=
      ⟨hUW, fun i => le_sup_of_le_right (le_iSup (fun i => U.map (Matrix.toLin' (T i))) i)⟩
    have hpos : 0 < numSubreps F T (finrank F U)
        (finrank F U + (finrank F W - finrank F U)) := by
      unfold numSubreps
      have : Nonempty {p : Submodule F (Fin n → F) × Submodule F (Fin n → F) //
          finrank F p.1 = finrank F U ∧
          finrank F p.2 = finrank F U + (finrank F W - finrank F U) ∧ IsSubrep F T p.1 p.2} :=
        ⟨⟨(U, W), rfl, by change finrank F W = _; omega, hsub⟩⟩
      exact Nat.card_pos
    have h1 : (1:ℝ) ≤ (numSubreps F T (finrank F U)
        (finrank F U + (finrank F W - finrank F U)) : ℝ) := by
      exact_mod_cast hpos
    refine le_trans h1 ?_
    have hdm : finrank F U ∈ Icc 1 (n / 2) := mem_Icc.mpr ⟨hd1, by omega⟩
    have hwm : finrank F W - finrank F U ∈ range (⌊ε * (finrank F U : ℝ)⌋₊ + 1) :=
      mem_range.mpr (by omega)
    refine le_trans ?_ (single_le_sum (f := fun d : ℕ => ∑ w ∈ range (⌊ε * d⌋₊ + 1),
        (numSubreps F T d (d + w) : ℝ))
      (fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) hdm)
    exact single_le_sum (f := fun w => (numSubreps F T (finrank F U) (finrank F U + w) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hwm
  unfold failProb mean
  simp only [← Finset.sum_div]
  rw [Nat.card_eq_fintype_card (α := Fin k → Matrix (Fin n) (Fin n) F)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hswap : (∑ d ∈ Icc 1 (n / 2), ∑ w ∈ range (⌊ε * d⌋₊ + 1),
        ∑ T : Fin k → Matrix (Fin n) (Fin n) F, (numSubreps F T d (d + w) : ℝ)) =
      ∑ T : Fin k → Matrix (Fin n) (Fin n) F,
        ∑ d ∈ Icc 1 (n / 2), ∑ w ∈ range (⌊ε * d⌋₊ + 1), (numSubreps F T d (d + w) : ℝ) := by
    rw [sum_comm (s := (univ : Finset (Fin k → Matrix (Fin n) (Fin n) F)))]
    exact sum_congr rfl fun d _ => sum_comm
  rw [hswap, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  refine sum_le_sum fun T _ => ?_
  by_cases h : IsExpander F T ε
  · rw [if_neg (not_not.mpr h)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  · rw [if_pos h]
    exact hcount T h

set_option maxHeartbeats 1600000 in
theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (hk : 2 ≤ k)
    (n : ℕ → ℕ) (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hcond : ∀ M : ℝ, ∀ᶠ i in Filter.atTop, Even (n i) →
      M ≤ ((n i : ℝ) / 2) * Int.fract (epsOpt k * ((n i : ℝ) / 2))) :
    Filter.Tendsto (fun i => failProb F k (n i) (epsOpt k)) Filter.atTop (nhds 0) := by
  obtain ⟨a0, a1, ab, hs, hp⟩ := jr_eps k hk
  have hq := jr_two_le F
  set q : ℝ := (Fintype.card F : ℝ) with hqdef
  have hq0 : 0 < q := by linarith
  set a := epsOpt k with ha
  set Δ : ℝ := epsHat k - a with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; linarith
  set r : ℝ := q ^ (-Δ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  set ρ : ℝ := q ^ (-((1 - a) / 2)) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hq0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  set C : ℝ := Cq q ^ 2 with hC
  have hC0 : 0 ≤ C := sq_nonneg _
  set H : ℕ → ℝ := fun m => if Even m then
    q ^ (-(Δ * (((m:ℝ) / 2) * Int.fract (a * ((m:ℝ) / 2))))) else 0 with hH
  have hH0 : ∀ m, 0 ≤ H m := by
    intro m
    simp only [hH]
    split_ifs
    · exact Real.rpow_nonneg hq0.le _
    · exact le_refl 0
  have hr1' : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  have hbound : ∀ m : ℕ, failProb F k m a ≤
      (C * (1 - r)⁻¹) * ((m:ℝ) * ρ ^ (m - 1) + H m) := by
    intro m
    refine le_trans (jr_fail_le F k m a a0 a1) ?_
    have hin : ∀ d ∈ Icc 1 (m / 2),
        (∑ w ∈ range (⌊a * d⌋₊ + 1), mean F k m (fun T => (numSubreps F T d (d + w) : ℝ)))
          ≤ (C * (1 - r)⁻¹) * (ρ ^ (m - 1) + if d = m / 2 then H m else 0) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
      have h2d : 2 * d ≤ m := by omega
      have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
      have hd1' : (1:ℝ) ≤ d := by exact_mod_cast hd1
      have had : 0 ≤ a * d := mul_nonneg a0.le hd0
      set N := ⌊a * (d:ℝ)⌋₊ with hN
      set f := Int.fract (a * (d:ℝ)) with hf
      have hf0 : 0 ≤ f := Int.fract_nonneg _
      have hfl : (N:ℝ) = a * d - f := by
        have h1 : ((N:ℕ):ℤ) = ⌊a * (d:ℝ)⌋ := Int.natCast_floor_eq_floor had
        have h2 : (N:ℝ) = ((⌊a * (d:ℝ)⌋ : ℤ) : ℝ) := by
          rw [← h1, Int.cast_natCast]
        rw [h2, hf, Int.self_sub_fract]
      set s : ℝ := (m:ℝ) - 2 * d with hsdef
      have hs0 : 0 ≤ s := by
        have : ((2 * d : ℕ) : ℝ) ≤ m := by exact_mod_cast h2d
        push_cast at this; rw [hsdef]; linarith
      set X : ℝ := (d:ℝ) * (Δ * f + (1 - a) * s) with hX
      have hterm : ∀ j ∈ range (N + 1),
          mean F k m (fun T => (numSubreps F T d (d + (N - j)) : ℝ))
            ≤ C * q ^ (-X) * r ^ j := by
        intro j hj
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hw : ((N - j : ℕ) : ℝ) = a * d - f - j := by
          rw [Nat.cast_sub hjN, hfl]
        have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
        have hwa : ((N - j : ℕ) : ℝ) ≤ a * d := by rw [hw]; linarith
        have hwd : N - j ≤ d := by
          have : ((N - j : ℕ) : ℝ) ≤ d := le_trans hwa (mul_le_of_le_one_left hd0 a1.le)
          exact_mod_cast this
        have h1 := (jr_l31 F k).1 m d (d + (N - j)) (by omega) (by omega)
        rw [← hqdef] at h1
        refine le_trans h1 ?_
        have hrj : r ^ j = q ^ (-Δ * (j:ℝ)) := by
          rw [hr, Real.rpow_mul_natCast hq0.le]
        rw [hrj, mul_assoc, ← Real.rpow_add hq0]
        refine mul_le_mul_of_nonneg_left ?_ hC0
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        refine le_trans (jr_E k hk m d (N - j) h2d (by rw [← ha]; exact hwa)) ?_
        rw [← ha, ← hΔ, ← hsdef]
        have hu : a * d - ((N - j : ℕ) : ℝ) = f + j := by rw [hw]; ring
        rw [hu, hX]
        have m1 : Δ * (j:ℝ) ≤ (d:ℝ) * (Δ * j) :=
          le_mul_of_one_le_left (mul_nonneg hΔ0.le hj0) hd1'
        nlinarith
      have hsum : (∑ w ∈ range (N + 1), mean F k m (fun T => (numSubreps F T d (d + w) : ℝ)))
          = ∑ j ∈ range (N + 1), mean F k m (fun T => (numSubreps F T d (d + (N - j)) : ℝ)) := by
        rw [← sum_range_reflect (fun w => mean F k m (fun T => (numSubreps F T d (d + w) : ℝ)))]
        refine sum_congr rfl fun j _ => ?_
        have : N + 1 - 1 - j = N - j := by omega
        rw [this]
      have hgeo : (∑ j ∈ range (N + 1), r ^ j) ≤ (1 - r)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hr0.le hr1]
        exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _
          (fun i _ => pow_nonneg hr0.le _)
      have hXb : q ^ (-X) ≤ ρ ^ (m - 1) + if d = m / 2 then H m else 0 := by
        have hite : 0 ≤ (if d = m / 2 then H m else 0) := by
          split_ifs
          · exact hH0 m
          · exact le_refl 0
        by_cases hcase : 2 * d = m
        · have hdm : d = m / 2 := by omega
          have hev : Even m := ⟨d, by omega⟩
          have hmd : (m:ℝ) / 2 = d := by
            rw [← hcase]; push_cast; ring
          have hs00 : s = 0 := by
            rw [hsdef, ← hcase]; push_cast; ring
          have hHm : H m = q ^ (-X) := by
            simp only [hH]
            rw [if_pos hev, hmd, ← hf, hX, hs00]
            congr 1; ring
          rw [if_pos hdm, hHm]
          exact le_add_of_nonneg_left (pow_nonneg hρ0.le _)
        · have h2d1 : 2 * d + 1 ≤ m := by omega
          have hs1 : 1 ≤ s := by
            have : ((2 * d + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast h2d1
            push_cast at this; rw [hsdef]; linarith
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m:ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          have hprod : ((m:ℝ) - 1) / 2 ≤ (d:ℝ) * s := by
            have h3 : 0 ≤ (2 * (d:ℝ) - 1) * (s - 1) :=
              mul_nonneg (by linarith) (by linarith)
            have h4 : (m:ℝ) = s + 2 * d := by rw [hsdef]; ring
            rw [h4]; nlinarith
          have hρp : ρ ^ (m - 1) = q ^ (-((1 - a) / 2) * ((m - 1 : ℕ) : ℝ)) := by
            rw [hρ, Real.rpow_mul_natCast hq0.le]
          have hle : q ^ (-X) ≤ ρ ^ (m - 1) := by
            rw [hρp, hm1]
            refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
            have m1 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 1 - a by linarith)
            have m2 : 0 ≤ (d:ℝ) * (Δ * f) := mul_nonneg hd0 (mul_nonneg hΔ0.le hf0)
            rw [hX]; nlinarith
          linarith
      rw [hsum]
      refine le_trans (sum_le_sum hterm) ?_
      rw [← mul_sum]
      have hA : 0 ≤ C * q ^ (-X) := mul_nonneg hC0 (Real.rpow_nonneg hq0.le _)
      refine le_trans (mul_le_mul_of_nonneg_left hgeo hA) ?_
      have := mul_le_mul_of_nonneg_left hXb (mul_nonneg hC0 hr1')
      refine le_trans (le_of_eq (by ring)) this
    refine le_trans (sum_le_sum hin) ?_
    rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, sum_ite_eq']
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hC0 hr1')
    · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0.le _)
      exact_mod_cast (show m / 2 + 1 - 1 ≤ m by omega)
    · split_ifs
      · exact le_refl _
      · exact hH0 m
  have hlim1 : Filter.Tendsto (fun m : ℕ => (m:ℝ) * ρ ^ (m - 1)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ0.le hρ1).const_mul ρ⁻¹
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_one, pow_succ]
      field_simp
  have hlim2 : Filter.Tendsto (fun i => H (n i)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ hr1
    filter_upwards [hcond M] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hH0 _)]
    simp only [hH]
    split_ifs with hev
    · refine lt_of_le_of_lt ?_ hM
      have hrM : r ^ M = q ^ (-Δ * (M:ℝ)) := by
        rw [hr, Real.rpow_mul_natCast hq0.le]
      rw [hrM]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have := mul_le_mul_of_nonneg_left (hi hev) hΔ0.le
      linarith
    · exact hδ
  have hlim : Filter.Tendsto
      (fun i => (C * (1 - r)⁻¹) * (((n i : ℕ):ℝ) * ρ ^ (n i - 1) + H (n i))) Filter.atTop (nhds 0) := by
    have h := ((hlim1.comp hn).add hlim2).const_mul (C * (1 - r)⁻¹)
    rw [add_zero, mul_zero] at h
    exact h
  exact squeeze_zero (fun i => jr_fail_nonneg F k (n i) a) (fun i => hbound (n i)) hlim
