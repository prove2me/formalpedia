-- Prove2me | solution 1 for P06_FiniteSelectedBooleanSlots
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T09:46:24.328515+00:00
-- url     : https://prove2.me/submissions/ff309d07-256f-415d-a463-d9b0ce6ad0c8

import Definitions.hex_36.hex_b0.Def_P06_FiniteSelectedSlotsModel

open Polynomial

theorem univariate_boolean_ideal_criterion_general {R : Type*} [CommRing R]
    (p : Polynomial R) :
    p ∈ univariateBooleanIdeal ↔
      Polynomial.eval 0 p = 0 ∧ Polynomial.eval 1 p = 0 := by
  change p ∈ Ideal.span ({X ^ 2 - X} : Set (Polynomial R)) ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, rfl⟩
    constructor <;> simp
  · rintro ⟨h0, h1⟩
    have hx : X ∣ p := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact h0
    rcases hx with ⟨q, hq⟩
    have hq1 : Polynomial.eval 1 q = 0 := by
      rw [hq, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at h1
      exact h1
    have hqdiv : X - C (1 : R) ∣ q :=
      Polynomial.dvd_iff_isRoot.mpr hq1
    rcases hqdiv with ⟨r, hr⟩
    have hfactor : X ^ 2 - X = X * (X - C (1 : R)) := by
      rw [mul_sub, pow_two]
      simp
    refine ⟨r, ?_⟩
    calc
      p = X * q := hq
      _ = X * ((X - C (1 : R)) * r) := by rw [hr]
      _ = (X * (X - C (1 : R))) * r := by rw [mul_assoc]
      _ = (X ^ 2 - X) * r := by rw [hfactor]

theorem polynomial_boolean_ideal_lift_criterion {R : Type*} [CommRing R]
    (I : Ideal R) (p : Polynomial R) :
    p ∈ polynomialBooleanLiftIdeal I ↔
      Polynomial.eval 0 p ∈ I ∧ Polynomial.eval 1 p ∈ I := by
  let q := Ideal.Quotient.mk I
  let φ := Polynomial.mapRingHom q
  let L := polynomialBooleanLiftIdeal I
  have hsurj : Function.Surjective φ :=
    Polynomial.map_surjective q Ideal.Quotient.mk_surjective
  have hqker : RingHom.ker q = I := by
    ext a
    simp [q]
  have hker : RingHom.ker φ = Ideal.map Polynomial.C I := by
    change RingHom.ker (Polynomial.mapRingHom q) = _
    rw [Polynomial.ker_mapRingHom, hqker]
  have hcomp : φ.comp Polynomial.C = Polynomial.C.comp q := by
    ext a
    simp [φ, q]
  have hJ : Ideal.map q I = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, hqker]
  have hmap : Ideal.map φ L =
      Ideal.span {Polynomial.X ^ 2 - Polynomial.X} := by
    change Ideal.map φ (Ideal.map Polynomial.C I ⊔
      Ideal.span {Polynomial.X ^ 2 - Polynomial.X}) = _
    rw [Ideal.map_sup, Ideal.map_map, hcomp, ← Ideal.map_map, hJ]
    simp [Ideal.map_span, φ]
  have hcomap : Ideal.comap φ (Ideal.map φ L) = L := by
    rw [Ideal.comap_map_of_surjective (f := φ) hsurj L,
      ← RingHom.ker_eq_comap_bot φ, hker]
    dsimp [L, polynomialBooleanLiftIdeal]
    simp
  have hmem : p ∈ L ↔ φ p ∈ Ideal.map φ L := by
    constructor
    · intro hp
      have hc : p ∈ Ideal.comap φ (Ideal.map φ L) := by
        rw [hcomap]
        exact hp
      exact Ideal.mem_comap.mp hc
    · intro hp
      have hc : p ∈ Ideal.comap φ (Ideal.map φ L) := Ideal.mem_comap.mpr hp
      rw [hcomap] at hc
      exact hc
  have hquot : φ p ∈ Ideal.map φ L ↔
      Polynomial.eval 0 p ∈ I ∧ Polynomial.eval 1 p ∈ I := by
    rw [hmap]
    change Polynomial.map q p ∈
      Ideal.span {Polynomial.X ^ 2 - Polynomial.X} ↔ _
    have hbase :=
      univariate_boolean_ideal_criterion_general (Polynomial.map q p)
    have hEval :
        (Polynomial.eval 0 (Polynomial.map q p) = 0 ∧
          Polynomial.eval 1 (Polynomial.map q p) = 0) ↔
          Polynomial.eval 0 p ∈ I ∧ Polynomial.eval 1 p ∈ I := by
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h0),
          Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h1)⟩
      · rintro ⟨h0, h1⟩
        exact ⟨by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h0,
          by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr h1⟩
    exact hbase.trans hEval
  exact hmem.trans hquot

theorem finSucc_boolean_relation_map {R : Type*} [CommRing R] (n : ℕ) :
    Ideal.map (MvPolynomial.finSuccEquiv R n : MvPolynomial (Fin (n + 1)) R →+*
      Polynomial (MvPolynomial (Fin n) R))
      (finiteBooleanRelationIdeal (n + 1)) =
      polynomialBooleanLiftIdeal (finiteBooleanRelationIdeal n) := by
  let e := MvPolynomial.finSuccEquiv R n
  have hzero :
      e (MvPolynomial.X (0 : Fin (n + 1)) ^ 2 -
          MvPolynomial.X (0 : Fin (n + 1))) =
        (Polynomial.X ^ 2 - Polynomial.X : Polynomial (MvPolynomial (Fin n) R)) := by
    simp [e, MvPolynomial.finSuccEquiv_X_zero]
  have hsucc (j : Fin n) :
      e (MvPolynomial.X j.succ ^ 2 - MvPolynomial.X j.succ) =
        Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j) := by
    simp [e, MvPolynomial.finSuccEquiv_X_succ]
  have hfun :
      (fun i : Fin (n + 1) =>
        e (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) =
        Fin.cons (Polynomial.X ^ 2 - Polynomial.X) (fun j : Fin n =>
          Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simpa using hzero
    · intro j
      simpa using hsucc j
  have hrange :
      e '' Set.range (fun i : Fin (n + 1) =>
          MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
        {Polynomial.X ^ 2 - Polynomial.X} ∪
          Set.range (fun j : Fin n =>
            Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) := by
    calc
      e '' Set.range (fun i : Fin (n + 1) =>
          MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
          Set.range (fun i : Fin (n + 1) =>
            e (MvPolynomial.X i ^ 2 - MvPolynomial.X i)) := by
              ext y
              simp
      _ = Set.range (Fin.cons (Polynomial.X ^ 2 - Polynomial.X) (fun j : Fin n =>
            Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) : Fin (n + 1) → _) := by
              rw [hfun]
      _ = {Polynomial.X ^ 2 - Polynomial.X} ∪
            Set.range (fun j : Fin n =>
              Polynomial.C (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) := by
              simp [Fin.range_cons]
  rw [finiteBooleanRelationIdeal, Ideal.map_span]
  change Ideal.span (e '' Set.range (fun i : Fin (n + 1) =>
    MvPolynomial.X i ^ 2 - MvPolynomial.X i)) = _
  rw [hrange]
  rw [polynomialBooleanLiftIdeal, finiteBooleanRelationIdeal, Ideal.map_span]
  have hCimage :
      Set.range (fun j : Fin n =>
        (Polynomial.C : MvPolynomial (Fin n) R →+*
          Polynomial (MvPolynomial (Fin n) R))
          (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) =
        (Polynomial.C : MvPolynomial (Fin n) R →+*
          Polynomial (MvPolynomial (Fin n) R)) '' Set.range (fun j : Fin n =>
          MvPolynomial.X j ^ 2 - MvPolynomial.X j) := by
    ext y
    simp [Set.mem_image, Set.mem_range]
  rw [hCimage, Ideal.span_union, sup_comm]

theorem evalBoolean_finSucc {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → Bool) (b : Bool) (p : MvPolynomial (Fin (n + 1)) R) :
    evalBoolean a
      (Polynomial.eval (MvPolynomial.C (booleanValue b))
        (MvPolynomial.finSuccEquiv R n p)) =
      evalBoolean (Fin.cases b a) p := by
  unfold evalBoolean
  change MvPolynomial.eval (fun i => booleanValue (R := R) (a i))
      (Polynomial.eval (MvPolynomial.C (booleanValue b))
        (MvPolynomial.finSuccEquiv R n p)) =
    MvPolynomial.eval (fun i =>
      booleanValue (R := R) (Fin.cases b a i)) p
  have hrec := MvPolynomial.eval_polynomial_eval_finSuccEquiv
    (x := fun i => booleanValue (R := R) (a i)) p
    (MvPolynomial.C (booleanValue b))
  have hconst :
      MvPolynomial.eval (fun i => booleanValue (R := R) (a i))
        (MvPolynomial.C (booleanValue b)) = booleanValue b := by
    simp
  have hvec :
      Fin.cases (booleanValue (R := R) b)
        (fun i => booleanValue (R := R) (a i)) =
        (fun i => booleanValue (R := R) (Fin.cases b a i)) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  rw [hconst, hvec] at hrec
  exact hrec

set_option maxHeartbeats 1000000 in
theorem finite_boolean_ideal_criterion {R : Type*} [CommRing R] :
    ∀ n (p : MvPolynomial (Fin n) R),
      p ∈ finiteBooleanRelationIdeal n ↔
        ∀ a : Fin n → Bool, evalBoolean a p = 0 := by
  intro n
  induction n with
  | zero =>
      intro p
      let a0 : Fin 0 → Bool := fun i => Fin.elim0 i
      have hinj : Function.Injective
          (MvPolynomial.eval (fun i => booleanValue (R := R) (a0 i))) := by
        have hAlg : Function.Injective (algebraMap R R) := fun _ _ h => h
        have h :=
          (MvPolynomial.aeval_injective_iff_of_isEmpty
            (f := fun i : Fin 0 => booleanValue (R := R) (a0 i))).2 hAlg
        simpa only [MvPolynomial.aeval_eq_eval] using h
      constructor
      · intro hp a
        have hp0 : p = 0 := by
          simpa [finiteBooleanRelationIdeal] using hp
        simp [evalBoolean, hp0]
      · intro h
        have hval : MvPolynomial.eval
            (fun i => booleanValue (R := R) (a0 i)) p = 0 := by
          simpa [evalBoolean] using h a0
        have hp0 : p = 0 := hinj (by simpa using hval)
        simp [finiteBooleanRelationIdeal, hp0]
  | succ n ih =>
      intro p
      let e := MvPolynomial.finSuccEquiv R n
      have hcomap :
          Ideal.comap (e : MvPolynomial (Fin (n + 1)) R →+*
            Polynomial (MvPolynomial (Fin n) R))
            (Ideal.map (e : MvPolynomial (Fin (n + 1)) R →+*
              Polynomial (MvPolynomial (Fin n) R))
              (finiteBooleanRelationIdeal (n + 1))) =
            finiteBooleanRelationIdeal (n + 1) :=
        Ideal.comap_map_of_bijective _ e.bijective
      have hmem : p ∈ finiteBooleanRelationIdeal (n + 1) ↔
          e p ∈ Ideal.map (e : MvPolynomial (Fin (n + 1)) R →+*
            Polynomial (MvPolynomial (Fin n) R))
            (finiteBooleanRelationIdeal (n + 1)) := by
        constructor
        · intro hp
          have hc : p ∈ Ideal.comap (e : MvPolynomial (Fin (n + 1)) R →+*
              Polynomial (MvPolynomial (Fin n) R))
              (Ideal.map (e : MvPolynomial (Fin (n + 1)) R →+*
                Polynomial (MvPolynomial (Fin n) R))
                (finiteBooleanRelationIdeal (n + 1))) := by
            rw [hcomap]
            exact hp
          exact Ideal.mem_comap.mp hc
        · intro hp
          have hc : p ∈ Ideal.comap (e : MvPolynomial (Fin (n + 1)) R →+*
              Polynomial (MvPolynomial (Fin n) R))
              (Ideal.map (e : MvPolynomial (Fin (n + 1)) R →+*
                Polynomial (MvPolynomial (Fin n) R))
                (finiteBooleanRelationIdeal (n + 1))) := Ideal.mem_comap.mpr hp
          rw [hcomap] at hc
          exact hc
      have hstep : p ∈ finiteBooleanRelationIdeal (n + 1) ↔
          Polynomial.eval 0 (e p) ∈ finiteBooleanRelationIdeal n ∧
          Polynomial.eval 1 (e p) ∈ finiteBooleanRelationIdeal n := by
        rw [hmem, finSucc_boolean_relation_map]
        exact polynomial_boolean_ideal_lift_criterion
          (finiteBooleanRelationIdeal n) (e p)
      have hfalse (a : Fin n → Bool) :
          evalBoolean a (Polynomial.eval 0 (e p)) = 0 ↔
          evalBoolean (Fin.cases false a) p = 0 := by
        constructor
        · intro h
          have hs : evalBoolean a
              (Polynomial.eval (MvPolynomial.C (booleanValue false)) (e p)) = 0 := by
            simpa [booleanValue] using h
          rw [evalBoolean_finSucc (a := a) (b := false) (p := p)] at hs
          exact hs
        · intro h
          rw [← evalBoolean_finSucc (a := a) (b := false) (p := p)] at h
          simpa [booleanValue] using h
      have htrue (a : Fin n → Bool) :
          evalBoolean a (Polynomial.eval 1 (e p)) = 0 ↔
          evalBoolean (Fin.cases true a) p = 0 := by
        constructor
        · intro h
          have hs : evalBoolean a
              (Polynomial.eval (MvPolynomial.C (booleanValue true)) (e p)) = 0 := by
            simpa [booleanValue] using h
          rw [evalBoolean_finSucc (a := a) (b := true) (p := p)] at hs
          exact hs
        · intro h
          rw [← evalBoolean_finSucc (a := a) (b := true) (p := p)] at h
          simpa [booleanValue] using h
      have hdecomp (b : Fin (n + 1) → Bool) :
          b = Fin.cases (b 0) (fun i => b i.succ) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          rfl
      have hassign :
          (∀ a : Fin n → Bool,
            evalBoolean a (Polynomial.eval 0 (e p)) = 0 ∧
            evalBoolean a (Polynomial.eval 1 (e p)) = 0) ↔
          (∀ b : Fin (n + 1) → Bool, evalBoolean b p = 0) := by
        constructor
        · intro h b
          let a : Fin n → Bool := fun i => b i.succ
          cases hb : b 0 with
          | false =>
              have hb' : b = Fin.cases false a := by
                simpa [a, hb] using hdecomp b
              rw [hb']
              exact (hfalse a).mp (h a).1
          | true =>
              have hb' : b = Fin.cases true a := by
                simpa [a, hb] using hdecomp b
              rw [hb']
              exact (htrue a).mp (h a).2
        · intro h a
          constructor
          · exact (hfalse a).mpr (h (Fin.cases false a))
          · exact (htrue a).mpr (h (Fin.cases true a))
      constructor
      · intro hp
        have h := hstep.mp hp
        apply hassign.mp
        intro a
        exact ⟨(ih (Polynomial.eval 0 (e p))).mp h.1 a,
          (ih (Polynomial.eval 1 (e p))).mp h.2 a⟩
      · intro h
        have h' := hassign.mpr h
        apply hstep.mpr
        exact ⟨(ih (Polynomial.eval 0 (e p))).mpr
            (fun a => (h' a).1),
          (ih (Polynomial.eval 1 (e p))).mpr
            (fun a => (h' a).2)⟩

/-- With the coefficient ring representing the unselected variables, the criterion
says that every Boolean assignment to the selected finite coordinates leaves the
zero polynomial in the remaining variables. -/
theorem finite_selected_slots_residual_criterion {R : Type*} [CommRing R]
    {τ : Type*} (k : ℕ)
    (p : MvPolynomial (Fin k) (MvPolynomial τ R)) :
    p ∈ finiteBooleanRelationIdeal k ↔
      ∀ a : Fin k → Bool, evalBoolean a p = 0 :=
  finite_boolean_ideal_criterion (R := MvPolynomial τ R) k p



variable {σ : Type*} [DecidableEq σ]

set_option maxHeartbeats 1000000 in
theorem finiteSet_selected_residual_criterion (R : Type*) [CommRing R]
    (S : Finset σ) (p : MvPolynomial σ R) :
    p ∈ selectedBooleanIdeal R S ↔
      ∀ a : Fin (Fintype.card {i : σ // i ∈ S}) → Bool,
        evalBoolean a (selectedVariableReindex R S p) = 0 := by
  let e := selectedVariableReindex R S
  have hmem : p ∈ selectedBooleanIdeal R S ↔
      e p ∈ finiteBooleanRelationIdeal (Fintype.card {i : σ // i ∈ S}) := by
    change p ∈ Ideal.map e.symm.toRingHom
      (finiteBooleanRelationIdeal (Fintype.card {i : σ // i ∈ S})) ↔ _
    constructor
    · intro hp
      rcases (Ideal.mem_map_iff_of_surjective (f := e.symm.toRingHom)
          (hf := e.symm.surjective)).mp hp with
        ⟨q, hq, hqp⟩
      have hqeq : q = e p := by
        have h := congrArg e hqp
        simpa using h
      simpa [hqeq] using hq
    · intro hp
      have hm := Ideal.mem_map_of_mem e.symm.toRingHom hp
      simpa using hm
  change p ∈ Ideal.map e.symm.toRingHom
      (finiteBooleanRelationIdeal (Fintype.card {i : σ // i ∈ S})) ↔
    ∀ a : Fin (Fintype.card {i : σ // i ∈ S}) → Bool, evalBoolean a (e p) = 0
  have hcrit :
      e p ∈ finiteBooleanRelationIdeal (Fintype.card {i : σ // i ∈ S}) ↔
        ∀ a : Fin (Fintype.card {i : σ // i ∈ S}) → Bool, evalBoolean a (e p) = 0 :=
    finite_selected_slots_residual_criterion
      (R := R)
      (τ := {i : σ // i ∉ S})
      (k := Fintype.card {i : σ // i ∈ S}) (p := e p)
  exact hmem.trans hcrit

/-- The transported ideal is exactly generated by `X i ^ 2 - X i` for `i ∈ S`. -/
theorem selectedBooleanIdeal_eq_span_generators (R : Type*) [CommRing R]
    (S : Finset σ) :
    selectedBooleanIdeal R S =
      Ideal.span (Set.range fun i : {i : σ // i ∈ S} =>
        MvPolynomial.X (i : σ) ^ 2 - MvPolynomial.X (i : σ)) := by
  classical
  let α := {i : σ // i ∈ S}
  let k := Fintype.card α
  let eFin := Fintype.equivFin α
  let e := selectedVariableReindex R S
  have hgen (j : Fin k) :
      e.symm (MvPolynomial.X j ^ 2 - MvPolynomial.X j) =
        MvPolynomial.X ((eFin.symm j : α) : σ) ^ 2 -
          MvPolynomial.X ((eFin.symm j : α) : σ) := by
    simp [e, selectedVariableReindex, selectedSumEquiv, eFin, α]
  have hset :
      Set.range (fun j : Fin k => e.symm (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) =
        Set.range (fun i : α =>
          MvPolynomial.X (i : σ) ^ 2 - MvPolynomial.X (i : σ)) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      change e.symm (MvPolynomial.X j ^ 2 - MvPolynomial.X j) ∈
        Set.range (fun i : α =>
          MvPolynomial.X (i : σ) ^ 2 - MvPolynomial.X (i : σ))
      rw [hgen]
      exact ⟨eFin.symm j, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨eFin i, ?_⟩
      change e.symm (MvPolynomial.X (eFin i) ^ 2 - MvPolynomial.X (eFin i)) =
        MvPolynomial.X (i : σ) ^ 2 - MvPolynomial.X (i : σ)
      rw [hgen]
      simp
  have himage :
      e.symm.toRingHom '' Set.range (fun j : Fin k =>
          MvPolynomial.X j ^ 2 - MvPolynomial.X j) =
        Set.range (fun j : Fin k => e.symm (MvPolynomial.X j ^ 2 - MvPolynomial.X j)) := by
    ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases hy with ⟨j, rfl⟩
      exact ⟨j, hxy⟩
    · rintro ⟨j, hxeq⟩
      exact ⟨MvPolynomial.X j ^ 2 - MvPolynomial.X j, ⟨j, rfl⟩, hxeq⟩
  change Ideal.map e.symm.toRingHom
      (Ideal.span (Set.range fun j : Fin k =>
        MvPolynomial.X j ^ 2 - MvPolynomial.X j)) =
    Ideal.span (Set.range fun i : α =>
      MvPolynomial.X (i : σ) ^ 2 - MvPolynomial.X (i : σ))
  rw [Ideal.map_span, himage, hset]

theorem solution {σ : Type*} [DecidableEq σ]
    (R : Type*) [CommRing R] (S : Finset σ) (p : MvPolynomial σ R) :
    p ∈ Ideal.span (Set.range fun i : {i : σ // i ∈ S} =>
      MvPolynomial.X (i : σ) ^ 2 - MvPolynomial.X (i : σ)) ↔
    ∀ a : Fin (Fintype.card {i : σ // i ∈ S}) → Bool,
      evalBoolean a (selectedVariableReindex R S p) = 0 := by
  rw [← selectedBooleanIdeal_eq_span_generators R S]
  exact finiteSet_selected_residual_criterion R S p

#print axioms solution
