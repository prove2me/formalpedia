-- Prove2me | Definitions.hex_09.hex_61.Def_P06_GlobalBagIPS
-- name    : P06_GlobalBagIPS
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T01:47:30.006232+00:00
-- url     : https://prove2.me/theorems/0961970b-6227-5496-a40b-95aa5a9756eb
-- title:
--   Boolean-cube ideal bridge for the global-bag incidence root polynomial
-- statement:
--   Turns the published incidence selector-sum root formula into an ordinary Boolean IPS ideal identity for unsatisfiable finite clause systems, with exact clause-failure polarity.
-- source:
--   Standalone Lean proof reuses the public global-bag DP definition and public finite Boolean slot model, and includes the finite Boolean ideal criterion proof; no private staging imports.

import Definitions.hex_d5.hex_45.Def_P06_FiniteBooleanSlotModel
import Definitions.hex_69.hex_65.Def_P06_GlobalBagDP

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

/-! Ordinary IPS conversion for the root polynomial over the Boolean cube. -/

namespace P06GlobalBagIPS

open scoped BigOperators

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)

theorem one_add_one_zmod : (1 : ZMod 2) + 1 = 0 := by decide

theorem one_add_one_poly (n : ℕ) : (1 : Poly n) + 1 = 0 := by
  have h := one_add_one_zmod
  calc
    (1 : Poly n) + 1 = MvPolynomial.C ((1 : ZMod 2) + 1) := by simp
    _ = 0 := by rw [h, MvPolynomial.C_0]

noncomputable def clauseFailure {n : ℕ} {C : Type*}
    (occ : C → List (Fin n × Bool)) (c : C) : Poly n :=
  P06GlobalBagDP.clauseLiteralPolynomial
    (R := Poly n) (fun i => MvPolynomial.X i) (occ c)




noncomputable def rootPolynomial {n : ℕ} {C : Type*} [Fintype C]
    (occ : C → List (Fin n × Bool)) : Poly n :=
  ∏ c : C, (1 + clauseFailure occ c)


/-- Each occurrence vector records the Boolean values that falsify its
clause. Thus `clauseFailure` is 1 exactly on a falsifying assignment. -/
def Unsat {n : ℕ} {C : Type*}
    (occ : C → List (Fin n × Bool)) (clauses : List C) : Prop :=
  ∀ a : Fin n → Bool,
    ∃ c, c ∈ clauses ∧ evalBoolean a (clauseFailure occ c) = 1

noncomputable def booleanPlusIdeal (n : ℕ) : Ideal (Poly n) :=
  Ideal.span (Set.range fun i : Fin n =>
    (MvPolynomial.X i : Poly n) ^ 2 + MvPolynomial.X i)

noncomputable def clauseIdeal {n : ℕ} {C : Type*}
    (occ : C → List (Fin n × Bool)) : Ideal (Poly n) :=
  Ideal.span (Set.range (clauseFailure occ))

theorem bool_relation_generators_eq {n : ℕ} :
    finiteBooleanRelationIdeal n = booleanPlusIdeal n := by
  have hnegZ : (-1 : ZMod 2) = 1 := by decide
  have hnegOne : (-1 : Poly n) = 1 := by
    calc
      (-1 : Poly n) = -MvPolynomial.C (1 : ZMod 2) := by
        rw [MvPolynomial.C_1]
      _ = MvPolynomial.C (-1 : ZMod 2) := by
        rw [← map_neg (MvPolynomial.C : ZMod 2 →+* Poly n)]
      _ = MvPolynomial.C (1 : ZMod 2) := by rw [hnegZ]
      _ = 1 := MvPolynomial.C_1
  have hgen (i : Fin n) :
      (MvPolynomial.X i : Poly n) ^ 2 - MvPolynomial.X i =
        (MvPolynomial.X i : Poly n) ^ 2 + MvPolynomial.X i := by
    rw [sub_eq_add_neg]
    have hneg : -(MvPolynomial.X i : Poly n) = MvPolynomial.X i := by
      calc
        -(MvPolynomial.X i : Poly n) =
            (-1 : Poly n) * MvPolynomial.X i := by ring
        _ = 1 * MvPolynomial.X i := by rw [hnegOne]
        _ = MvPolynomial.X i := by ring
    rw [hneg]
  unfold finiteBooleanRelationIdeal booleanPlusIdeal
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (hgen i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, hgen i⟩

theorem rootPolynomial_vanishes_on_boolean
    {n : ℕ} {C : Type*} [Fintype C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hunsat : Unsat occ clauses) :
    ∀ a : Fin n → Bool, evalBoolean a (rootPolynomial occ) = 0 := by
  intro a
  rcases hunsat a with ⟨c, hc, hfailure⟩
  have hfactor : evalBoolean a (1 + clauseFailure occ c) = 0 := by
    have hadd : evalBoolean a (1 + clauseFailure occ c) =
        1 + evalBoolean a (clauseFailure occ c) := by
      simp [evalBoolean]
    rw [hadd, hfailure]
    exact one_add_one_zmod
  have heval :
      evalBoolean a (rootPolynomial occ) =
        ∏ c : C, evalBoolean a (1 + clauseFailure occ c) := by
    simp [rootPolynomial, evalBoolean]
  rw [heval]
  exact Finset.prod_eq_zero (Finset.mem_univ c) hfactor

theorem rootPolynomial_mem_booleanIdeal
    {n : ℕ} {C : Type*} [Fintype C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hunsat : Unsat occ clauses) :
    rootPolynomial occ ∈ booleanPlusIdeal n := by
  have hmem :
      rootPolynomial occ ∈ finiteBooleanRelationIdeal n :=
    (finite_boolean_ideal_criterion (R := ZMod 2) n (rootPolynomial occ)).2
      (rootPolynomial_vanishes_on_boolean occ clauses hunsat)
  rw [← bool_relation_generators_eq]
  exact hmem

theorem one_add_clauseProduct_mem_clauseIdeal
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C) :
    1 + P06GlobalBagDP.clauseProduct
      (R := Poly n) (fun i => MvPolynomial.X i) occ clauses ∈ clauseIdeal occ := by
  classical
  induction clauses with
  | nil =>
      rw [P06GlobalBagDP.clauseProduct]
      change (1 : Poly n) + 1 ∈ clauseIdeal occ
      rw [one_add_one_poly]
      exact (clauseIdeal occ).zero_mem
  | cons c rest ih =>
      change 1 + (1 + clauseFailure occ c) *
        P06GlobalBagDP.clauseProduct
          (R := Poly n) (fun i => MvPolynomial.X i) occ rest ∈ clauseIdeal occ
      let P := P06GlobalBagDP.clauseProduct
        (R := Poly n) (fun i => MvPolynomial.X i) occ rest
      have hgen : clauseFailure occ c ∈ clauseIdeal occ :=
        Ideal.subset_span ⟨c, rfl⟩
      have hmul : clauseFailure occ c * P ∈ clauseIdeal occ :=
        Ideal.mul_mem_right P (clauseIdeal occ) hgen
      have hadd : clauseFailure occ c * P + (1 + P) ∈ clauseIdeal occ :=
        Ideal.add_mem (clauseIdeal occ) hmul ih
      convert hadd using 1 <;> ring

theorem rootPolynomial_eq_clauseProduct
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ) :
    P06GlobalBagDP.clauseProduct
        (R := Poly n) (fun i => MvPolynomial.X i) occ clauses =
      rootPolynomial occ := by
  exact P06GlobalBagDP.clauseProduct_eq_finite_product
    (R := Poly n) (C := C) (V := Fin n)
    (fun i => MvPolynomial.X i) occ clauses hnd hcomplete

theorem one_add_rootPolynomial_mem_clauseIdeal
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ) :
    1 + rootPolynomial occ ∈ clauseIdeal occ := by
  rw [← rootPolynomial_eq_clauseProduct occ clauses hnd hcomplete]
  exact one_add_clauseProduct_mem_clauseIdeal occ clauses

theorem one_mem_booleanClauseJoin
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ)
    (hunsat : Unsat occ clauses) :
    (1 : Poly n) ∈ booleanPlusIdeal n ⊔ clauseIdeal occ := by
  have hbool := rootPolynomial_mem_booleanIdeal occ clauses hunsat
  have hclause :=
    one_add_rootPolynomial_mem_clauseIdeal occ clauses hnd hcomplete
  have hsum :
      rootPolynomial occ + (1 + rootPolynomial occ) ∈
        booleanPlusIdeal n ⊔ clauseIdeal occ := by
    exact Ideal.add_mem _ (Ideal.mem_sup_left hbool)
      (Ideal.mem_sup_right hclause)
  have hcancel : rootPolynomial occ + (1 + rootPolynomial occ) = 1 := by
    calc
      rootPolynomial occ + (1 + rootPolynomial occ) =
          (rootPolynomial occ + rootPolynomial occ) + 1 := by ring
      _ = 1 := by
        have hdouble : rootPolynomial occ + rootPolynomial occ = 0 := by
          have htwo : (2 : Poly n) = 0 := by
            calc
              (2 : Poly n) = 1 + 1 := by norm_num
              _ = 0 := one_add_one_poly n
          calc
            rootPolynomial occ + rootPolynomial occ =
                (2 : Poly n) * rootPolynomial occ := by ring
            _ = 0 := by rw [htwo]; simp
        rw [hdouble]
        simp
  rw [← hcancel]
  exact hsum

theorem one_mem_span_CNF_and_boolean
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ)
    (hunsat : Unsat occ clauses) :
    (1 : Poly n) ∈ Ideal.span
      (Set.range (clauseFailure occ) ∪
        Set.range (fun i : Fin n =>
          (MvPolynomial.X i : Poly n) ^ 2 + MvPolynomial.X i)) := by
  rw [Ideal.span_union, sup_comm]
  simpa [booleanPlusIdeal, clauseIdeal] using
    one_mem_booleanClauseJoin occ clauses hnd hcomplete hunsat

end P06GlobalBagIPS


