-- Prove2me | solution 1 for AHU.ArithLB.theorem_12_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T00:25:25.72059+00:00
-- url     : https://prove2.me/submissions/f43b63c6-ae64-4f85-ae18-869a20499c0b

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
import Definitions.hex_f2.hex_bc.Def_AHU_ArithLB_ActiveMulCount
import Definitions.hex_56.hex_81.Def_AHU_ArithLB_Preconditioning
import Theorems.hex_d3.hex_61.Thm_AHU_ArithLB_lemma_12_2

open MvPolynomial AHU.ArithLB

private lemma prefixValues_eq_of_le {σ F : Type*} [CommRing F] (P : Computation σ F) :
    ∀ {k₁ k₂ : ℕ} (h₁ : k₁ ≤ P.length) (h₂ : k₂ ≤ P.length) (hle : k₁ ≤ k₂) (t : Fin k₁),
      P.prefixValues k₁ h₁ t = P.prefixValues k₂ h₂ ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩ := by
  intro k₁ k₂ h₁ h₂ hle
  induction k₂ with
  | zero =>
    intro t
    have : k₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst this
    exact Fin.elim0 t
  | succ k₂ ih =>
    intro t
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : k₁ ≤ k₂ := Nat.le_of_lt_succ hlt
      have hcast : (⟨t.val, Nat.lt_of_lt_of_le t.isLt hle⟩ : Fin (k₂ + 1)) =
          Fin.castSucc ⟨t.val, Nat.lt_of_lt_of_le t.isLt hle'⟩ := rfl
      rw [hcast, Computation.prefixValues, Fin.snoc_castSucc]
      exact ih (Nat.le_of_succ_le h₂) hle' t

private lemma prefixValues_last {σ F : Type*} [CommRing F] (P : Computation σ F)
    (k : ℕ) (hk : k < P.length) :
    P.value ⟨k, hk⟩ = (P.step ⟨k, hk⟩).value (P.prefixValues k hk.le) := by
  have h1 := prefixValues_eq_of_le P (Nat.succ_le_of_lt hk) le_rfl (Nat.succ_le_of_lt hk)
    (Fin.last k)
  calc P.value ⟨k, hk⟩
      = P.prefixValues (k + 1) (Nat.succ_le_of_lt hk) (Fin.last k) := h1.symm
    _ = (P.step ⟨k, hk⟩).value (P.prefixValues k hk.le) := by simp [Computation.prefixValues]

private lemma not_involvesSome_imp_exists_rename {F : Type*} [CommRing F] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1) ⊕ Unit) F)
    (hf : ¬ InvolvesSome (Set.range (Sum.inr : Unit → Fin (n + 1) ⊕ Unit)) f) :
    ∃ h : MvPolynomial (Fin (n + 1)) F, f = rename Sum.inl h := by
  let g : MvPolynomial (Fin (n + 1)) F :=
    MvPolynomial.aeval (Sum.elim (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) F)
      (fun _ : Unit => (0 : MvPolynomial (Fin (n + 1)) F))) f
  refine ⟨g, ?_⟩
  have hzero : ∀ m ∈ f.support, ∀ u : Unit, m (Sum.inr u) = 0 := by
    intro m hm u
    by_contra hne
    exact hf ⟨Sum.inr u, ⟨u, rfl⟩, m, hm, hne⟩
  conv_lhs => rw [MvPolynomial.as_sum f]
  dsimp only [g]
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, rename_C,
    MvPolynomial.monomial_eq]
  congr 1
  simp only [Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl ?_
  intro v hv
  rw [map_pow]
  cases v with
  | inl i => simp
  | inr u =>
    exfalso
    exact (Finsupp.mem_support_iff.mp hv) (hzero m hm u)

private noncomputable def toUniPoly {F : Type*} [CommRing F] {n : ℕ} :
    MvPolynomial (Fin (n + 1) ⊕ Unit) F →ₐ[F] Polynomial (MvPolynomial (Fin (n + 1)) F) :=
  MvPolynomial.aeval (Sum.elim (fun i => Polynomial.C (MvPolynomial.X i)) (fun _ : Unit => Polynomial.X))

private lemma toUniPoly_rename_inl {F : Type*} [CommRing F] {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) F) :
    toUniPoly (rename Sum.inl g) = Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    simp [toUniPoly, Polynomial.C_eq_algebraMap]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, map_add]
  | mul_X f i ih =>
    rw [map_mul, rename_X, map_mul, ih, map_mul]
    simp [toUniPoly]

private lemma toUniPoly_X_inr {F : Type*} [CommRing F] {n : ℕ} :
    toUniPoly (F := F) (n := n) (X (Sum.inr ())) = Polynomial.X := by
  simp [toUniPoly]

private lemma toUniPoly_eval₂ {F : Type*} [CommRing F] {n m : ℕ}
    (p : Fin (2 * m) → MvPolynomial (Fin (n + 1)) F)
    (R : Polynomial (MvPolynomial (Fin (2 * m)) F)) :
    toUniPoly (Polynomial.eval₂ ((rename Sum.inl).toRingHom.comp (MvPolynomial.aeval p).toRingHom)
      (X (Sum.inr ())) R) = R.map (MvPolynomial.aeval p).toRingHom := by
  induction R using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.eval₂_add, map_add, Polynomial.map_add, ih₁, ih₂]
  | monomial d a =>
    rw [Polynomial.eval₂_monomial, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul, map_pow, toUniPoly_rename_inl, toUniPoly_X_inr,
      Polynomial.map_monomial, Polynomial.C_mul_X_pow_eq_monomial]

private lemma toUniPoly_generalPoly {F : Type*} [CommRing F] (n : ℕ) :
    toUniPoly (generalPoly F n) =
      ∑ i : Fin (n + 1), Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ (i : ℕ) := by
  unfold generalPoly
  simp [map_sum, map_mul, map_pow, toUniPoly]

private lemma coeff_toUniPoly_generalPoly {F : Type*} [CommRing F] (n : ℕ) (i : Fin n) :
    (toUniPoly (generalPoly F n)).coeff (i.val + 1) = MvPolynomial.X i.succ := by
  rw [toUniPoly_generalPoly, Polynomial.finsetSum_coeff]
  have hterm : ∀ j : Fin (n + 1),
      ((Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (j : ℕ) :
        Polynomial (MvPolynomial (Fin (n + 1)) F)).coeff (i.val + 1)) =
        if j = i.succ then MvPolynomial.X i.succ else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases h : j = i.succ
    · subst h; simp
    · have hval : i.val + 1 ≠ j.val := by
        intro heq
        apply h
        exact Fin.ext heq.symm
      simp [h, hval]
  simp [hterm]

private lemma aeval_comp_aeval_apply {F : Type*} [CommRing F] {α β γ : Type*}
    (p : β → MvPolynomial γ F) (q : α → MvPolynomial β F) (g : MvPolynomial α F) :
    MvPolynomial.aeval p (MvPolynomial.aeval q g) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval p (q i)) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, map_add]
  | mul_X f i ih => rw [map_mul, map_mul, ih, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private lemma aeval_X_comp {F : Type*} [CommRing F] {α β : Type*}
    (f : α → β) (g : MvPolynomial α F) :
    MvPolynomial.aeval (fun i => (MvPolynomial.X (f i) : MvPolynomial β F)) g = rename f g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, map_add]
  | mul_X p i ih => rw [map_mul, ih, map_mul, MvPolynomial.aeval_X, rename_X]

private noncomputable def buildUnivPolys {F : Type*} [CommRing F] {m : ℕ}
    (γL γR : Fin m → F) (βL βR : Fin m → Fin m → F) :
    (k : ℕ) → Fin k → Polynomial (MvPolynomial (Fin (2 * m)) F)
  | 0 => Fin.elim0
  | k + 1 =>
    let prev := buildUnivPolys γL γR βL βR k
    let next : Polynomial (MvPolynomial (Fin (2 * m)) F) :=
      if hk : k < m then
        let s : Fin m := ⟨k, hk⟩
        let L := Polynomial.C (MvPolynomial.X ⟨2 * k, by omega⟩) +
          Polynomial.C (MvPolynomial.C (γL s)) * Polynomial.X +
          ∑ j : Fin k, Polynomial.C (MvPolynomial.C (βL s ⟨j.val, by omega⟩)) * prev j
        let R := Polynomial.C (MvPolynomial.X ⟨2 * k + 1, by omega⟩) +
          Polynomial.C (MvPolynomial.C (γR s)) * Polynomial.X +
          ∑ j : Fin k, Polynomial.C (MvPolynomial.C (βR s ⟨j.val, by omega⟩)) * prev j
        L * R
      else 0
    Fin.snoc (α := fun _ => Polynomial (MvPolynomial (Fin (2 * m)) F)) prev next

private lemma buildUnivPolys_eq_of_le {F : Type*} [CommRing F] {m : ℕ}
    (γL γR : Fin m → F) (βL βR : Fin m → Fin m → F) :
    ∀ {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (j : Fin k₁),
      buildUnivPolys γL γR βL βR k₁ j =
        buildUnivPolys γL γR βL βR k₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ := by
  intro k₁ k₂ hle
  induction k₂ with
  | zero =>
    intro j
    have : k₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst this
    exact Fin.elim0 j
  | succ k₂ ih =>
    intro j
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : k₁ ≤ k₂ := Nat.le_of_lt_succ hlt
      have hcast : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ : Fin (k₂ + 1)) =
          Fin.castSucc ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle'⟩ := rfl
      rw [hcast, buildUnivPolys, Fin.snoc_castSucc]
      exact ih hle' j

theorem solution {F : Type*} [Field F] (n : ℕ)
    (P : Computation (Fin (n + 1) ⊕ Unit) F)
    (hP : P.Computes (fun _ : Unit => generalPoly F n)) :
    (n : ℝ) / 2 ≤ (P.xMulCount (Set.range Sum.inr) : ℝ) := by
  classical
  let S_x : Set (Fin (n + 1) ⊕ Unit) := Set.range Sum.inr
  let isXMul : Fin P.length → Prop := fun k =>
    (P.step k).op = Op.mul ∧ (InvolvesSome S_x (P.leftValue k) ∨ InvolvesSome S_x (P.rightValue k))
  let XMulSet : Finset (Fin P.length) := Finset.univ.filter isXMul
  let m : ℕ := XMulSet.card
  have hm_eq : m = P.xMulCount S_x := rfl

  -- We prove the integer inequality n ≤ 2 * m, then cast to ℝ.
  suffices hnat : n ≤ 2 * m by
    have hreal : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
    rw [← hm_eq]
    linarith

  -- Order the x-multiplications in strictly increasing step order.
  let k_emb : Fin m ↪o Fin P.length := XMulSet.orderEmbOfFin rfl

  -- Representation invariant: every step value before k is a linear combination of
  -- rename Sum.inl g, X (inr ()), and the x-multiplication outputs strictly before k.
  let HasRep (k : ℕ) (f : MvPolynomial (Fin (n + 1) ⊕ Unit) F) : Prop :=
    ∃ (g : MvPolynomial (Fin (n + 1)) F) (γ : F) (β : Fin m → F),
      (∀ s : Fin m, k ≤ (k_emb s).val → β s = 0) ∧
      f = rename Sum.inl g + C γ * X (Sum.inr ()) + ∑ s : Fin m, C (β s) * P.value (k_emb s)

  have hrep_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ {f}, HasRep k₁ f → HasRep k₂ f := by
    intro k₁ k₂ hle f ⟨g, γ, β, hβ, hf⟩
    exact ⟨g, γ, β, fun s hs => hβ s (le_trans hle hs), hf⟩

  have hrep_add : ∀ {k f₁ f₂}, HasRep k f₁ → HasRep k f₂ → HasRep k (f₁ + f₂) := by
    rintro k f₁ f₂ ⟨g₁, γ₁, β₁, hβ₁, rfl⟩ ⟨g₂, γ₂, β₂, hβ₂, rfl⟩
    refine ⟨g₁ + g₂, γ₁ + γ₂, fun s => β₁ s + β₂ s, ?_, ?_⟩
    · intro s hs; simp [hβ₁ s hs, hβ₂ s hs]
    · simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring

  have hrep_sub : ∀ {k f₁ f₂}, HasRep k f₁ → HasRep k f₂ → HasRep k (f₁ - f₂) := by
    rintro k f₁ f₂ ⟨g₁, γ₁, β₁, hβ₁, rfl⟩ ⟨g₂, γ₂, β₂, hβ₂, rfl⟩
    refine ⟨g₁ - g₂, γ₁ - γ₂, fun s => β₁ s - β₂ s, ?_, ?_⟩
    · intro s hs; simp [hβ₁ s hs, hβ₂ s hs]
    · simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      ring

  have hprefix_rep : ∀ (k : ℕ) (hk : k ≤ P.length) (t : Fin k),
      HasRep k (P.prefixValues k hk t) := by
    intro k
    induction k with
    | zero => intro _ t; exact Fin.elim0 t
    | succ k ih =>
      intro hk t
      have hopnd : ∀ opnd : Operand (Fin (n + 1) ⊕ Unit) F k,
          HasRep k (opnd.value (P.prefixValues k (Nat.le_of_succ_le hk))) := by
        intro opnd
        cases opnd with
        | input x =>
          cases x with
          | inl i =>
            refine ⟨X i, 0, 0, fun _ _ => rfl, ?_⟩
            simp [Operand.value]
          | inr u =>
            cases u
            refine ⟨0, 1, 0, fun _ _ => rfl, ?_⟩
            simp [Operand.value]
        | const c =>
          refine ⟨C c, 0, 0, fun _ _ => rfl, ?_⟩
          simp [Operand.value]
        | var j => exact ih (Nat.le_of_succ_le hk) j
      refine Fin.lastCases ?_ ?_ t
      · simp only [Computation.prefixValues, Fin.snoc_last]
        cases hop : (P.step ⟨k, hk⟩).op
        · simp only [Step.value, hop, Op.apply]
          exact hrep_mono (Nat.le_succ k) (hrep_add (hopnd _) (hopnd _))
        · simp only [Step.value, hop, Op.apply]
          exact hrep_mono (Nat.le_succ k) (hrep_sub (hopnd _) (hopnd _))
        · by_cases hx : isXMul ⟨k, hk⟩
          · have hmem : (⟨k, hk⟩ : Fin P.length) ∈ XMulSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
            have hrange : (⟨k, hk⟩ : Fin P.length) ∈ Set.range k_emb := by
              rw [Finset.range_orderEmbOfFin]
              exact hmem
            rcases hrange with ⟨s₀, hs₀⟩
            refine ⟨0, 0, fun s => if s = s₀ then 1 else 0, ?_, ?_⟩
            · intro s hs
              have hne : s ≠ s₀ := by
                rintro rfl
                rw [hs₀] at hs
                exact Nat.not_succ_le_self k hs
              simp [hne]
            · have hval : (P.step ⟨k, hk⟩).value (P.prefixValues k (Nat.le_of_succ_le hk)) =
                  P.value ⟨k, hk⟩ := (prefixValues_last P k hk).symm
              rw [hval, ← hs₀]
              simp
          · have hnotLR : ¬ InvolvesSome S_x (P.leftValue ⟨k, hk⟩) ∧
                ¬ InvolvesSome S_x (P.rightValue ⟨k, hk⟩) := by
              have : ¬ (InvolvesSome S_x (P.leftValue ⟨k, hk⟩) ∨
                  InvolvesSome S_x (P.rightValue ⟨k, hk⟩)) := fun h => hx ⟨hop, h⟩
              exact not_or.mp this
            rcases not_involvesSome_imp_exists_rename _ hnotLR.1 with ⟨gL, hgL⟩
            rcases not_involvesSome_imp_exists_rename _ hnotLR.2 with ⟨gR, hgR⟩
            refine ⟨gL * gR, 0, 0, fun _ _ => rfl, ?_⟩
            simp only [Step.value, hop, Op.apply]
            change P.leftValue ⟨k, hk⟩ * P.rightValue ⟨k, hk⟩ = _
            rw [hgL, hgR]
            simp [map_mul]
      · intro j
        simp only [Computation.prefixValues, Fin.snoc_castSucc]
        exact hrep_mono (Nat.le_succ k) (ih (Nat.le_of_succ_le hk) j)

  -- Extract operand representations for each x-multiplication step k_emb s.
  have hopnd_rep : ∀ (k : Fin P.length),
      HasRep k.val (P.leftValue k) ∧ HasRep k.val (P.rightValue k) := by
    intro k
    have haux : ∀ opnd : Operand (Fin (n + 1) ⊕ Unit) F k.val,
        HasRep k.val (opnd.value (P.prefixValues k.val k.isLt.le)) := by
      intro opnd
      cases opnd with
      | input x =>
        cases x with
        | inl i => exact ⟨X i, 0, 0, fun _ _ => rfl, by simp [Operand.value]⟩
        | inr u => cases u; exact ⟨0, 1, 0, fun _ _ => rfl, by simp [Operand.value]⟩
      | const c => exact ⟨C c, 0, 0, fun _ _ => rfl, by simp [Operand.value]⟩
      | var j => exact hprefix_rep k.val k.isLt.le j
    exact ⟨haux _, haux _⟩

  -- Choose αL, γL, βL and αR, γR, βR for each s : Fin m.
  choose αL γL βL hβL_zero hL_eq using fun s : Fin m => (hopnd_rep (k_emb s)).1
  choose αR γR βR hβR_zero hR_eq using fun s : Fin m => (hopnd_rep (k_emb s)).2

  -- Extract representation of the output generalPoly F n.
  rcases hP () with ⟨t_out, ht_out⟩
  dsimp only at ht_out
  have hout_rep : HasRep P.length (generalPoly F n) := by
    rw [← ht_out]
    exact hprefix_rep P.length le_rfl t_out
  rcases hout_rep with ⟨α₀, γ₀, β₀, _, hout_eq⟩

  -- Define the 2m polynomials p in F[a_0, ..., a_n].
  let p : Fin (2 * m) → MvPolynomial (Fin (n + 1)) F := fun i =>
    if i.val % 2 = 0 then αL ⟨i.val / 2, by omega⟩ else αR ⟨i.val / 2, by omega⟩

  -- Define the universal polynomials Y_s ∈ (F[z_0, ..., z_{2m-1}])[x].
  let Y : Fin m → Polynomial (MvPolynomial (Fin (2 * m)) F) := buildUnivPolys γL γR βL βR m
  let Φ : Polynomial (MvPolynomial (Fin (2 * m)) F) →+* MvPolynomial (Fin (n + 1) ⊕ Unit) F :=
    Polynomial.eval₂RingHom ((rename Sum.inl).toRingHom.comp (MvPolynomial.aeval p).toRingHom)
      (X (Sum.inr ()))

  have hΦ_C : ∀ q, Φ (Polynomial.C q) = rename Sum.inl (MvPolynomial.aeval p q) := by
    intro q; simp [Φ]
  have hΦ_CC : ∀ c : F, Φ (Polynomial.C (MvPolynomial.C c)) = C c := by
    intro c; simp [Φ]
  have hΦ_X : Φ Polynomial.X = X (Sum.inr ()) := by
    simp [Φ]

  -- Prove Φ (Y s) = P.value (k_emb s) by strong induction on s.val.
  have hΦ_Y : ∀ (s : Fin m), Φ (Y s) = P.value (k_emb s) := by
    intro s
    obtain ⟨k, hk⟩ := s
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hY_eq : Y ⟨k, hk⟩ = buildUnivPolys γL γR βL βR (k + 1) (Fin.last k) := by
        exact (buildUnivPolys_eq_of_le γL γR βL βR (Nat.succ_le_of_lt hk) (Fin.last k)).symm
      rw [hY_eq, buildUnivPolys, Fin.snoc_last]
      simp only [hk, ↓reduceDIte, map_mul, map_add, map_sum, hΦ_C, hΦ_X]
      have hsum_L : ∑ j : Fin k, rename Sum.inl (MvPolynomial.aeval p (C (βL ⟨k, hk⟩ ⟨j.val, by omega⟩))) *
            Φ (buildUnivPolys γL γR βL βR k j) =
          ∑ j : Fin m, C (βL ⟨k, hk⟩ j) * P.value (k_emb j) := by
        have hstep1 : ∑ j : Fin k, rename Sum.inl (MvPolynomial.aeval p (C (βL ⟨k, hk⟩ ⟨j.val, by omega⟩))) *
              Φ (buildUnivPolys γL γR βL βR k j) =
            ∑ j : Fin k, C (βL ⟨k, hk⟩ ⟨j.val, by omega⟩) * P.value (k_emb ⟨j.val, by omega⟩) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          have hYj : buildUnivPolys γL γR βL βR k j = Y ⟨j.val, by omega⟩ :=
            buildUnivPolys_eq_of_le γL γR βL βR (Nat.le_of_lt hk) j
          rw [hYj, ih j.val j.isLt (by omega)]
          simp
        rw [hstep1]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin m => j.val < k))
          (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun (j : Fin m) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab)
          · intro j _
            exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
          · intro _ _; rfl
        · intro j _ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          have hle_emb : (k_emb ⟨k, hk⟩).val ≤ (k_emb j).val :=
            k_emb.monotone (show (⟨k, hk⟩ : Fin m) ≤ j from hj)
          rw [hβL_zero ⟨k, hk⟩ j hle_emb, map_zero, zero_mul]
      have hsum_R : ∑ j : Fin k, rename Sum.inl (MvPolynomial.aeval p (C (βR ⟨k, hk⟩ ⟨j.val, by omega⟩))) *
            Φ (buildUnivPolys γL γR βL βR k j) =
          ∑ j : Fin m, C (βR ⟨k, hk⟩ j) * P.value (k_emb j) := by
        have hstep1 : ∑ j : Fin k, rename Sum.inl (MvPolynomial.aeval p (C (βR ⟨k, hk⟩ ⟨j.val, by omega⟩))) *
              Φ (buildUnivPolys γL γR βL βR k j) =
            ∑ j : Fin k, C (βR ⟨k, hk⟩ ⟨j.val, by omega⟩) * P.value (k_emb ⟨j.val, by omega⟩) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          have hYj : buildUnivPolys γL γR βL βR k j = Y ⟨j.val, by omega⟩ :=
            buildUnivPolys_eq_of_le γL γR βL βR (Nat.le_of_lt hk) j
          rw [hYj, ih j.val j.isLt (by omega)]
          simp
        rw [hstep1]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin m => j.val < k))
          (Finset.subset_univ _)]
        · refine Finset.sum_bij (fun (j : Fin m) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hab)
          · intro j _
            exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
          · intro _ _; rfl
        · intro j _ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          have hle_emb : (k_emb ⟨k, hk⟩).val ≤ (k_emb j).val :=
            k_emb.monotone (show (⟨k, hk⟩ : Fin m) ≤ j from hj)
          rw [hβR_zero ⟨k, hk⟩ j hle_emb, map_zero, zero_mul]
      have hpL : MvPolynomial.aeval p
          (MvPolynomial.X ⟨2 * k, by omega⟩ : MvPolynomial (Fin (2 * m)) F) = αL ⟨k, hk⟩ := by
        simp only [MvPolynomial.aeval_X, p]
        have hmod : (2 * k) % 2 = 0 := by omega
        have hdiv : (⟨(2 * k) / 2, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [if_pos hmod, hdiv]
      have hpR : MvPolynomial.aeval p
          (MvPolynomial.X ⟨2 * k + 1, by omega⟩ : MvPolynomial (Fin (2 * m)) F) = αR ⟨k, hk⟩ := by
        simp only [MvPolynomial.aeval_X, p]
        have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        have hdiv : (⟨(2 * k + 1) / 2, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        rw [if_neg hmod, hdiv]
      have hC_γL : rename Sum.inl (MvPolynomial.aeval p (C (γL ⟨k, hk⟩) : MvPolynomial (Fin (2 * m)) F)) =
          (C (γL ⟨k, hk⟩) : MvPolynomial (Fin (n + 1) ⊕ Unit) F) := by simp
      have hC_γR : rename Sum.inl (MvPolynomial.aeval p (C (γR ⟨k, hk⟩) : MvPolynomial (Fin (2 * m)) F)) =
          (C (γR ⟨k, hk⟩) : MvPolynomial (Fin (n + 1) ⊕ Unit) F) := by simp
      rw [hsum_L, hsum_R, hpL, hpR, hC_γL, hC_γR, ← hL_eq ⟨k, hk⟩, ← hR_eq ⟨k, hk⟩]
      have hmem : k_emb ⟨k, hk⟩ ∈ XMulSet := Finset.orderEmbOfFin_mem XMulSet rfl ⟨k, hk⟩
      have hop_mul : (P.step (k_emb ⟨k, hk⟩)).op = Op.mul := (Finset.mem_filter.mp hmem).2.1
      have hval_k := prefixValues_last P (k_emb ⟨k, hk⟩).val (k_emb ⟨k, hk⟩).isLt
      rw [hval_k]
      simp [Step.value, hop_mul, Op.apply, Computation.leftValue, Computation.rightValue]

  -- Assemble the universal polynomial Q for the final output.
  let Q : Polynomial (MvPolynomial (Fin (2 * m)) F) :=
    Polynomial.C (MvPolynomial.C γ₀) * Polynomial.X +
      ∑ s : Fin m, Polynomial.C (MvPolynomial.C (β₀ s)) * Y s
  have hQ_eval : rename Sum.inl α₀ + Φ Q = generalPoly F n := by
    rw [hout_eq]
    simp only [Q, map_add, map_mul, map_sum, hΦ_CC, hΦ_X, hΦ_Y]
    ring

  -- Compare coefficients of x^(i+1) for i : Fin n.
  let q : Fin n → MvPolynomial (Fin (2 * m)) F := fun i => Q.coeff (i.val + 1)
  have hq_eval : ∀ i : Fin n, MvPolynomial.aeval p (q i) = MvPolynomial.X i.succ := by
    intro i
    have huni := congrArg (fun f => (toUniPoly f).coeff (i.val + 1)) hQ_eval
    rw [map_add, toUniPoly_rename_inl] at huni
    have hΦQ : toUniPoly (Φ Q) = Q.map (MvPolynomial.aeval p).toRingHom := toUniPoly_eval₂ p Q
    rw [hΦQ, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_map,
      coeff_toUniPoly_generalPoly] at huni
    exact huni

  -- Apply lemma_12_2 to rule out 2 * m < n.
  by_contra hlt
  push Not at hlt
  rcases AHU.ArithLB.lemma_12_2 q hlt with ⟨g, hg_ne, hg_zero⟩
  have hren : rename (Fin.succ : Fin n → Fin (n + 1)) g = 0 := by
    have h1 := congrArg (MvPolynomial.aeval p) hg_zero
    rw [map_zero, aeval_comp_aeval_apply] at h1
    have hcomp : (fun i : Fin n => MvPolynomial.aeval p (q i)) = fun i => MvPolynomial.X i.succ := by
      funext i; exact hq_eval i
    rw [hcomp, aeval_X_comp] at h1
    exact h1
  have hg0 : g = 0 := by
    apply MvPolynomial.rename_injective _ (Fin.succ_injective n)
    rw [hren, map_zero]
  exact hg_ne hg0
