-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P55.corollary_3_21
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T08:53:48.142576+00:00
-- url     : https://prove2.me/submissions/a67e439b-016d-4b97-ab7b-c12c9aa7fb83

import Definitions.hex_10.hex_e5.Def_QAlgorithms_Papers_Independent_Intake100_P55

open QAlgorithms.Papers.Independent.Intake100.P55
open scoped Pointwise

noncomputable section

section SubmoduleProducts

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem triple_span_le {U V W : Set A} {S : Submodule R A}
    (h : ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ W, a * b * c ∈ S) :
    Submodule.span R U * Submodule.span R V * Submodule.span R W ≤ S := by
  rw [Submodule.span_mul_span, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
  exact h a ha b hb c hc

private theorem subalgebra_product_le (B : Subalgebra R A) :
    B.toSubmodule * B.toSubmodule ≤ B.toSubmodule :=
  Submodule.mul_le.mpr fun _ ha _ hb => B.mul_mem ha hb

private theorem right_eq_product (B : Subalgebra R A) (e : A) :
    rightSpan (B : Set A) e = B.toSubmodule * Submodule.span R {e} := by
  have h : ((B.toSubmodule * Submodule.span R {e} : Submodule R A) : Set A) =
      {v | ∃ a ∈ (B : Set A), v = a * e} := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Submodule.mem_mul_span_singleton,
      Subalgebra.mem_toSubmodule, eq_comm (a := v)]
  rw [rightSpan, ← h, Submodule.span_eq]

end SubmoduleProducts

section Ordinary

variable {R : Type*} [CommRing R] (P : Ground R) (q : ℕ → R) {N : ℕ}

local notation "A" => OrdinaryAffineBMW P q false N
local notation "G" i:max => ghCrossing P q false N i false
local notation "H" i:max => ghCrossing P q false N i true
local notation "E" => ghContraction P q false N
local notation "L" => bmwLevel P q false false N
local notation "B" k:max => Subalgebra.toSubmodule (L k)
local notation "T" k:max => ({1, G k, E k} : Set A)
local notation "C" k:max => Submodule.span R (T k)
local notation "S" k:max => B k * C k * B k

private theorem crossing_inverse {i : ℕ} (hi : BMWIndex N i) : H i * G i = 1 := by
  simpa only [ghCrossing, presentation, map_mul, map_one] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.invR (P := P) (q := q) (aff := false) i hi)

private theorem crossing_inverse_right {i : ℕ} (hi : BMWIndex N i) : G i * H i = 1 := by
  simpa only [ghCrossing, presentation, map_mul, map_one] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.invL (P := P) (q := q) (aff := false) i hi)

private theorem crossing_skein {i : ℕ} (hi : BMWIndex N i) :
    H i = G i - P.z • (E i - 1) := by
  apply eq_sub_of_add_eq'
  symm
  apply sub_eq_iff_eq_add.mp
  simpa only [ghCrossing, ghContraction, presentation, Algebra.smul_def, AlgHom.commutes,
    map_mul, map_sub, map_one] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.skein (P := P) (q := q) (aff := false) i hi)

private theorem contraction_square {i : ℕ} (hi : BMWIndex N i) :
    E i * E i = (P.delta : R) • E i := by
  simpa only [ghContraction, presentation, Algebra.smul_def, AlgHom.commutes, pow_two, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.squareE (P := P) (q := q) (aff := false) i hi)

private theorem adjacent_contraction {i j : ℕ} (hi : BMWIndex N i) (hj : BMWIndex N j)
    (hij : BMWAdjacent i j) : E i * E j * E i = E i := by
  simpa only [ghContraction, presentation, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.tripleE (P := P) (q := q) (aff := false) i j hi hj hij)

private theorem adjacent_untwist {i j : ℕ} (hi : BMWIndex N i) (hj : BMWIndex N j)
    (hij : BMWAdjacent i j) : E i * G j * E i = (P.lam : R) • E i := by
  simpa only [ghContraction, ghCrossing, presentation, Algebra.smul_def, AlgHom.commutes, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.untwistNear (P := P) (q := q) (aff := false) i j hi hj hij)

private theorem tangle_left {i j : ℕ} (hi : BMWIndex N i) (hj : BMWIndex N j)
    (hij : BMWAdjacent i j) : G i * G j * E i = E j * E i := by
  simpa only [ghCrossing, ghContraction, presentation, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.tangleL (P := P) (q := q) (aff := false) i j hi hj hij)

private theorem tangle_right {i j : ℕ} (hi : BMWIndex N i) (hj : BMWIndex N j)
    (hij : BMWAdjacent i j) : E i * G j * G i = E i * E j := by
  simpa only [ghCrossing, ghContraction, presentation, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.tangleR (P := P) (q := q) (aff := false) i j hi hj hij)

private theorem crossing_untwist_left {i : ℕ} (hi : BMWIndex N i) :
    G i * E i = (↑P.lam⁻¹ : R) • E i := by
  simpa only [ghCrossing, ghContraction, presentation, Algebra.smul_def, AlgHom.commutes, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.untwistL (P := P) (q := q) (aff := false) i hi)

private theorem crossing_untwist_right {i : ℕ} (hi : BMWIndex N i) :
    E i * G i = (↑P.lam⁻¹ : R) • E i := by
  simpa only [ghCrossing, ghContraction, presentation, Algebra.smul_def, AlgHom.commutes, map_mul] using
    RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.untwistR (P := P) (q := q) (aff := false) i hi)

private theorem level_le_of {m : ℕ} (hm : m ≤ N) {D : Subalgebra R A}
    (hg : ∀ i, BMWIndex m i → G i ∈ D) (he : ∀ i, BMWIndex m i → E i ∈ D) :
    L m ≤ D := by
  apply Algebra.adjoin_le
  rintro _ (⟨i, hi, rfl | rfl | rfl⟩ | ⟨hf, _⟩)
  · exact hg i hi
  · rw [crossing_skein P q ⟨hi.1, hi.2.trans_le hm⟩]
    exact D.sub_mem (hg i hi) (D.toSubmodule.smul_mem _ (D.sub_mem (he i hi) D.one_mem))
  · exact he i hi
  · cases hf

private theorem crossing_mem_level (m i : ℕ) (hi : BMWIndex m i) (inv : Bool) :
    ghCrossing P q false N i inv ∈ L m := by
  apply Algebra.subset_adjoin
  cases inv
  · exact Or.inl ⟨i, hi, Or.inl rfl⟩
  · exact Or.inl ⟨i, hi, Or.inr (Or.inl rfl)⟩

private theorem contraction_mem_level (m i : ℕ) (hi : BMWIndex m i) : E i ∈ L m :=
  Algebra.subset_adjoin (Or.inl ⟨i, hi, Or.inr (Or.inr rfl)⟩)

private theorem level_mono {m k : ℕ} (hm : m ≤ k) : L m ≤ L k := by
  apply Algebra.adjoin_mono
  rintro a (⟨i, hi, h⟩ | ⟨hf, _⟩)
  · exact Or.inl ⟨i, ⟨hi.1, hi.2.trans_le hm⟩, h⟩
  · cases hf

private theorem level_scalar (m : ℕ) (hm : m ≤ 1) : B m = 1 := by
  have hempty : L m = ⊥ := by
    unfold bmwLevel
    rw [← Algebra.adjoin_empty R A]
    congr 1
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a (⟨i, hi, _⟩ | ⟨hf, _⟩)
    · exact (Nat.not_lt_of_ge (hi.1.trans' hm)) hi.2
    · cases hf
  ext a
  rw [Subalgebra.mem_toSubmodule, hempty, Algebra.mem_bot, Submodule.mem_one]
  rfl

private theorem distant_commute {j i : ℕ} (hi : BMWIndex N i) (hj : j + 1 ≤ i)
    {x : A} (hx : x ∈ C i) {a : A} (ha : a ∈ B j) : Commute x a := by
  refine Commute.span_left (fun y hy => ?_) x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact Commute.one_left a
  · have ha' : a ∈ Subalgebra.centralizer R ({G i} : Set A) := by
      have hiN := hi.2
      refine level_le_of P q (show j ≤ N by omega) (fun t ht => ?_) (fun t ht => ?_) ha
      all_goals
        have htj := ht.2
        apply (Subalgebra.mem_centralizer_iff R).mpr
        intro b hb
        rw [Set.mem_singleton_iff.mp hb]
      · simpa only [ghCrossing, presentation, map_mul] using
          RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.ggFar (P := P) (q := q)
            (aff := false) i t hi ⟨ht.1, by omega⟩ (Or.inr (by omega)))
      · simpa only [ghCrossing, ghContraction, presentation, map_mul] using
          RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.geFar (P := P) (q := q)
            (aff := false) i t hi ⟨ht.1, by omega⟩ (Or.inr (by omega)))
    exact ((Subalgebra.mem_centralizer_iff R).mp ha') _ rfl
  · have ha' : a ∈ Subalgebra.centralizer R ({E i} : Set A) := by
      have hiN := hi.2
      refine level_le_of P q (show j ≤ N by omega) (fun t ht => ?_) (fun t ht => ?_) ha
      all_goals
        have htj := ht.2
        apply (Subalgebra.mem_centralizer_iff R).mpr
        intro b hb
        rw [Set.mem_singleton_iff.mp hb]
      · symm
        simpa only [ghCrossing, ghContraction, presentation, map_mul] using
          RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.geFar (P := P) (q := q)
            (aff := false) t i ⟨ht.1, by omega⟩ hi (Or.inl (by omega)))
      · simpa only [ghContraction, presentation, map_mul] using
          RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.eeFar (P := P) (q := q)
            (aff := false) i t hi ⟨ht.1, by omega⟩ (Or.inr (by omega)))
    exact ((Subalgebra.mem_centralizer_iff R).mp ha') _ rfl

private theorem normal_mem {k : ℕ} {a x b : A}
    (ha : a ∈ B k) (hx : x ∈ T k) (hb : b ∈ B k) : a * x * b ∈ S k :=
  Submodule.mul_mem_mul (Submodule.mul_mem_mul ha (Submodule.subset_span hx)) hb

private theorem middle_mem (k : ℕ) {x : A} (hx : x ∈ T k) : x ∈ S k := by
  simpa only [one_mul, mul_one] using normal_mem P q (L k).one_mem hx (L k).one_mem

private theorem bottom_mem (k : ℕ) {x : A} (hx : x ∈ B k) : x ∈ S k := by
  simpa only [mul_one] using normal_mem P q hx (Set.mem_insert 1 _) (L k).one_mem

private theorem same_level_products {k : ℕ} (hk : BMWIndex N k) : C k * C k ≤ C k := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change x * y ∈ C k
  have hg : G k ∈ C k := Submodule.subset_span (by simp)
  have he : E k ∈ C k := Submodule.subset_span (by simp)
  have h1 : (1 : A) ∈ C k := Submodule.subset_span (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals try (simp only [one_mul, mul_one]; assumption)
  · have h := congrArg (fun x : A => G k * x) (crossing_skein P q hk)
    simp only [crossing_inverse_right P q hk, mul_sub, mul_smul_comm, mul_one,
      crossing_untwist_left P q hk] at h
    rw [sub_eq_iff_eq_add.mp h.symm]
    exact (C k).add_mem h1 ((C k).smul_mem _ ((C k).sub_mem ((C k).smul_mem _ he) hg))
  · rw [crossing_untwist_left P q hk]
    exact (C k).smul_mem _ he
  · rw [crossing_untwist_right P q hk]
    exact (C k).smul_mem _ he
  · rw [contraction_square P q hk]
    exact (C k).smul_mem _ he

/-- Reduce the products at two adjacent levels using the BMW relations. -/
private theorem adjacent_level_products {j : ℕ} (hj : 1 ≤ j) (hk : j + 1 < N) :
    C (j+1) * C j * C (j+1) ≤ S (j+1) := by
  have hjN : BMWIndex N j := ⟨hj, by omega⟩
  have hkN : BMWIndex N (j+1) := ⟨by omega, hk⟩
  have hkj : BMWAdjacent (j+1) j := Or.inr rfl
  have hjk : BMWAdjacent j (j+1) := Or.inl rfl
  have hg : G j ∈ B (j+1) := crossing_mem_level P q (j+1) j ⟨hj, by omega⟩ false
  have hh : H j ∈ B (j+1) := crossing_mem_level P q (j+1) j ⟨hj, by omega⟩ true
  have he : E j ∈ B (j+1) := contraction_mem_level P q (j+1) j ⟨hj, by omega⟩
  have h1 : (1 : A) ∈ B (j+1) := (L (j+1)).one_mem
  have hleft : G (j+1) * E j = H j * (E (j+1) * E j) := by
    rw [← tangle_left P q hjN hkN hjk, ← mul_assoc, ← mul_assoc, crossing_inverse P q hjN, one_mul]
  have hright : E j * G (j+1) = (E j * E (j+1)) * H j := by
    rw [← tangle_right P q hjN hkN hjk, mul_assoc, crossing_inverse_right P q hjN, mul_one]
  have hbrace : G (j+1) * E j * E (j+1) = H j * E (j+1) := by
    rw [hleft, mul_assoc, adjacent_contraction P q hkN hjN hkj]
  have hbraid : G (j+1) * G j * G (j+1) = G j * G (j+1) * G j := by
    symm
    simpa only [ghCrossing, presentation, map_mul] using
      RingQuot.mkAlgHom_rel R (OrdinaryAffineBMWRel.braid (P := P) (q := q) (aff := false) j hj hk)
  have hspan : C (j+1) ≤ S (j+1) := Submodule.span_le.mpr fun _ h => middle_mem P q _ h
  apply triple_span_le
  intro x hx y hy z hz
  have hyB : y ∈ B (j+1) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy |>.elim
      (fun h => h ▸ h1) (fun h => h.elim (fun h => h ▸ hg) (fun h => h ▸ he))
  have hpair : x * 1 * z ∈ S (j+1) := by
    rw [mul_one]
    exact hspan (same_level_products P q hkN
      (Submodule.mul_mem_mul (Submodule.subset_span hx) (Submodule.subset_span hz)))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl | rfl
  · rcases hz with rfl | rfl | rfl
    · simpa only [one_mul, mul_one] using bottom_mem P q (j+1) hyB
    · simpa only [one_mul, mul_one] using normal_mem P q hyB (by simp) h1
    · simpa only [one_mul, mul_one] using normal_mem P q hyB (by simp) h1
  · rcases hz with rfl | rfl | rfl
    · simpa only [one_mul, mul_one] using normal_mem P q h1 (by simp) hyB
    · rcases hy with rfl | rfl | rfl
      · exact hpair
      · rw [hbraid]
        exact normal_mem P q hg (by simp) hg
      · rw [hleft, mul_assoc (H j), mul_assoc (E (j+1)) (E j), hright,
          ← mul_assoc (E (j+1)) (E j * E (j+1)), ← mul_assoc (E (j+1)) (E j),
          adjacent_contraction P q hkN hjN hkj, ← mul_assoc (H j)]
        exact normal_mem P q hh (by simp) hh
    · rcases hy with rfl | rfl | rfl
      · exact hpair
      · rw [tangle_left P q hkN hjN hkj]
        simpa only [mul_one] using normal_mem P q he (by simp) h1
      · rw [hbrace]
        simpa only [mul_one] using normal_mem P q hh (by simp) h1
  · rcases hz with rfl | rfl | rfl
    · simpa only [one_mul, mul_one] using normal_mem P q h1 (by simp) hyB
    · rcases hy with rfl | rfl | rfl
      · exact hpair
      · rw [tangle_right P q hkN hjN hkj]
        simpa only [one_mul] using normal_mem P q h1 (by simp) he
      · rw [mul_assoc (E (j+1)) (E j), hright, ← mul_assoc (E (j+1)) (E j * E (j+1)),
          ← mul_assoc (E (j+1)) (E j), adjacent_contraction P q hkN hjN hkj]
        simpa only [one_mul] using normal_mem P q h1 (by simp) hh
    · rcases hy with rfl | rfl | rfl
      · exact hpair
      · rw [adjacent_untwist P q hkN hjN hkj]
        exact (S (j+1)).smul_mem _ (middle_mem P q _ (by simp))
      · rw [adjacent_contraction P q hkN hjN hkj]
        exact middle_mem P q _ (by simp)

-- This is the spanning argument used in the proof of Corollary 3.18.
/-- Proposition 3.14 applied to the generator images inside a fixed ambient algebra. -/
private theorem ordinary_bimodule_span (k : ℕ) (hk : k < N) : B (k+1) ≤ S k := by
  induction k with
  | zero =>
    rw [level_scalar P q 1 (by omega), level_scalar P q 0 (by omega), one_mul, mul_one]
    exact Submodule.one_le.mpr (Submodule.subset_span (by simp))
  | succ j ih =>
    let k := j + 1
    change B (k+1) ≤ S k
    have hkN : BMWIndex N k := ⟨by omega, hk⟩
    have h1 : (1 : A) ∈ S k := middle_mem P q k (by simp)
    have hmid : C k * B k * C k ≤ S k := by
      cases j with
      | zero =>
        rw [show k = 1 from rfl, level_scalar P q 1 (by omega), mul_one, one_mul, mul_one]
        exact same_level_products P q hkN
      | succ t =>
        have hcomm : C k * B (t+1) = B (t+1) * C k :=
          Submodule.mul_comm_of_commute fun _ hx _ ha =>
            distant_commute P q hkN (by rfl) hx ha
        have hwiden : B (t+1) ≤ B k := fun _ h => level_mono P q (Nat.le_succ _) h
        calc
          C k * B k * C k ≤ C k * S (t+1) * C k :=
            mul_le_mul_left (mul_le_mul_right (ih (Nat.lt_of_succ_lt hk)) _) _
          _ = (C k * B (t+1)) * (C (t+1) * (B (t+1) * C k)) := by
            simp only [mul_assoc]
          _ = (B (t+1) * C k) * (C (t+1) * (C k * B (t+1))) :=
            congrArg₂ (· * ·) hcomm (congrArg (C (t+1) * ·) hcomm.symm)
          _ = B (t+1) * (C k * C (t+1) * C k) * B (t+1) := by
            simp only [mul_assoc]
          _ ≤ B k * S k * B k := mul_le_mul' (mul_le_mul' hwiden
            (adjacent_level_products P q (Nat.succ_pos t) hk)) hwiden
          _ = (B k * B k) * C k * (B k * B k) := by simp only [mul_assoc]
          _ ≤ S k := mul_le_mul' (mul_le_mul_left (subalgebra_product_le (L k)) _)
            (subalgebra_product_le (L k))
    have hB : B k * B k ≤ B k := subalgebra_product_le (L k)
    have hclosed : S k * S k ≤ S k := calc
      _ = B k * (C k * (B k * B k) * C k) * B k := by simp only [mul_assoc]
      _ ≤ B k * (C k * B k * C k) * B k :=
        mul_le_mul_left (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hB _) _) _) _
      _ ≤ B k * S k * B k := mul_le_mul_left (mul_le_mul_right hmid _) _
      _ = (B k * B k) * C k * (B k * B k) := by simp only [mul_assoc]
      _ ≤ S k := mul_le_mul' (mul_le_mul_left hB _) hB
    let D := (S k).toSubalgebra h1 fun _ _ ha hb => hclosed (Submodule.mul_mem_mul ha hb)
    have hlevel : L (k+1) ≤ D := by
      refine level_le_of P q (Nat.succ_le_of_lt hk) ?_ ?_
      · intro i hi
        change G i ∈ S k
        by_cases h : i = k
        · subst i
          exact middle_mem P q k (by simp)
        · have hi' : BMWIndex k i := ⟨hi.1, by have := hi.2; omega⟩
          exact bottom_mem P q k (crossing_mem_level P q k i hi' false)
      · intro i hi
        change E i ∈ S k
        by_cases h : i = k
        · subst i
          exact middle_mem P q k (by simp)
        · have hi' : BMWIndex k i := ⟨hi.1, by have := hi.2; omega⟩
          exact bottom_mem P q k (contraction_mem_level P q k i hi')
    exact fun _ h => hlevel h

local notation "F" i:max => Submodule.span R ({E i} : Set A)

private theorem full_level : L N = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective R (OrdinaryAffineBMWRel P q false N) a
  have h : (⊤ : Subalgebra R (FreeAlgebra R (BMWGenerator false N))) ≤
      (L N).comap (presentation P q false N) := by
    rw [← FreeAlgebra.adjoin_range_ι]
    apply Algebra.adjoin_le
    rintro _ ⟨g, rfl⟩
    cases g with
    | g i inv =>
      change presentation P q false N _ ∈ L N
      simpa only [ghCrossing, bmwFreeG, dif_pos i.property] using
        crossing_mem_level P q (N := N) N i.val i.property inv
    | e i =>
      change presentation P q false N _ ∈ L N
      simpa only [ghContraction, bmwFreeE, dif_pos i.property] using
        contraction_mem_level P q (N := N) N i.val i.property
    | x i _ => exact Fin.elim0 i
  exact h (show u ∈ (⊤ : Subalgebra R (FreeAlgebra R (BMWGenerator false N))) by simp)

private theorem top_letters_mul_contraction {i : ℕ} (hi : BMWIndex N i) : C i * F i ≤ F i := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [Set.mem_singleton_iff.mp hb]
  change a * E i ∈ F i
  have he : E i ∈ F i := Submodule.subset_span (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · simpa only [one_mul] using he
  · rw [crossing_untwist_left P q hi]
    exact (F i).smul_mem _ he
  · rw [contraction_square P q hi]
    exact (F i).smul_mem _ he

/-- Reduce each product of a top letter and an adjacent lower letter acting on the contraction. -/
private theorem adjacent_letters_mul_contraction {j : ℕ} (hj : 1 ≤ j) (hk : j+1 < N) :
    C (j+1) * C j * F (j+1) ≤ B (j+1) * F (j+1) := by
  have hjN : BMWIndex N j := ⟨hj, by omega⟩
  have hkN : BMWIndex N (j+1) := ⟨by omega, hk⟩
  have hg : G j ∈ B (j+1) := crossing_mem_level P q (j+1) j ⟨hj, Nat.lt_succ_self j⟩ false
  have hh : H j ∈ B (j+1) := crossing_mem_level P q (j+1) j ⟨hj, Nat.lt_succ_self j⟩ true
  have he : E j ∈ B (j+1) := contraction_mem_level P q (j+1) j ⟨hj, Nat.lt_succ_self j⟩
  have contraction_mem : E (j+1) ∈ F (j+1) := Submodule.subset_span (by simp)
  have line_le : F (j+1) ≤ B (j+1) * F (j+1) := by
    intro a ha
    have hone : (1 : A) ∈ B (j+1) := (L (j+1)).one_mem
    simpa only [one_mul] using Submodule.mul_mem_mul hone ha
  apply triple_span_le
  intro a ha b hb c hc
  rw [Set.mem_singleton_iff.mp hc]
  have hbB : b ∈ B (j+1) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl
    · exact (L (j+1)).one_mem
    · exact hg
    · exact he
  have base : a * 1 * E (j+1) ∈ B (j+1) * F (j+1) := by
    rw [mul_one]
    exact line_le (top_letters_mul_contraction P q hkN
      (Submodule.mul_mem_mul (Submodule.subset_span ha) contraction_mem))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl
  · simpa only [one_mul] using Submodule.mul_mem_mul hbB contraction_mem
  · rcases hb with rfl | rfl | rfl
    · exact base
    · rw [tangle_left P q hkN hjN (Or.inr rfl)]
      exact Submodule.mul_mem_mul he contraction_mem
    · have slide : G (j+1) * E j = H j * (E (j+1) * E j) := by
        rw [← tangle_left P q hjN hkN (Or.inl rfl), ← mul_assoc, ← mul_assoc,
          crossing_inverse P q hjN, one_mul]
      rw [slide, mul_assoc, adjacent_contraction P q hkN hjN (Or.inr rfl)]
      exact Submodule.mul_mem_mul hh contraction_mem
  · rcases hb with rfl | rfl | rfl
    · exact base
    · rw [adjacent_untwist P q hkN hjN (Or.inr rfl)]
      exact line_le ((F (j+1)).smul_mem _ contraction_mem)
    · rw [adjacent_contraction P q hkN hjN (Or.inr rfl)]
      exact line_le contraction_mem

private theorem ordinary_right (k : ℕ) (hk : 1 ≤ k) (hN : k < N) :
    B (k+1) * F k = B k * F k := by
  have hmid : C k * B k * F k ≤ B k * F k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    cases j with
    | zero =>
      rw [level_scalar P q 1 le_rfl, mul_one, one_mul]
      exact top_letters_mul_contraction P q ⟨hk, hN⟩
    | succ j =>
      have hi : BMWIndex N (j+2) := ⟨hk, hN⟩
      have hline : F (j+2) ≤ C (j+2) := Submodule.span_mono (by simp)
      have hcomm : C (j+2) * B (j+1) = B (j+1) * C (j+2) :=
        Submodule.mul_comm_of_commute fun _ ha _ hb => distant_commute P q hi le_rfl ha hb
      have hcommF : F (j+2) * B (j+1) = B (j+1) * F (j+2) :=
        Submodule.mul_comm_of_commute fun _ ha _ hb => distant_commute P q hi le_rfl (hline ha) hb
      have hwiden : B (j+1) ≤ B (j+2) := fun _ h => level_mono P q (Nat.le_succ _) h
      calc
        _ ≤ C (j+2) * S (j+1) * F (j+2) :=
          mul_le_mul_left (mul_le_mul_right (ordinary_bimodule_span P q (j+1) (by omega)) _) _
        _ = (C (j+2) * B (j+1)) * (C (j+1) * (B (j+1) * F (j+2))) := by
          simp only [mul_assoc]
        _ = (B (j+1) * C (j+2)) * (C (j+1) * (F (j+2) * B (j+1))) := by
          rw [hcomm, hcommF]
        _ = B (j+1) * (C (j+2) * C (j+1) * F (j+2)) * B (j+1) := by
          simp only [mul_assoc]
        _ ≤ B (j+1) * (B (j+2) * F (j+2)) * B (j+1) :=
          mul_le_mul_left (mul_le_mul_right (adjacent_letters_mul_contraction P q (by omega) hN) _) _
        _ = (B (j+1) * B (j+2) * B (j+1)) * F (j+2) := by
          rw [mul_assoc (B (j+1)), mul_assoc (B (j+1)), mul_assoc (B (j+2)),
            hcommF, ← mul_assoc (B (j+2)), ← mul_assoc (B (j+1))]
        _ ≤ B (j+2) * F (j+2) := by
          refine mul_le_mul_left ?_ _
          exact (mul_le_mul' ((mul_le_mul_left hwiden _).trans (subalgebra_product_le (L (j+2))))
            hwiden).trans (subalgebra_product_le (L (j+2)))
  apply le_antisymm
  · calc
      _ ≤ S k * F k := mul_le_mul_left (ordinary_bimodule_span P q k hN) _
      _ = B k * (C k * B k * F k) := by simp only [mul_assoc]
      _ ≤ B k * (B k * F k) := mul_le_mul_right hmid _
      _ = (B k * B k) * F k := (mul_assoc _ _ _).symm
      _ ≤ B k * F k := mul_le_mul_left (subalgebra_product_le (L k)) _
  · exact mul_le_mul_left (fun _ h => level_mono P q (Nat.le_succ k) h) _

end Ordinary

variable {R : Type*} [CommRing R] (P : Ground R) (q : ℕ → R)

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    rightSpan (R := R) (Set.univ : Set (OrdinaryAffineBMW P q false (n+1))) (ghContraction P q false (n+1) n) =
    rightSpan (R := R) (bmwLevel P q false false (n+1) n : Set (OrdinaryAffineBMW P q false (n+1)))
      (ghContraction P q false (n+1) n) := by
  have hfull : bmwLevel P q false false (n+1) (n+1) = ⊤ := full_level P q
  have hset : (Set.univ : Set (OrdinaryAffineBMW P q false (n+1))) =
      (bmwLevel P q false false (n+1) (n+1) : Set (OrdinaryAffineBMW P q false (n+1))) := by
    simp [hfull]
  rw [hset, right_eq_product, right_eq_product]
  exact ordinary_right P q n hn (Nat.lt_succ_self n)
