-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_koszul_exact
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:55:59.47113+00:00
-- url     : https://prove2.me/submissions/54c491b7-8086-47f1-b096-61cd2ed5d7f4

import Definitions.hex_c0.hex_8d.Def_HodgeComputerFPT_ResidueLaw_Koszul

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace FptResidueLaw

universe u v

section KoszulComplexProof

variable {S : Type u} [CommRing S]

/-- Functorial action of an `S`-linear map `φ : M →ₗ[S] N` on `KoszulObj fs`. -/
def koszulMap : (fs : List S) → {M N : Type v} → [AddCommGroup M] → [Module S M] →
    [AddCommGroup N] → [Module S N] → (φ : M →ₗ[S] N) →
    (q : ℕ) → KoszulObj fs M q →ₗ[S] KoszulObj fs N q
  | [], _, _, _, _, _, _, φ, 0 => φ
  | [], _, _, _, _, _, _, _, _ + 1 => 0
  | _ :: fs, _, _, _, _, _, _, φ, 0 => koszulMap fs φ 0
  | _ :: fs, _, _, _, _, _, _, φ, q + 1 =>
    { toFun := fun xy => (koszulMap fs φ (q + 1) xy.1, koszulMap fs φ q xy.2)
      map_add' := fun x y => Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)
      map_smul' := fun s x => Prod.ext (map_smul _ s x.1) (map_smul _ s x.2) }

lemma koszulMap_comm (fs : List S) {M N : Type v} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (φ : M →ₗ[S] N) :
    ∀ (q : ℕ) (x : KoszulObj fs M q),
      koszulD fs N q (koszulMap fs φ q x) = koszulMap fs φ (q + 1) (koszulD fs M q x) := by
  induction fs with
  | nil => intro q x; rfl
  | cons g fs ih =>
    intro q x
    cases q with
    | zero =>
      exact Prod.ext (ih 0 x) (map_smul (koszulMap fs φ 0) g x).symm
    | succ q' =>
      refine Prod.ext (ih (q' + 1) x.1) ?_
      change g • koszulMap fs φ (q' + 1) x.1 - koszulD fs N q' (koszulMap fs φ q' x.2) =
        koszulMap fs φ (q' + 1) (g • x.1 - koszulD fs M q' x.2)
      rw [ih q' x.2, map_sub, map_smul]

lemma koszulMap_comp (fs : List S) {M N P : Type v} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    (ψ : N →ₗ[S] P) (φ : M →ₗ[S] N) :
    ∀ (q : ℕ) (x : KoszulObj fs M q),
      koszulMap fs ψ q (koszulMap fs φ q x) = koszulMap fs (ψ.comp φ) q x := by
  induction fs with
  | nil =>
    intro q x; cases q with
    | zero => rfl
    | succ _ => rfl
  | cons a tl ih =>
    intro q x; cases q with
    | zero => exact ih 0 x
    | succ q' => exact Prod.ext (ih (q' + 1) x.1) (ih q' x.2)

lemma koszulMap_id (fs : List S) (M : Type v) [AddCommGroup M] [Module S M] :
    ∀ (q : ℕ) (x : KoszulObj fs M q), koszulMap fs (LinearMap.id (R := S) (M := M)) q x = x := by
  induction fs with
  | nil =>
    intro q x; cases q with
    | zero => rfl
    | succ _ => rfl
  | cons a tl ih =>
    intro q x; cases q with
    | zero => exact ih 0 x
    | succ q' => exact Prod.ext (ih (q' + 1) x.1) (ih q' x.2)

lemma koszulMap_smul_id (fs : List S) (M : Type v) [AddCommGroup M] [Module S M] (g : S) :
    ∀ (q : ℕ) (x : KoszulObj fs M q),
      koszulMap fs (g • (LinearMap.id (R := S) (M := M))) q x = g • x := by
  induction fs with
  | nil =>
    intro q x; cases q with
    | zero => rfl
    | succ _ => rfl
  | cons a fs ih =>
    intro q x; cases q with
    | zero => exact ih 0 x
    | succ q' => exact Prod.ext (ih (q' + 1) x.1) (ih q' x.2)

/-- If `g : S` is `M`-regular, then `g • ·` is injective on `KoszulObj fs M q` for all `q`. -/
lemma koszul_smul_injective (fs : List S) {M : Type v} [AddCommGroup M] [Module S M]
    {g : S} (hg : ∀ m : M, g • m = 0 → m = 0) :
    ∀ (q : ℕ) (x : KoszulObj fs M q), g • x = 0 → x = 0 := by
  induction fs with
  | nil =>
    intro q x hx; cases q with
    | zero => exact hg x hx
    | succ _ => rfl
  | cons a fs ih =>
    intro q x hx; cases q with
    | zero => exact ih 0 x hx
    | succ q' =>
      exact Prod.ext (ih (q' + 1) x.1 (congrArg Prod.fst hx)) (ih q' x.2 (congrArg Prod.snd hx))

/-- If `π : M →ₗ[S] Q` is surjective with kernel `g • M`, then `koszulMap fs π q` is surjective
with kernel `g • KoszulObj fs M q`! -/
lemma koszulMap_surj_and_ker (fs : List S) {M Q : Type v} [AddCommGroup M] [Module S M]
    [AddCommGroup Q] [Module S Q] (π : M →ₗ[S] Q) (g : S)
    (hsurj : Function.Surjective π) (hker : ∀ m : M, π m = 0 → ∃ m' : M, g • m' = m) :
    ∀ q : ℕ, Function.Surjective (koszulMap fs π q) ∧
      ∀ x : KoszulObj fs M q, koszulMap fs π q x = 0 → ∃ y : KoszulObj fs M q, g • y = x := by
  induction fs with
  | nil =>
    intro q; cases q with
    | zero => exact ⟨hsurj, hker⟩
    | succ _ => exact ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ _ => ⟨PUnit.unit, rfl⟩⟩
  | cons a fs ih =>
    intro q; cases q with
    | zero => exact ih 0
    | succ q' =>
      obtain ⟨hs1, hk1⟩ := ih (q' + 1)
      obtain ⟨hs2, hk2⟩ := ih q'
      refine ⟨fun ⟨u, v⟩ => ?_, fun ⟨x, y⟩ hxy => ?_⟩
      · obtain ⟨x, hx⟩ := hs1 u
        obtain ⟨y, hy⟩ := hs2 v
        exact ⟨(x, y), Prod.ext hx hy⟩
      · obtain ⟨x', hx'⟩ := hk1 x (congrArg Prod.fst hxy)
        obtain ⟨y', hy'⟩ := hk2 y (congrArg Prod.snd hxy)
        exact ⟨(x', y'), Prod.ext hx' hy'⟩

/-- **Null-Homotopy Lemma:** For every `g ∈ Ideal.span {a | a ∈ fs}`, multiplication by `g` on
`KoszulObj fs M` is null-homotopic! -/
theorem koszul_mul_nullHomotopic (fs : List S) (M : Type v) [AddCommGroup M] [Module S M]
    {g : S} (hg : g ∈ Ideal.span {a : S | a ∈ fs}) :
    ∃ h : ∀ q : ℕ, KoszulObj fs M (q + 1) →ₗ[S] KoszulObj fs M q,
      (∀ x : KoszulObj fs M 0, h 0 (koszulD fs M 0 x) = g • x) ∧
      (∀ (q : ℕ) (x : KoszulObj fs M (q + 1)),
        koszulD fs M q (h q x) + h (q + 1) (koszulD fs M (q + 1) x) = g • x) := by
  -- First prove for every generator `a ∈ fs` by induction on `fs`!
  have hgen : ∀ (l : List S) (a : S), a ∈ l →
      ∃ h : ∀ q : ℕ, KoszulObj l M (q + 1) →ₗ[S] KoszulObj l M q,
        (∀ x : KoszulObj l M 0, h 0 (koszulD l M 0 x) = a • x) ∧
        (∀ (q : ℕ) (x : KoszulObj l M (q + 1)),
          koszulD l M q (h q x) + h (q + 1) (koszulD l M (q + 1) x) = a • x) := by
    intro l
    induction l with
    | nil => intro a ha; cases ha
    | cons b tl ih =>
      intro a ha
      rw [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · -- Head generator `b`: `h 0 (x, y) = y`, `h (q + 1) (x, y) = (y, 0)`!
        refine ⟨fun q => match q with
          | 0 =>
            { toFun := fun xy => xy.2
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          | q' + 1 =>
            { toFun := fun xy => (xy.2, 0)
              map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
              map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm },
          fun _ => rfl, fun q xy => ?_⟩
        cases q with
        | zero =>
          refine Prod.ext ?_ ?_
          · change koszulD tl M 0 xy.2 + (a • xy.1 - koszulD tl M 0 xy.2) = a • xy.1
            abel
          · change a • xy.2 + 0 = a • xy.2
            exact add_zero _
        | succ q' =>
          refine Prod.ext ?_ ?_
          · change koszulD tl M (q' + 1) xy.2 + (a • xy.1 - koszulD tl M (q' + 1) xy.2) = a • xy.1
            abel
          · change (a • xy.2 - koszulD tl M q' 0) + 0 = a • xy.2
            rw [map_zero, sub_zero, add_zero]
      · -- Tail generator `a ∈ tl`: lift homotopy `h'` via `(x, y) ↦ (h' x, -h' y)`!
        obtain ⟨h', h'0, h'succ⟩ := ih a hmem
        refine ⟨fun q => match q with
          | 0 =>
            { toFun := fun xy => h' 0 xy.1
              map_add' := fun _ _ => map_add _ _ _
              map_smul' := fun _ _ => map_smul _ _ _ }
          | q' + 1 =>
            { toFun := fun xy => (h' (q' + 1) xy.1, -(h' q' xy.2))
              map_add' := fun (x₁, x₂) (y₁, y₂) => Prod.ext (map_add _ x₁ y₁) (by
                change -(h' q' (x₂ + y₂)) = -(h' q' x₂) + -(h' q' y₂)
                rw [map_add, neg_add])
              map_smul' := fun s (x₁, x₂) => Prod.ext (map_smul _ s x₁) (by
                change -(h' q' (s • x₂)) = s • -(h' q' x₂)
                rw [map_smul, smul_neg]) },
          fun x => h'0 x, fun q xy => ?_⟩
        cases q with
        | zero =>
          refine Prod.ext (h'succ 0 xy.1) ?_
          change b • h' 0 xy.1 + -(h' 0 (b • xy.1 - koszulD tl M 0 xy.2)) = a • xy.2
          rw [map_sub, map_smul, h'0 xy.2]
          abel
        | succ q' =>
          refine Prod.ext (h'succ (q' + 1) xy.1) ?_
          change (b • h' (q' + 1) xy.1 - koszulD tl M q' (-(h' q' xy.2))) +
              -(h' (q' + 1) (b • xy.1 - koszulD tl M (q' + 1) xy.2)) = a • xy.2
          rw [map_neg, map_sub, map_smul, ← h'succ q' xy.2]
          abel
  -- Close under ideal operations (`0`, `+`, `s • ·`)!
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · intro a ha; exact hgen fs a ha
  · exact ⟨fun _ => 0, fun x => by simp, fun q x => by simp⟩
  · rintro g₁ g₂ _ _ ⟨h₁, h₁0, h₁s⟩ ⟨h₂, h₂0, h₂s⟩
    refine ⟨fun q => h₁ q + h₂ q, fun x => ?_, fun q x => ?_⟩
    · simp only [LinearMap.add_apply, h₁0, h₂0, add_smul]
    · simp only [LinearMap.add_apply, map_add, add_smul]
      rw [← h₁s q x, ← h₂s q x]; abel
  · rintro s g₁ _ ⟨h₁, h₁0, h₁s⟩
    refine ⟨fun q => s • h₁ q, fun x => ?_, fun q x => ?_⟩
    · simp only [LinearMap.smul_apply, h₁0, smul_eq_mul, mul_smul]
    · simp only [LinearMap.smul_apply, map_smul, ← smul_add, h₁s q x, smul_eq_mul, mul_smul]

/-- **Elementary Exactness Step (`Koszul` Regular-Element Lift):**
If `g ∈ Ideal.span {a | a ∈ fs}` is `M`-regular and `π : M →ₗ[S] Q` is surjective with kernel
`g • M`, then:
1. `ker (koszulD fs M 0) = 0`, and
2. exactness on `Q` in degree `q` implies exactness on `M` in degree `q + 1`! -/
theorem koszul_exact_of_regular_mem (fs : List S) {M : Type v} [AddCommGroup M] [Module S M]
    {g : S} (hg_mem : g ∈ Ideal.span {a : S | a ∈ fs}) (hg_reg : ∀ m : M, g • m = 0 → m = 0) :
    (∀ x : KoszulObj fs M 0, koszulD fs M 0 x = 0 → x = 0) ∧
    (∀ {Q : Type v} [AddCommGroup Q] [Module S Q] (π : M →ₗ[S] Q),
      Function.Surjective π → (∀ m : M, π m = 0 ↔ ∃ m' : M, g • m' = m) →
      (∀ z : KoszulObj fs Q 0, koszulD fs Q 0 z = 0 → z = 0) →
      ∀ x : KoszulObj fs M 1, koszulD fs M 1 x = 0 →
        ∃ y : KoszulObj fs M 0, koszulD fs M 0 y = x) ∧
    (∀ (k : ℕ) {Q : Type v} [AddCommGroup Q] [Module S Q] (π : M →ₗ[S] Q),
      Function.Surjective π → (∀ m : M, π m = 0 ↔ ∃ m' : M, g • m' = m) →
      (∀ z : KoszulObj fs Q (k + 1), koszulD fs Q (k + 1) z = 0 →
        ∃ w : KoszulObj fs Q k, koszulD fs Q k w = z) →
      ∀ x : KoszulObj fs M (k + 2), koszulD fs M (k + 2) x = 0 →
        ∃ y : KoszulObj fs M (k + 1), koszulD fs M (k + 1) y = x) := by
  obtain ⟨h, h0, hs⟩ := koszul_mul_nullHomotopic fs M hg_mem
  have hπg : ∀ {Q : Type v} [AddCommGroup Q] [Module S Q] (π : M →ₗ[S] Q),
      (∀ m : M, π m = 0 ↔ ∃ m' : M, g • m' = m) →
      ∀ (q : ℕ) (t : KoszulObj fs M q), koszulMap fs π q (g • t) = 0 := by
    intro Q _ _ π hker
    have h0' : ∀ m : M, π (g • m) = 0 := fun m => (hker (g • m)).mpr ⟨m, rfl⟩
    clear hg_mem hg_reg h h0 hs hker
    induction fs with
    | nil =>
      intro q t; cases q with
      | zero => exact h0' t
      | succ _ => rfl
    | cons a tl ih =>
      intro q t; cases q with
      | zero => exact ih 0 t
      | succ q' => exact Prod.ext (ih (q' + 1) t.1) (ih q' t.2)
  refine ⟨?_, ?_, ?_⟩
  · -- Degree 0:
    intro x hx
    apply koszul_smul_injective fs hg_reg 0 x
    rw [← h0 x, hx, map_zero]
  · -- Degree 1 from Degree 0 on `Q`:
    intro Q _ _ π hsurj hker hexQ0 x hx
    have hgx : koszulD fs M 0 (h 0 x) = g • x := by
      have h1 := hs 0 x
      rw [hx, map_zero, add_zero] at h1
      exact h1
    have hπd : koszulD fs Q 0 (koszulMap fs π 0 (h 0 x)) = 0 := by
      rw [koszulMap_comm, hgx, hπg π hker 1 x]
    have hπ0 : koszulMap fs π 0 (h 0 x) = 0 := hexQ0 _ hπd
    obtain ⟨y, hy⟩ := (koszulMap_surj_and_ker fs π g hsurj (fun m => (hker m).mp) 0).2 (h 0 x) hπ0
    refine ⟨y, ?_⟩
    have hsub : g • (koszulD fs M 0 y - x) = 0 := by
      rw [smul_sub, ← map_smul, hy, hgx, sub_self]
    exact eq_of_sub_eq_zero (koszul_smul_injective fs hg_reg 1 _ hsub)
  · -- Degree `k + 2` from Degree `k + 1` on `Q`:
    intro k Q _ _ π hsurj hker hexQ x hx
    have hgx : koszulD fs M (k + 1) (h (k + 1) x) = g • x := by
      have h1 := hs (k + 1) x
      rw [hx, map_zero, add_zero] at h1
      exact h1
    have hπd : koszulD fs Q (k + 1) (koszulMap fs π (k + 1) (h (k + 1) x)) = 0 := by
      rw [koszulMap_comm, hgx, hπg π hker (k + 2) x]
    obtain ⟨wQ, hwQ⟩ := hexQ _ hπd
    obtain ⟨z, rfl⟩ := (koszulMap_surj_and_ker fs π g hsurj (fun m => (hker m).mp) k).1 wQ
    have hπdiff : koszulMap fs π (k + 1) (h (k + 1) x - koszulD fs M k z) = 0 := by
      rw [map_sub, ← koszulMap_comm, hwQ, sub_self]
    obtain ⟨y, hy⟩ :=
      (koszulMap_surj_and_ker fs π g hsurj (fun m => (hker m).mp) (k + 1)).2 _ hπdiff
    refine ⟨y, ?_⟩
    have hsub : g • (koszulD fs M (k + 1) y - x) = 0 := by
      rw [smul_sub, ← map_smul, hy, map_sub, koszulD_comp, sub_zero, hgx, sub_self]
    exact eq_of_sub_eq_zero (koszul_smul_injective fs hg_reg (k + 2) _ hsub)

end KoszulComplexProof

/-! ## Part 2: Four-Variable Polynomial Koszul Exactness & Graded Hilbert Series -/

section FourVarKoszul

variable {R : Type u} [CommRing R]

/-- Ideal `I_k(D) = (X_0^D, …, X_{k-1}^D)` in `R[X_0, X_1, X_2, X_3]`. -/
def powerPrefixIdeal (R : Type u) [CommRing R] (D k : ℕ) : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span { p | ∃ i : Fin 4, i.1 < k ∧ p = (MvPolynomial.X i) ^ D }

/-- Exact coefficient characterization of `p ∈ powerPrefixIdeal R D k`:
`p` lies in `(X_0^D, …, X_{k-1}^D)` iff every monomial `e` in `p.support` has `e i ≥ D` for some
`i < k`! (Proved in 15 lines for ANY commutative ring `R`!) -/
lemma mem_powerPrefixIdeal_iff (D k : ℕ) (p : MvPolynomial (Fin 4) R) :
    p ∈ powerPrefixIdeal R D k ↔
      ∀ e : Fin 4 →₀ ℕ, (∀ i : Fin 4, i.1 < k → e i < D) → p.coeff e = 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, hi, rfl⟩ e he
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exfalso
        have hlt := he i hi
        have heq : e i = D := by rw [← h, Finsupp.single_eq_same]
        omega
      · rfl
    · intro e _; simp
    · intro a b _ _ ha hb e he
      rw [MvPolynomial.coeff_add, ha e he, hb e he, add_zero]
    · intro q a _ ha e he
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      have hle : ∀ i : Fin 4, i.1 < k → ab.2 i < D := fun i hi => by
        have hsum : ab.1 i + ab.2 i = e i := by rw [← Finsupp.add_apply, hab]
        have := he i hi
        omega
      rw [ha ab.2 hle, mul_zero]
  · intro hzero
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun e he => ?_
    have hne : p.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have hex : ∃ i : Fin 4, i.1 < k ∧ D ≤ e i := by
      by_contra hall
      push Not at hall
      exact hne (hzero e hall)
    obtain ⟨i, hi, hle⟩ := hex
    have hmon : MvPolynomial.monomial e (p.coeff e) =
        MvPolynomial.monomial (e - Finsupp.single i D) (p.coeff e) * (MvPolynomial.X i) ^ D := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      refine congrArg (fun t => MvPolynomial.monomial t (p.coeff e)) ?_
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hji : i = j
      · subst hji; simp [Nat.sub_add_cancel hle]
      · simp [hji]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

/-- For `j : Fin 4`, `(X j)^D` is a non-zero-divisor on `S ⧸ powerPrefixIdeal R D j.1`! -/
lemma X_pow_regular_mod_powerPrefix (D : ℕ) (j : Fin 4) :
    ∀ m : MvPolynomial (Fin 4) R ⧸ powerPrefixIdeal R D j.1,
      ((MvPolynomial.X j) ^ D : MvPolynomial (Fin 4) R) • m = 0 → m = 0 := by
  intro m hm
  induction m using Quotient.inductionOn' with | _ p =>
  change Ideal.Quotient.mk (powerPrefixIdeal R D j.1) ((MvPolynomial.X j) ^ D * p) = 0 at hm
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_powerPrefixIdeal_iff] at hm
  change Ideal.Quotient.mk (powerPrefixIdeal R D j.1) p = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_powerPrefixIdeal_iff]
  intro e he
  have hlt : ∀ i : Fin 4, i.1 < j.1 → (e + Finsupp.single j D) i < D := fun i hi => by
    have hij : j ≠ i := fun h => by subst h; omega
    simp only [Finsupp.add_apply, Finsupp.single_apply, hij, ↓reduceIte, add_zero]
    exact he i hi
  have h0 := hm (e + Finsupp.single j D) hlt
  have hmul : (((MvPolynomial.X j) ^ D : MvPolynomial (Fin 4) R) * p).coeff (e + Finsupp.single j D) =
      p.coeff e := by
    rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_mul_monomial, mul_one]
  rwa [hmul] at h0

/-- The canonical quotient map `S ⧸ I_j(D) → S ⧸ I_{j+1}(D)` is surjective with kernel `(X j)^D • ·`! -/
lemma powerPrefix_quotient_step (D : ℕ) (j : Fin 4) :
    let I0 := powerPrefixIdeal R D j.1
    let I1 := powerPrefixIdeal R D (j.1 + 1)
    let π : (MvPolynomial (Fin 4) R ⧸ I0) →ₗ[MvPolynomial (Fin 4) R]
        (MvPolynomial (Fin 4) R ⧸ I1) :=
      Submodule.factor (show I0 ≤ I1 from Ideal.span_mono fun _ ⟨i, hi, hp⟩ =>
        ⟨i, Nat.lt_succ_of_lt hi, hp⟩)
    Function.Surjective π ∧
    ∀ m, π m = 0 ↔ ∃ m', ((MvPolynomial.X j) ^ D : MvPolynomial (Fin 4) R) • m' = m := by
  intro I0 I1 π
  refine ⟨Submodule.factor_surjective _, fun m => ?_⟩
  induction m using Quotient.inductionOn' with | _ p =>
  constructor
  · intro hp
    change Ideal.Quotient.mk I1 p = 0 at hp
    rw [Ideal.Quotient.eq_zero_iff_mem] at hp
    -- Decompose `p = q0 + (X j)^D * q1` where `q0 ∈ I0`:
    let q0 : MvPolynomial (Fin 4) R :=
      ∑ e ∈ p.support.filter (fun e => e j < D), MvPolynomial.monomial e (p.coeff e)
    let q1 : MvPolynomial (Fin 4) R :=
      ∑ e ∈ p.support.filter (fun e => D ≤ e j),
        MvPolynomial.monomial (e - Finsupp.single j D) (p.coeff e)
    have hp_decomp : p = q0 + (MvPolynomial.X j) ^ D * q1 := by
      conv_lhs => rw [p.as_sum]
      rw [← Finset.sum_filter_add_sum_filter_not p.support (fun e => e j < D), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr (by ext e; simp [not_lt]) fun e he => ?_
      rw [Finset.mem_filter] at he
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      refine congrArg (fun t => MvPolynomial.monomial t (p.coeff e)) ?_
      ext i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij; simp [Nat.add_sub_of_le he.2]
      · simp [hij]
    have hq0_mem : q0 ∈ I0 := by
      rw [mem_powerPrefixIdeal_iff] at hp ⊢
      intro e he
      have hcoeff : q0.coeff e = if e ∈ p.support ∧ e j < D then p.coeff e else 0 := by
        dsimp only [q0]
        rw [MvPolynomial.coeff_sum]
        by_cases hm : e ∈ p.support.filter (fun t => t j < D)
        · rw [Finset.sum_eq_single e]
          · rw [Finset.mem_filter] at hm; simp [hm]
          · intro b _ hbe; simp [MvPolynomial.coeff_monomial, hbe]
          · intro h; exact absurd hm h
        · rw [Finset.sum_eq_zero]
          · rw [Finset.mem_filter] at hm; exact (ite_eq_right_iff.mpr fun h => absurd h hm).symm
          · intro b hb; have hbe : b ≠ e := fun h => hm (h ▸ hb)
            simp [MvPolynomial.coeff_monomial, hbe]
      rw [hcoeff]
      split_ifs with h
      · exact hp e (fun i hi => by
          by_cases hij : i.1 < j.1
          · exact he i hij
          · have heq : i = j := Fin.ext (by omega)
            subst heq; exact h.2)
      · rfl
    refine ⟨Ideal.Quotient.mk I0 q1, ?_⟩
    change Ideal.Quotient.mk I0 ((MvPolynomial.X j) ^ D * q1) = Ideal.Quotient.mk I0 p
    rw [hp_decomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq0_mem, zero_add]
  · rintro ⟨m', hm'⟩
    rw [← hm']
    induction m' using Quotient.inductionOn' with | _ q =>
    change Ideal.Quotient.mk I1 ((MvPolynomial.X j) ^ D * q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right q I1 (Ideal.subset_span ⟨j, Nat.lt_succ_self j.1, rfl⟩)

/-- **Four-Variable Koszul Exactness Theorem (over ANY commutative ring `R`!):**
Given `f : Fin 4 → R[X_0, X_1, X_2, X_3]` and `D : ℕ` with `∀ j, X_j^D ∈ Ideal.span (Set.range f)`,
the Koszul complex `KoszulObj [f 0, f 1, f 2, f 3] S` is **exact in degrees `0, 1, 2, 3`**! -/
theorem koszul_exact_of_powers_mem (f : Fin 4 → MvPolynomial (Fin 4) R) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f)) :
    let fs := [f 0, f 1, f 2, f 3]
    let S := MvPolynomial (Fin 4) R
    (∀ x : KoszulObj fs S 0, koszulD fs S 0 x = 0 → x = 0) ∧
    (∀ x : KoszulObj fs S 1, koszulD fs S 1 x = 0 →
      ∃ y : KoszulObj fs S 0, koszulD fs S 0 y = x) ∧
    (∀ x : KoszulObj fs S 2, koszulD fs S 2 x = 0 →
      ∃ y : KoszulObj fs S 1, koszulD fs S 1 y = x) ∧
    (∀ x : KoszulObj fs S 3, koszulD fs S 3 x = 0 →
      ∃ y : KoszulObj fs S 2, koszulD fs S 2 y = x) := by
  intro fs S
  have hspan_eq : Ideal.span (Set.range f) = Ideal.span {a : S | a ∈ fs} := by
    congr 1; ext a
    simp only [Set.mem_range, fs, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hmem : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span {a : S | a ∈ fs} := fun j =>
    hspan_eq ▸ hpow j
  -- Climb the 4-step regular sequence `M_3 → M_2 → M_1 → M_0 ≃ S`!
  let M0 := S ⧸ powerPrefixIdeal R D 0
  have h3_0 := (koszul_exact_of_regular_mem fs (hmem 3) (X_pow_regular_mod_powerPrefix D 3)).1
  have h2 := koszul_exact_of_regular_mem fs (hmem 2) (X_pow_regular_mod_powerPrefix D 2)
  have h2_0 := h2.1
  have h2_1 := h2.2.1 _ (powerPrefix_quotient_step D 2).1 (powerPrefix_quotient_step D 2).2 h3_0
  have h1 := koszul_exact_of_regular_mem fs (hmem 1) (X_pow_regular_mod_powerPrefix D 1)
  have h1_0 := h1.1
  have h1_1 := h1.2.1 _ (powerPrefix_quotient_step D 1).1 (powerPrefix_quotient_step D 1).2 h2_0
  have h1_2 := h1.2.2 0 _ (powerPrefix_quotient_step D 1).1 (powerPrefix_quotient_step D 1).2 h2_1
  have h0 := koszul_exact_of_regular_mem fs (hmem 0) (X_pow_regular_mod_powerPrefix D 0)
  have h0_0 := h0.1
  have h0_1 := h0.2.1 _ (powerPrefix_quotient_step D 0).1 (powerPrefix_quotient_step D 0).2 h1_0
  have h0_2 := h0.2.2 0 _ (powerPrefix_quotient_step D 0).1 (powerPrefix_quotient_step D 0).2 h1_1
  have h0_3 := h0.2.2 1 _ (powerPrefix_quotient_step D 0).1 (powerPrefix_quotient_step D 0).2 h1_2
  -- Transport from `M0 = S ⧸ ⊥` to `S` via `S ≃ₗ[S] M0`!
  have hI0 : powerPrefixIdeal R D 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro p hp
    rw [mem_powerPrefixIdeal_iff] at hp
    ext e; exact hp e (fun i hi => by omega)
  let e0 : S ≃ₗ[S] M0 :=
    LinearEquiv.ofBijective (Submodule.mkQ (powerPrefixIdeal R D 0))
      ⟨fun a b hab => by
          have : a - b ∈ powerPrefixIdeal R D 0 := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
            exact hab
          rw [hI0, Submodule.mem_bot] at this
          exact sub_eq_zero.mp this,
       Submodule.mkQ_surjective _⟩
  have htrans_inv : ∀ (q : ℕ) (x : KoszulObj fs S q),
      koszulMap fs e0.symm.toLinearMap q (koszulMap fs e0.toLinearMap q x) = x := fun q x => by
    rw [koszulMap_comp, LinearEquiv.symm_comp, koszulMap_id]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1' : koszulD fs M0 0 (koszulMap fs e0.toLinearMap 0 x) = 0 := by
      rw [koszulMap_comm, hx, map_zero]
    have h2' := h0_0 _ h1'
    have := congrArg (koszulMap fs e0.symm.toLinearMap 0) h2'
    rwa [htrans_inv 0 x, map_zero] at this
  · intro x hx
    have h1' : koszulD fs M0 1 (koszulMap fs e0.toLinearMap 1 x) = 0 := by
      rw [koszulMap_comm, hx, map_zero]
    obtain ⟨y0, hy0⟩ := h0_1 _ h1'
    refine ⟨koszulMap fs e0.symm.toLinearMap 0 y0, ?_⟩
    rw [koszulMap_comm]
    have hy0' : koszulD fs M0 0 y0 = koszulMap fs e0.toLinearMap 1 x := hy0
    rw [hy0', htrans_inv 1 x]
  · intro x hx
    have h1' : koszulD fs M0 2 (koszulMap fs e0.toLinearMap 2 x) = 0 := by
      rw [koszulMap_comm, hx, map_zero]
    obtain ⟨y0, hy0⟩ := h0_2 _ h1'
    refine ⟨koszulMap fs e0.symm.toLinearMap 1 y0, ?_⟩
    rw [koszulMap_comm]
    have hy0' : koszulD fs M0 1 y0 = koszulMap fs e0.toLinearMap 2 x := hy0
    rw [hy0', htrans_inv 2 x]
  · intro x hx
    have h1' : koszulD fs M0 3 (koszulMap fs e0.toLinearMap 3 x) = 0 := by
      rw [koszulMap_comm, hx, map_zero]
    obtain ⟨y0, hy0⟩ := h0_3 _ h1'
    refine ⟨koszulMap fs e0.symm.toLinearMap 2 y0, ?_⟩
    rw [koszulMap_comm]
    have hy0' : koszulD fs M0 2 y0 = koszulMap fs e0.toLinearMap 3 x := hy0
    rw [hy0', htrans_inv 3 x]

end FourVarKoszul

end FptResidueLaw

end

universe u

theorem solution : FptResidueLaw.KoszulExactProp.{u} where
  koszul_exact_of_powers_mem := fun f D hpow =>
    FptResidueLaw.koszul_exact_of_powers_mem f D hpow
