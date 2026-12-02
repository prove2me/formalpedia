-- Prove2me | Definitions.hex_c0.hex_8d.Def_HodgeComputerFPT_ResidueLaw_Koszul
-- name    : HodgeComputerFPT_ResidueLaw_Koszul
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:54:48.194292+00:00
-- url     : https://prove2.me/theorems/c08d16dc-ad75-576d-a034-67775cecb1bc
-- title:
--   HodgeComputer definitions: ResidueLaw Koszul
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLaw_Koszul` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace FptResidueLaw

universe u v

section KoszulComplex

variable {S : Type u} [CommRing S]

/-- Recursive degree-`q` object of the Koszul cochain complex `K•(fs; M)` built as an iterated
mapping cone: `K(g :: fs; M) = Cone(g : K(fs; M) → K(fs; M))`. -/
def KoszulObj : List S → Type v → ℕ → Type v
  | [], M, 0 => M
  | [], _, _ + 1 => PUnit
  | _ :: fs, M, 0 => KoszulObj fs M 0
  | _ :: fs, M, q + 1 => KoszulObj fs M (q + 1) × KoszulObj fs M q

@[instance_reducible]
def KoszulObj.addCommGroup : (fs : List S) → (M : Type v) → [AddCommGroup M] →
    (q : ℕ) → AddCommGroup (KoszulObj fs M q)
  | [], _, inst, 0 => inst
  | [], _, _, _ + 1 => inferInstanceAs (AddCommGroup PUnit)
  | _ :: fs, M, inst, 0 => letI := inst; KoszulObj.addCommGroup fs M 0
  | _ :: fs, M, inst, q + 1 =>
    letI := inst
    letI := KoszulObj.addCommGroup fs M (q + 1)
    letI := KoszulObj.addCommGroup fs M q
    inferInstanceAs (AddCommGroup (KoszulObj fs M (q + 1) × KoszulObj fs M q))

attribute [instance] KoszulObj.addCommGroup

@[instance_reducible]
def KoszulObj.module : (fs : List S) → (M : Type v) → [AddCommGroup M] → [Module S M] →
    (q : ℕ) → Module S (KoszulObj fs M q)
  | [], _, _, instM, 0 => instM
  | [], _, _, _, _ + 1 => inferInstanceAs (Module S PUnit)
  | _ :: fs, M, instA, instM, 0 =>
    letI := instA; letI := instM; KoszulObj.module fs M 0
  | _ :: fs, M, instA, instM, q + 1 =>
    letI := instA; letI := instM
    letI := KoszulObj.addCommGroup fs M (q + 1)
    letI := KoszulObj.addCommGroup fs M q
    letI := KoszulObj.module fs M (q + 1)
    letI := KoszulObj.module fs M q
    inferInstanceAs (Module S (KoszulObj fs M (q + 1) × KoszulObj fs M q))

attribute [instance] KoszulObj.module

/-- Koszul differential `d^q : KoszulObj fs M q →ₗ[S] KoszulObj fs M (q + 1)`.
For `g :: fs`: `d^0(x) = (d^0 x, g • x)` and `d^{q+1}(x, y) = (d^{q+1} x, g • x - d^q y)`. -/
def koszulD : (fs : List S) → (M : Type v) → [AddCommGroup M] → [Module S M] →
    (q : ℕ) → KoszulObj fs M q →ₗ[S] KoszulObj fs M (q + 1)
  | [], _, _, _, _ => 0
  | g :: fs, M, _, _, 0 =>
    { toFun := fun x => (koszulD fs M 0 x, g • x)
      map_add' := fun x y => Prod.ext (map_add _ x y) (smul_add g x y)
      map_smul' := fun s x => Prod.ext (map_smul _ s x) (smul_comm g s x) }
  | g :: fs, M, _, _, q + 1 =>
    { toFun := fun xy => (koszulD fs M (q + 1) xy.1, g • xy.1 - koszulD fs M q xy.2)
      map_add' := fun (x₁, x₂) (y₁, y₂) => Prod.ext (map_add _ x₁ y₁) (by
        change g • (x₁ + y₁) - koszulD fs M q (x₂ + y₂) =
          (g • x₁ - koszulD fs M q x₂) + (g • y₁ - koszulD fs M q y₂)
        rw [smul_add, map_add]; abel)
      map_smul' := fun s (x₁, x₂) => Prod.ext (map_smul _ s x₁) (by
        change g • (s • x₁) - koszulD fs M q (s • x₂) = s • (g • x₁ - koszulD fs M q x₂)
        rw [smul_comm g s, map_smul, smul_sub]) }

lemma koszulD_comp (fs : List S) (M : Type v) [AddCommGroup M] [Module S M] :
    ∀ (q : ℕ) (x : KoszulObj fs M q), koszulD fs M (q + 1) (koszulD fs M q x) = 0 := by
  induction fs with
  | nil => intro q x; rfl
  | cons g fs ih =>
    intro q x
    cases q with
    | zero =>
      refine Prod.ext (ih 0 x) ?_
      let x' : KoszulObj fs M 0 := x
      change g • koszulD fs M 0 x' - koszulD fs M 0 (g • x') = 0
      rw [map_smul, sub_self]
    | succ q' =>
      refine Prod.ext (ih (q' + 1) x.1) ?_
      change g • koszulD fs M (q' + 1) x.1 - koszulD fs M (q' + 1) (g • x.1 - koszulD fs M q' x.2) = 0
      rw [map_sub, map_smul, ih q' x.2, sub_zero, sub_self]

end KoszulComplex

section GradedHilbert

variable {L : Type u} [Field L]

/-- Homogeneous submodule of `L[X_0, X_1, X_2, X_3]` indexed by `m : ℤ` (`⊥` for `m < 0`). -/
def homogSubZ (L : Type u) [CommRing L] (m : ℤ) : Submodule L (MvPolynomial (Fin 4) L) :=
  if 0 ≤ m then MvPolynomial.homogeneousSubmodule (Fin 4) L m.toNat else ⊥

/-- Homogeneous degree-`m` projection on `L[X_0, X_1, X_2, X_3]` (`0` for `m < 0`). -/
def homogProjZ (L : Type u) [CommRing L] (m : ℤ) :
    MvPolynomial (Fin 4) L →ₗ[L] MvPolynomial (Fin 4) L :=
  if 0 ≤ m then MvPolynomial.homogeneousComponent m.toNat else 0

lemma homogProjZ_mem (m : ℤ) (p : MvPolynomial (Fin 4) L) :
    homogProjZ L m p ∈ homogSubZ L m := by
  unfold homogProjZ homogSubZ
  split_ifs
  · exact MvPolynomial.homogeneousComponent_isHomogeneous _ p
  · exact Submodule.zero_mem _

lemma homogProjZ_of_mem {m : ℤ} {p : MvPolynomial (Fin 4) L} (hp : p ∈ homogSubZ L m) :
    homogProjZ L m p = p := by
  have hdeg_eq : ∀ e : Fin 4 →₀ ℕ, e.degree = Finsupp.weight 1 e := fun e => by
    change ∑ i ∈ e.support, e i = (Finsupp.weight 1) e
    simp [Finsupp.weight_apply, Finsupp.sum]
  unfold homogProjZ
  unfold homogSubZ at hp
  split_ifs at hp ⊢ with hm
  · ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h
    · rfl
    · by_contra hne
      have hw : Finsupp.weight 1 e = m.toNat := hp (Ne.symm hne)
      exact h ((hdeg_eq e).trans hw)
  · rw [Submodule.mem_bot] at hp; rw [hp]; rfl

lemma homogProjZ_mul_homogeneous {g : MvPolynomial (Fin 4) L} {d : ℕ}
    (hg : g.IsHomogeneous d) (m : ℤ) (p : MvPolynomial (Fin 4) L) :
    homogProjZ L m (g * p) = g * homogProjZ L (m - d) p := by
  have hdeg_eq : ∀ e : Fin 4 →₀ ℕ, e.degree = Finsupp.weight 1 e := fun e => by
    change ∑ i ∈ e.support, e i = (Finsupp.weight 1) e
    simp [Finsupp.weight_apply, Finsupp.sum]
  unfold homogProjZ
  split_ifs with h1 h2
  · have hnat : m.toNat = d + (m - d).toNat := by omega
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hga : g.coeff ab.1 = 0
      · simp [hga]
      · have hda : Finsupp.weight 1 ab.1 = d := hg hga
        have hdb : ab.2.degree = (m - d).toNat := by
          have hadd : Finsupp.weight (1 : Fin 4 → ℕ) ab.1 + Finsupp.weight (1 : Fin 4 → ℕ) ab.2 =
              Finsupp.weight (1 : Fin 4 → ℕ) e := by
            rw [← map_add, hab]
          rw [hdeg_eq] at he ⊢
          omega
        simp [MvPolynomial.coeff_homogeneousComponent, hdb]
    · rw [MvPolynomial.coeff_mul]
      symm
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hga : g.coeff ab.1 = 0
      · simp [hga]
      · have hda : Finsupp.weight 1 ab.1 = d := hg hga
        rw [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hdb
        · exfalso
          have hadd : Finsupp.weight (1 : Fin 4 → ℕ) ab.1 + Finsupp.weight (1 : Fin 4 → ℕ) ab.2 =
              Finsupp.weight (1 : Fin 4 → ℕ) e := by
            rw [← map_add, hab]
          rw [hdeg_eq] at hdb he
          exact he (by omega)
        · simp
  · -- `0 ≤ m` and `m < d`: every monomial of `g * p` has degree `≥ d > m.toNat`!
    rw [LinearMap.zero_apply, mul_zero]
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases hga : g.coeff ab.1 = 0
      · simp [hga]
      · exfalso
        have hda : Finsupp.weight (1 : Fin 4 → ℕ) ab.1 = d := hg hga
        have hadd : Finsupp.weight (1 : Fin 4 → ℕ) ab.1 + Finsupp.weight (1 : Fin 4 → ℕ) ab.2 =
            Finsupp.weight (1 : Fin 4 → ℕ) e := by
          rw [← map_add, hab]
        rw [hdeg_eq] at he
        omega
    · rfl
  · omega
  · simp

/-- `L`-module structure on `KoszulObj fs (MvPolynomial (Fin 4) L) q` defined recursively to match
`Prod.instModule` definitionally. -/
@[instance_reducible]
def koszulLModule : (fs : List (MvPolynomial (Fin 4) L)) → (q : ℕ) →
    Module L (KoszulObj fs (MvPolynomial (Fin 4) L) q)
  | [], 0 => inferInstanceAs (Module L (MvPolynomial (Fin 4) L))
  | [], _ + 1 => inferInstanceAs (Module L PUnit)
  | _ :: fs, 0 => koszulLModule fs 0
  | _ :: fs, q + 1 =>
    letI := koszulLModule fs (q + 1)
    letI := koszulLModule fs q
    inferInstanceAs (Module L (KoszulObj fs (MvPolynomial (Fin 4) L) (q + 1) ×
      KoszulObj fs (MvPolynomial (Fin 4) L) q))

/-- Homogeneous degree-`m` `L`-submodule of `KoszulObj (ds.map Prod.fst) S q`. -/
def koszulGradeSub : (ds : List (MvPolynomial (Fin 4) L × ℕ)) → (m : ℤ) → (q : ℕ) →
    @Submodule L (KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q) _ _
      (koszulLModule (ds.map Prod.fst) q)
  | [], m, 0 => homogSubZ L m
  | [], _, _ + 1 => ⊤
  | (_, d) :: ds, m, 0 => koszulGradeSub ds (m - d) 0
  | (_, d) :: ds, m, q + 1 =>
    letI := koszulLModule (ds.map Prod.fst) (q + 1)
    letI := koszulLModule (ds.map Prod.fst) q
    (koszulGradeSub ds (m - d) (q + 1)).prod (koszulGradeSub ds m q)

/-- Componentwise homogeneous degree-`m` projection on `KoszulObj (ds.map Prod.fst) S q`. -/
def koszulGradeProj : (ds : List (MvPolynomial (Fin 4) L × ℕ)) → (m : ℤ) → (q : ℕ) →
    KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q →
    KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q
  | [], m, 0 => homogProjZ L m
  | [], _, _ + 1 => id
  | (_, d) :: ds, m, 0 => koszulGradeProj ds (m - d) 0
  | (_, d) :: ds, m, q + 1 => fun xy =>
    (koszulGradeProj ds (m - d) (q + 1) xy.1, koszulGradeProj ds m q xy.2)

lemma koszulGradeProj_mem (ds : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) (q : ℕ)
    (x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q) :
    koszulGradeProj ds m q x ∈ koszulGradeSub ds m q := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero => exact homogProjZ_mem m x
    | succ _ => trivial
  | cons gd tl ih =>
    rcases gd with ⟨g, d⟩
    cases q with
    | zero => exact ih (m - d) 0 x
    | succ q' => exact ⟨ih (m - d) (q' + 1) x.1, ih m q' x.2⟩

lemma koszulGradeProj_of_mem (ds : List (MvPolynomial (Fin 4) L × ℕ)) (m : ℤ) (q : ℕ)
    {x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q}
    (hx : x ∈ koszulGradeSub ds m q) :
    koszulGradeProj ds m q x = x := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero => exact homogProjZ_of_mem hx
    | succ _ => rfl
  | cons gd tl ih =>
    rcases gd with ⟨g, d⟩
    cases q with
    | zero => exact ih (m - d) 0 hx
    | succ q' => exact Prod.ext (ih (m - d) (q' + 1) hx.1) (ih m q' hx.2)

lemma koszulGradeProj_smul_homog (ds : List (MvPolynomial (Fin 4) L × ℕ))
    {g : MvPolynomial (Fin 4) L} {d : ℕ} (hg : g.IsHomogeneous d) (m : ℤ) (q : ℕ)
    (x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q) :
    koszulGradeProj ds m q (g • x) = g • koszulGradeProj ds (m - d) q x := by
  induction ds generalizing m q with
  | nil =>
    cases q with
    | zero => exact homogProjZ_mul_homogeneous hg m x
    | succ _ => rfl
  | cons gd' tl ih =>
    rcases gd' with ⟨g', d'⟩
    cases q with
    | zero =>
      let x' : KoszulObj (tl.map Prod.fst) (MvPolynomial (Fin 4) L) 0 := x
      change koszulGradeProj tl (m - d') 0 (g • x') = g • koszulGradeProj tl (m - d - d') 0 x'
      rw [ih (m - d') 0 x', sub_right_comm]
    | succ q' =>
      refine Prod.ext ?_ ?_
      · change koszulGradeProj tl (m - d') (q' + 1) (g • x.1) =
          g • koszulGradeProj tl (m - d - d') (q' + 1) x.1
        rw [ih (m - d') (q' + 1) x.1, sub_right_comm]
      · exact ih m q' x.2

lemma koszulGradeProj_comm (ds : List (MvPolynomial (Fin 4) L × ℕ))
    (hds : ∀ gd ∈ ds, gd.1.IsHomogeneous gd.2) (m : ℤ) (q : ℕ)
    (x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q) :
    koszulGradeProj ds m (q + 1) (koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q x) =
      koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q (koszulGradeProj ds m q x) := by
  induction ds generalizing m q with
  | nil => rfl
  | cons gd tl ih =>
    rcases gd with ⟨g, d⟩
    have hg : g.IsHomogeneous d := hds (g, d) (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1.IsHomogeneous p.2 := fun p hp => hds p (List.mem_cons_of_mem _ hp)
    cases q with
    | zero =>
      refine Prod.ext (ih htl (m - d) 0 x) ?_
      exact koszulGradeProj_smul_homog tl hg m 0 x
    | succ q' =>
      refine Prod.ext (ih htl (m - d) (q' + 1) x.1) ?_
      have hsub : ∀ (l : List (MvPolynomial (Fin 4) L × ℕ)) (k : ℤ) (r : ℕ)
          (u v : KoszulObj (l.map Prod.fst) (MvPolynomial (Fin 4) L) r),
          koszulGradeProj l k r (u - v) =
            koszulGradeProj l k r u - koszulGradeProj l k r v := by
        intro l
        induction l with
        | nil =>
          intro k r u v; cases r with
          | zero => exact map_sub (homogProjZ L k) u v
          | succ _ => rfl
        | cons p' l' ihl =>
          intro k r u v; cases r with
          | zero => exact ihl (k - p'.2) 0 u v
          | succ r' => exact Prod.ext (ihl (k - p'.2) (r' + 1) u.1 v.1) (ihl k r' u.2 v.2)
      change koszulGradeProj tl m (q' + 1) (g • x.1 - koszulD (tl.map Prod.fst) (MvPolynomial (Fin 4) L) q' x.2) =
        g • koszulGradeProj tl (m - d) (q' + 1) x.1 -
          koszulD (tl.map Prod.fst) (MvPolynomial (Fin 4) L) q' (koszulGradeProj tl m q' x.2)
      rw [hsub tl m (q' + 1), koszulGradeProj_smul_homog tl hg m (q' + 1) x.1, ih htl m q' x.2]

lemma koszulD_mem_gradeSub (ds : List (MvPolynomial (Fin 4) L × ℕ))
    (hds : ∀ gd ∈ ds, gd.1.IsHomogeneous gd.2) (m : ℤ) (q : ℕ)
    {x : KoszulObj (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q}
    (hx : x ∈ koszulGradeSub ds m q) :
    koszulD (ds.map Prod.fst) (MvPolynomial (Fin 4) L) q x ∈ koszulGradeSub ds m (q + 1) := by
  rw [← koszulGradeProj_of_mem ds m q hx, ← koszulGradeProj_comm ds hds m q x]
  exact koszulGradeProj_mem ds m (q + 1) _

/-- Above the length of `ds`, `KoszulObj (ds.map Prod.fst) S q` is a `Subsingleton` (products of `PUnit`). -/
lemma koszulObj_subsingleton_of_gt (fs : List (MvPolynomial (Fin 4) L)) :
    ∀ q : ℕ, fs.length < q → Subsingleton (KoszulObj fs (MvPolynomial (Fin 4) L) q) := by
  induction fs with
  | nil =>
    intro q hq; cases q with
    | zero => omega
    | succ _ => exact inferInstanceAs (Subsingleton PUnit)
  | cons g tl ih =>
    intro q hq; cases q with
    | zero => simp at hq
    | succ q' =>
      have h1 : tl.length < q' + 1 := by simp at hq; omega
      have h2 : tl.length < q' := by simp at hq; omega
      have := ih (q' + 1) h1
      have := ih q' h2
      exact inferInstanceAs (Subsingleton (KoszulObj tl _ (q' + 1) × KoszulObj tl _ q'))

end GradedHilbert

/-- Bundled 4-variable Koszul exactness theorem over any commutative ring. -/
structure KoszulExactProp : Prop where
  koszul_exact_of_powers_mem :
    ∀ {R : Type u} [CommRing R] (f : Fin 4 → MvPolynomial (Fin 4) R) (D : ℕ)
      (_hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f)),
      let fs := [f 0, f 1, f 2, f 3]
      let S := MvPolynomial (Fin 4) R
      (∀ x : KoszulObj fs S 0, koszulD fs S 0 x = 0 → x = 0) ∧
      (∀ x : KoszulObj fs S 1, koszulD fs S 1 x = 0 →
        ∃ y : KoszulObj fs S 0, koszulD fs S 0 y = x) ∧
      (∀ x : KoszulObj fs S 2, koszulD fs S 2 x = 0 →
        ∃ y : KoszulObj fs S 1, koszulD fs S 1 y = x) ∧
      (∀ x : KoszulObj fs S 3, koszulD fs S 3 x = 0 →
        ∃ y : KoszulObj fs S 2, koszulD fs S 2 y = x)

/-- Bundled homogeneous membership above socle degree over any field. -/
structure GradedHilbertProp : Prop where
  homogeneous_mem_ideal_of_gt_socle :
    ∀ {L : Type u} [Field L] (f : Fin 4 → MvPolynomial (Fin 4) L) (d : Fin 4 → ℕ)
      (_hd : ∀ i : Fin 4, 0 < d i) (_hf : ∀ i : Fin 4, (f i).IsHomogeneous (d i))
      (D : ℕ) (_hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f))
      {n : ℕ} (_hn : (d 0 - 1) + (d 1 - 1) + (d 2 - 1) + (d 3 - 1) < n)
      {P : MvPolynomial (Fin 4) L} (_hP : P.IsHomogeneous n),
      P ∈ Ideal.span (Set.range f)

end FptResidueLaw


