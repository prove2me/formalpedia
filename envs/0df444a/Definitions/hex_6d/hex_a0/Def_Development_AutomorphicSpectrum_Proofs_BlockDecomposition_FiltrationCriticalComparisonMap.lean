-- Prove2me | Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:51:17.379605+00:00
-- url     : https://prove2.me/theorems/6da0c808-133a-5945-9330-90a008b47e89
-- title:
--   Filtration Critical Comparison Map
-- statement:
--   Definitions and structural lemmas for Filtration Critical Comparison Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationCriticalComparisonMap.lean

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
def ev (Q : Poly Φ) (T : C) : (ℕ →₀ Φ.A.obj T) →+ Φ.A.obj (Q.P T) where
  toFun c := c.sum fun k y => (Φ.A.map (Q.j T)).hom y * Φ.dp k (Q.X T)
  map_zero' := Finsupp.sum_zero_index
  map_add' c c' := Finsupp.sum_add_index' (fun k => by simp) (fun k y y' => by simp [add_mul])
theorem ev_single (Q : Poly Φ) (T : C) (k : ℕ) (y : Φ.A.obj T) :
    ev Q T (Finsupp.single k y) = (Φ.A.map (Q.j T)).hom y * Φ.dp k (Q.X T) := by
  change (Finsupp.single k y).sum (fun k y => (Φ.A.map (Q.j T)).hom y * Φ.dp k (Q.X T)) = _
  rw [Finsupp.sum_single_index]
  simp
theorem ev_smul (Q : Poly Φ) (T : C) (s : R) (c : ℕ →₀ Φ.A.obj T) : ev Q T (s • c) = s • ev Q T c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, map_add, map_add, hf, hg, smul_add]
  | single k y => rw [Finsupp.smul_single, ev_single, ev_single, map_smul, smul_mul_assoc]
def sh {M : Type} [AddCommMonoid M] : (ℕ →₀ M) →+ (ℕ →₀ M) where
  toFun c := c.comapDomain (· + 1) (add_left_injective 1).injOn
  map_zero' := by ext; simp
  map_add' c c' := by ext; simp
@[simp] theorem sh_apply {M : Type} [AddCommMonoid M] (c : ℕ →₀ M) (k : ℕ) : sh c k = c (k + 1) := rfl
theorem sh_smul {M : Type} [AddCommMonoid M] [Module R M] (s : R) (c : ℕ →₀ M) : sh (s • c) = s • sh c := by
  ext k; simp
def tr {T T' : C} (φ : T ⟶ T') (t : Φ.A.obj T') : (ℕ →₀ Φ.A.obj T) →+ (ℕ →₀ Φ.A.obj T') :=
  Finsupp.liftAddHom fun n =>
    { toFun := fun y => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, Finsupp.single p.1 ((Φ.A.map φ).hom y * Φ.dp p.2 t)
      map_zero' := by simp
      map_add' := fun y y' => by simp [add_mul, Finsupp.single_add, Finset.sum_add_distrib] }
theorem exists_rep (Q : Poly Φ) (a b : IdF Φ.A) {T : C} (x : sqM a b (Q.P T)) :
    ∃ c : ℕ →₀ Φ.A.obj T, ev Q T c ∈ a.S (Q.P T) ∧ x.1 = Ideal.Quotient.mk _ (ev Q T c) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
  obtain ⟨c, rfl⟩ := Q.span T y
  exact ⟨c, hy, rfl⟩
theorem ev_sh_mem (Q : Poly Φ) {a : ℤ → IdF Φ.A} {r : ℤ} (h : Q.Crit a r) (h' : Q.Crit a (r - 1)) {T : C}
    {c : ℕ →₀ Φ.A.obj T} (hc : ev Q T c ∈ (a r).S (Q.P T)) : ev Q T (sh c) ∈ (a (r - 1)).S (Q.P T) :=
  (h' T (sh c)).2 fun k => by
    have e : r - 1 - (k : ℤ) = r - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, sh_apply]
    exact (h T c).1 hc (k + 1)
theorem wd (Q : Poly Φ) {b : ℤ → IdF Φ.A} {r : ℤ} (h : Q.Crit b r) (h' : Q.Crit b (r - 1)) {T : C}
    {c c' : ℕ →₀ Φ.A.obj T}
    (e : (Ideal.Quotient.mk ((b r).S (Q.P T))) (ev Q T c) = Ideal.Quotient.mk _ (ev Q T c')) :
    (Ideal.Quotient.mk ((b (r - 1)).S (Q.P T))) (ev Q T (sh c)) = Ideal.Quotient.mk _ (ev Q T (sh c')) := by
  rw [Ideal.Quotient.eq] at e ⊢
  rw [← map_sub] at e
  rw [← map_sub, ← map_sub]
  exact ev_sh_mem Q h h' e
section
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}
def rep (a b : IdF Φ.A) {T : C} (x : sqM a b (Q.P T)) : ℕ →₀ Φ.A.obj T := (exists_rep Q a b x).choose
theorem rep_mem (a b : IdF Φ.A) {T : C} (x : sqM a b (Q.P T)) : ev Q T (rep Q a b x) ∈ a.S (Q.P T) :=
  (exists_rep Q a b x).choose_spec.1
theorem rep_eq (a b : IdF Φ.A) {T : C} (x : sqM a b (Q.P T)) :
    x.1 = Ideal.Quotient.mk _ (ev Q T (rep Q a b x)) :=
  (exists_rep Q a b x).choose_spec.2
def dX (h₁ : Q.Crit a r) (h₂ : Q.Crit a (r - 1)) (h₃ : Q.Crit b r) (h₄ : Q.Crit b (r - 1)) (T : C) :
    sqM (a r) (b r) (Q.P T) →ₗ[R] sqM (a (r - 1)) (b (r - 1)) (Q.P T) where
  toFun x := ⟨Ideal.Quotient.mk _ (ev Q T (sh (rep Q _ _ x))),
    Ideal.mem_map_of_mem _ (ev_sh_mem Q h₁ h₂ (rep_mem Q _ _ x))⟩
  map_add' x y := Subtype.ext (by
    have e : Ideal.Quotient.mk ((b r).S (Q.P T)) (ev Q T (rep Q _ _ (x + y))) =
        Ideal.Quotient.mk _ (ev Q T (rep Q _ _ x + rep Q _ _ y)) := by
      rw [← rep_eq, map_add, map_add, ← rep_eq, ← rep_eq]
      rfl
    have := wd Q h₃ h₄ e
    rw [map_add, map_add, map_add] at this
    exact this)
  map_smul' s x := Subtype.ext (by
    have e : Ideal.Quotient.mk ((b r).S (Q.P T)) (ev Q T (rep Q _ _ (s • x))) =
        Ideal.Quotient.mk _ (ev Q T (s • rep Q _ _ x)) := by
      rw [← rep_eq, ev_smul]
      change s • x.1 = _
      rw [rep_eq Q _ _ x]
      rfl
    have := wd Q h₃ h₄ e
    rw [sh_smul, ev_smul] at this
    exact this)
end
end GlobalTheory.CompanionTheory.PolySes


