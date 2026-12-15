-- Prove2me | Definitions.hex_1d.hex_20.Def_NCEntropy10
-- name    : NCEntropy10
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:30:45.280145+00:00
-- url     : https://prove2.me/theorems/1d20f800-e48e-5c13-987e-9b40ab4f1563
-- title:
--   Computing the layout and the second ordinary mask
-- statement:
--   One choice of helper matrices must bound the radical of the commutation form on every union of blocks. A finite search selects the matrices and computes the changes of coordinates in both directions. Testing which Pauli coefficients survive a given flag then yields rational Choi entries for the second ordinary mask.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.RandomPair, Noncomputability.CommonMatrices, Noncomputability.Elimination, Noncomputability.GraphKernel.

import Definitions.hex_d0.hex_43.Def_NCEntropy09
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness

/- Noncomputability.RandomPair -/
section
/-!
# Uniform point bounds for a binary matrix and its transpose

Right translation by a transvection fixing t preserves Mt. It identifies
the fibers of every two nonzero covectors agreeing on t. Pairing the dual
space by translation then bounds the largest joint point mass.
-/

noncomputable section
namespace Noncomputability.RandomPair
open Finset SmallRadical

variable {S : Type} [AddCommGroup S] [Module (ZMod 2) S]

private theorem common_one {d e : Form S} (hd : d ≠ 0) (he : e ≠ 0) :
    ∃ u : S, d u = 1 ∧ e u = 1 := by
  have bit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  obtain ⟨x,hx⟩ : ∃ x, d x ≠ 0 := not_forall.mp fun h => hd (LinearMap.ext h)
  obtain ⟨y,hy⟩ : ∃ y, e y ≠ 0 := not_forall.mp fun h => he (LinearMap.ext h)
  by_cases h : e x = 0
  · by_cases k : d y = 0
    · exact ⟨x+y, by simp [k, bit _ hx], by simp [h, bit _ hy]⟩
    · exact ⟨y, bit _ k, bit _ hy⟩
  · exact ⟨x, bit _ hx, bit _ h⟩

/-- The stabilizer of t acts transitively on nonzero covectors
with a specified value on t. -/
theorem stabilizer {d e : Form S} (hd : d ≠ 0) (he : e ≠ 0) {t : S} (h : d t = e t) :
    ∃ g : Change S, g t = t ∧ ∀ x, d (g x) = e x := by
  obtain ⟨u,hu,hv⟩ := common_one hd he
  let f : S →ₗ[ZMod 2] S := LinearMap.id + (e-d).smulRight u
  have apply (x) : f x = x + (e x - d x) • u := rfl
  have first (x) : d (f x) = e x := by
    rw [apply, map_add, map_smul, hu, smul_eq_mul, mul_one, add_sub_cancel]
  have second (x) : e (f x) = d x := by
    rw [apply, map_add, map_smul, hv, smul_eq_mul, mul_one]
    exact (show ∀ a b : ZMod 2, a + (a - b) = b by decide) _ _
  have inv : Function.Involutive f := by
    intro x
    rw [apply (f x), first, second, apply, add_assoc, ← add_smul, sub_add_sub_cancel,
      sub_self, zero_smul, add_zero]
  refine ⟨LinearEquiv.ofInvolutive f inv, ?_, first⟩
  change f t = t
  rw [apply, h, sub_self, zero_smul, add_zero]

private theorem mass_sum {M A B : Type} [Fintype M] [Fintype B] [DecidableEq B]
    (f : M → A → B) (x : A) (y : B) :
    pointProb f x y = (∑ m, if f m x = y then (1:ℝ) else 0) / Fintype.card M := by
  rw [pointProb, sum_boole]

variable [Fintype S] [DecidableEq S] [Fintype (Change S)]

private def vec (t a : S) := pointProb (fun M : Change S => (M : S → S)) t a

private theorem vec_total (t : S) : ∑ a, vec t a = 1 := by
  simp only [vec, mass_sum, ← sum_div]
  rw [sum_comm]
  simp [Fintype.card_ne_zero]

omit [Fintype S] in
private theorem vec_same (t : S) {a b : S} (ha : a ≠ 0) (hb : b ≠ 0) :
    vec t a = vec t b := by
  let X := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ a ha
  let Y := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ b hb
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (X.symm.trans Y)
  have h : g a = b := by
    have e := (hg (X 1)).symm
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at e
    simpa [X, Y] using e
  unfold vec pointProb
  refine congrArg (fun n : ℕ => (n : ℝ) / Fintype.card (Change S)) ?_
  refine card_equiv (Equiv.mulLeft g) fun M => ?_
  simp [← h]

private theorem vec_bound (h : 8 ≤ Fintype.card S) (t a : S) :
    vec t a ≤ if t = 0 then 1 else 1 / ((Fintype.card S : ℝ) - 1) := by
  have hc : 1 < Fintype.card S := by omega
  have hn : 0 < (Fintype.card S : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hc)
  have hp (b : S) : 0 ≤ vec t b := by unfold vec pointProb; positivity
  split
  · exact (single_le_sum (fun b _ => hp b) (mem_univ a)).trans_eq (vec_total t)
  rename_i ht
  by_cases ha : a = 0
  · subst a
    have zero : vec t 0 = 0 := by simp [vec, mass_sum, ht]
    rw [zero]
    positivity
  apply (le_div_iff₀ hn).mpr
  calc
    _ = ∑ _ ∈ univ.erase (0 : S), vec t a := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
        Nat.cast_sub hc.le, Nat.cast_one, mul_comm]
    _ = ∑ b ∈ univ.erase (0 : S), vec t b :=
      sum_congr rfl fun b hb => vec_same t ha (mem_erase.mp hb).1
    _ ≤ ∑ b, vec t b := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => hp b)
    _ = _ := vec_total t

variable [Fintype (Form S)] [DecidableEq (Form S)]

omit [Fintype (Change S)] [DecidableEq S] [DecidableEq (Form S)] in
private theorem dual_card : Fintype.card (Form S) = Fintype.card S :=
  Fintype.card_congr (Module.Free.chooseBasis (ZMod 2) S).toDualEquiv.symm.toEquiv

private theorem marginal (t a : S) (s : Form S) :
    ∑ d, pointProb act (t,s) (a,d) = vec t a := by
  simp only [vec, mass_sum, ← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun M _ => ?_
  by_cases h : M t = a <;> simp [act, h]

omit [Fintype (Form S)] [Fintype S] in
private theorem equal_mass (t a : S) (s : Form S) {d e : Form S}
    (hd : d ≠ 0) (he : e ≠ 0) (h : d t = e t) :
    pointProb act (t,s) (a,d) = pointProb act (t,s) (a,e) := by
  obtain ⟨g,hg,heq⟩ := stabilizer hd he h
  unfold pointProb
  refine congrArg (fun n : ℕ => (n : ℝ) / Fintype.card (Change S)) ?_
  refine card_equiv (Equiv.mulRight g) fun M => ?_
  simp only [mem_filter, mem_univ, true_and, act, Prod.mk.injEq, Equiv.coe_mulRight,
    LinearEquiv.mul_apply, hg]
  refine and_congr_right fun _ => ?_
  rw [LinearMap.ext_iff, LinearMap.ext_iff]
  conv_lhs => rw [g.surjective.forall]
  simp [heq]

private theorem joint_bound (t a : S) (s d : Form S) (hs : s ≠ 0)
    (h : 8 ≤ Fintype.card S) :
    pointProb act (t,s) (a,d) * ((Fintype.card S : ℝ) - 1) ≤
      vec t a * (if t = 0 then 1 else 3) := by
  let f (e : Form S) := pointProb act (t,s) (a,e)
  have hp (e) : 0 ≤ f e := by unfold f pointProb; positivity
  by_cases hd : d = 0
  · have empty (M : Change S) : s.comp M.toLinearMap ≠ 0 := by
      intro hz
      apply hs
      ext x
      obtain ⟨u,rfl⟩ := M.surjective x
      exact DFunLike.congr_fun hz u
    rw [hd, mass_sum]
    simp only [act, Prod.mk.injEq, empty, and_false, if_false,
      sum_const_zero, zero_div, zero_mul]
    unfold vec pointProb
    split <;> positivity
  let g (e : Form S) := f e + if e = 0 then f d else 0
  have hsum : ∑ e, g e = vec t a + f d := by
    simp only [g, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    exact congrArg (· + f d) (marginal t a s)
  have hn (e) : 0 ≤ g e := add_nonneg (hp _) (by split <;> first | exact hp _ | exact le_rfl)
  have hle (e : Form S) (hval : d t = e t) : f d ≤ g e := by
    unfold g
    split
    · exact le_add_of_nonneg_left (hp _)
    · rename_i he
      rw [add_zero]
      exact (equal_mass t a s hd he hval).le
  have hq : (8 : ℝ) ≤ Fintype.card S := by exact_mod_cast h
  change f d * _ ≤ _
  split
  · rename_i ht
    have h1 := sum_le_sum (s := univ) fun e _ => hle e (by simp [ht])
    rw [hsum, sum_const, card_univ, dual_card, nsmul_eq_mul] at h1
    linarith
  · rename_i ht
    obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ht
    have pair (e : Form S) : f d ≤ g e + g (e+u) := by
      by_cases k : d t = e t
      · exact (hle e k).trans (le_add_of_nonneg_right (hn _))
      · refine (hle (e+u) ?_).trans (le_add_of_nonneg_left (hn _))
        rw [LinearMap.add_apply, hu]
        exact (show ∀ x y : ZMod 2, x ≠ y → x = y + 1 by decide) _ _ k
    have h2 := sum_le_sum (s := univ) fun e _ => pair e
    have he : (∑ e, g (e+u)) = ∑ e, g e := Equiv.sum_comp (Equiv.addRight u) g
    rw [sum_add_distrib, he, hsum, sum_const, card_univ, dual_card, nsmul_eq_mul] at h2
    linarith only [h2, mul_nonneg (show 0 ≤ (Fintype.card S : ℝ) - 4 by linarith) (hp d)]

private theorem sum_cases {X : Type} [Zero X] [Fintype X] [DecidableEq X] (a b : ℝ) :
    (∑ x : X, if x = 0 then a else b) = a + ((Fintype.card X : ℝ) - 1) * b := by
  rw [← add_sum_erase _ _ (mem_univ (0 : X)), if_pos rfl]
  congr 1
  calc
    _ = ∑ _ ∈ univ.erase (0 : X), b :=
      sum_congr rfl fun x hx => if_neg (mem_erase.mp hx).1
    _ = _ := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- The joint point masses have one envelope of total mass at most six.
A zero vector contributes two in total. The nonzero vectors contribute
at most four, including their zero covectors. -/
theorem bound (S : Type) [AddCommGroup S] [Module (ZMod 2) S]
    [Fintype S] [DecidableEq S] [Fintype (Form S)] [DecidableEq (Form S)]
    [Fintype (Change S)] (h : 8 ≤ Fintype.card S) :
    ∃ c : S × Form S → ℝ, (∀ x y, pointProb act x y ≤ c x) ∧ ∑ x, c x ≤ 6 := by
  let n := (Fintype.card S : ℝ) - 1
  have hn : 0 < n := sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card S by omega))
  let v (t : S) := if t = 0 then (1 : ℝ) else 1 / n
  let c (x : S × Form S) := v x.1 * (if x.2 = 0 then 1 else (if x.1 = 0 then 1 else 3) / n)
  refine ⟨c, ?_, ?_⟩
  · rintro ⟨t,s⟩ ⟨a,d⟩
    have hv : vec t a ≤ v t := vec_bound h t a
    dsimp only [c]
    split
    · rw [mul_one]
      refine le_trans ?_ hv
      rw [← marginal t a s]
      exact single_le_sum (f := fun e => pointProb act (t,s) (a,e))
        (fun e _ => by unfold pointProb; positivity) (mem_univ d)
    · rename_i hs
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hn).mpr ((joint_bound t a s d hs h).trans
        (mul_le_mul_of_nonneg_right hv (by split <;> norm_num)))
  · have row (t : S) :
        ∑ s, c (t,s) = if t = 0 then 2 else 4 / n := by
      simp only [c, ← mul_sum]
      erw [sum_cases (X := Form S) 1 ((if t = 0 then 1 else 3) / n), dual_card]
      change v t * (1 + n * ((if t = 0 then 1 else 3) / n)) = _
      rw [mul_div_cancel₀ _ hn.ne']
      unfold v
      split <;> ring
    rw [Fintype.sum_prod_type]
    simp_rw [row]
    rw [sum_cases]
    change 2 + n * (4 / n) ≤ (6 : ℝ)
    rw [mul_div_cancel₀ _ hn.ne']
    norm_num

end Noncomputability.RandomPair
end
end

/- Noncomputability.CommonMatrices -/
section
/-!
# A common choice of helper matrices

Counting unions by their actual number of active helpers improves the
bound on the total number of solutions from 2^60 · 6^56 to 16 · 7^56.
This count allows the target to depend on all input coordinates.
-/
namespace Noncomputability.RandomPair
open SmallRadical Finset

private theorem union_sum :
    (∑ u : Finset (Fin 56) × Finset (Fin 4), (6 : ℕ)^u.1.card) = 16 * 7^56 := by
  have h : (∑ u : Finset (Fin 56), (6 : ℕ)^u.card) = 7^56 := by
    simpa [Finset.powerset_univ] using
      (prod_one_add (f := fun _ : Fin 56 => (6 : ℕ)) univ).symm
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [h,sum_const,card_univ,smul_eq_mul,Fintype.card_finset,Fintype.card_fin]
  rfl

theorem simultaneous (S : Type) [AddCommGroup S] [Module (ZMod 2) S]
    [Fintype S] [DecidableEq S] [Fintype (Form S)] [DecidableEq (Form S)]
    [Fintype (Change S)] (h : 8 ≤ Fintype.card S)
    (target : (Finset (Fin 56) × Finset (Fin 4)) → Fin 56 →
      (Fin 56 → S × Form S) → S × Form S) :
    ∃ w : Fin 56 → Change S, ∀ u : Finset (Fin 56) × Finset (Fin 4),
      (solutions (fun _ => act) u.1 (target u) w).card < 2^162 := by
  obtain ⟨c,hp,hc⟩ := bound S h
  obtain ⟨w,hw⟩ := exists_total_le (fun _ => act (S := S))
    (fun u : Finset (Fin 56) × Finset (Fin 4) => u.1) target
    (fun _ => c) (fun _ => hp) (fun _ => hc)
  rw [union_sum] at hw
  refine ⟨w,fun u => ?_⟩
  exact lt_of_le_of_lt ((single_le_sum (f := fun v : Finset (Fin 56) × Finset (Fin 4) =>
    (solutions (fun _ => act) v.1 (target v) w).card) (fun _ _ => Nat.zero_le _)
      (mem_univ u)).trans hw) (by decide)

end Noncomputability.RandomPair
end

/- Noncomputability.Elimination -/
section
/-!
# Elimination of the selected controls and payload

Fix a union and the values of the helpers. First recover each control's
second coordinate, then the payload, and finally each first coordinate.
This gives a bijection between joint solutions and helper solutions with
a modified target independent of the random matrices.
-/

namespace Noncomputability.RandomPair
noncomputable section
open SmallRadical Finset

variable {S : Type} [AddCommGroup S] [Module (ZMod 2) S]
  (J : Change S) (active : Finset (Fin 4)) (target : Core S)

private def secondCoord (i : Fin 3) : S :=
  if i.castSucc ∈ active then (target.1 i).1 else 0

private def payload : S :=
  if 3 ∈ active then J.symm (target.2 - secondCoord active target 0) else 0

/-- The core is determined by the selection and the target. -/
def recoverCore : Core S :=
  (fun i => if i.castSucc ∈ active then
    ((target.1 i).2 - (if i = 0 then payload J active target else 0), (target.1 i).1)
    else 0, payload J active target)

private theorem recover_second (i : Fin 3) :
    ((recoverCore J active target).1 i).2 = secondCoord active target i := by
  simp only [recoverCore, secondCoord]
  split <;> rfl

theorem core_iff (c : Core S) :
    CoreEquations J active target c ↔ c = recoverCore J active target := by
  constructor
  · rintro ⟨ctrl, hp, hz⟩
    have ht (i : Fin 3) : (c.1 i).2 = secondCoord active target i := by
      unfold secondCoord
      split
      · rename_i hi
        exact congrArg Prod.fst ((ctrl i).1 hi)
      · rename_i hi
        rw [(ctrl i).2 hi]
        rfl
    have p : c.2 = payload J active target := by
      unfold payload
      split
      · rename_i hi
        apply J.injective
        rw [J.apply_symm_apply, ← ht]
        exact eq_sub_iff_add_eq.mpr (hp hi)
      · exact hz ‹3 ∉ active›
    refine Prod.ext (funext fun i => ?_) p
    simp only [recoverCore]
    split
    · rename_i hi
      have h := (ctrl i).1 hi
      refine Prod.ext ?_ (congrArg Prod.fst h)
      change (c.1 i).1 = (target.1 i).2 - (if i = 0 then payload J active target else 0)
      rw [← p]
      exact eq_sub_iff_add_eq.mpr (congrArg Prod.snd h)
    · exact (ctrl i).2 ‹i.castSucc ∉ active›
  · rintro rfl
    refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · intro hi
      simp [recoverCore, hi]
    · intro hi
      simp [recoverCore, hi]
    · intro hi
      rw [recover_second]
      change J (payload J active target) + _ = _
      rw [payload, if_pos hi, J.apply_symm_apply, sub_add_cancel]
    · intro hi
      exact if_neg hi

variable (T : BlockChoice → Helpers S → Core S)
  (B : BlockChoice → Core S → Fin 56 → Helpers S → S × Form S)

/-- Substitution changes the target at a fixed input x, independently of w. -/
def reducedTarget (u : BlockChoice) (i : Fin 56) (x : Helpers S) : S × Form S :=
  B u (recoverCore J u.2 (T u x)) i x

/-- Forgetting the core preserves the number of solutions exactly. -/
theorem elimination [Fintype S] [DecidableEq S] [Fintype (Form S)] [DecidableEq (Form S)]
    (u : BlockChoice) (w : Fin 56 → Change S) :
    (jointSolutions J T B u w).card =
      (solutions (fun _ => act) u.1 (reducedTarget J T B u) w).card := by
  have mem (c : Core S) (x : Helpers S) :
      (c,x) ∈ jointSolutions J T B u w ↔ c = recoverCore J u.2 (T u x) ∧
        x ∈ solutions (fun _ => act) u.1 (reducedTarget J T B u) w := by
    simp only [jointSolutions, solutions, mem_filter, mem_univ, true_and, core_iff]
    exact and_congr_right fun hc => by rw [hc]; rfl
  refine card_bij' (fun z _ => z.2) (fun x _ => (recoverCore J u.2 (T u x), x))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨c,x⟩ hx
    exact ((mem c x).mp hx).2
  · intro x hx
    exact (mem _ x).mpr ⟨rfl, hx⟩
  · rintro ⟨c,x⟩ hx
    exact Prod.ext ((mem c x).mp hx).1.symm rfl

/-- One choice of the 56 invertible helper matrices controls every selection
of active helpers, controls and payload. -/
theorem simultaneous_core (S : Type) [AddCommGroup S] [Module (ZMod 2) S]
    [Fintype S] [DecidableEq S] [Fintype (Form S)] [DecidableEq (Form S)]
    [Fintype (Change S)] (h : 8 ≤ Fintype.card S)
    (J : Change S) (T : BlockChoice → Helpers S → Core S)
    (B : BlockChoice → Core S → Fin 56 → Helpers S → S × Form S) :
    ∃ w : Fin 56 → Change S, ∀ u : BlockChoice, (jointSolutions J T B u w).card < 2^162 := by
  obtain ⟨w, hw⟩ := simultaneous S h (reducedTarget J T B)
  exact ⟨w, fun u => (elimination J T B u w).trans_lt (hw u)⟩

end
end Noncomputability.RandomPair
end

/- Noncomputability.GraphKernel -/
section
/-!
# One set of helper matrices for every block union

Use the binary dot product to replace a phase by its covector.
Testing a helper against arbitrary shifts and phases determines both
components of the paired target uniquely. This target depends on the
untransformed graph data alone. The same random matrices can therefore
be chosen before specifying the union.
-/
noncomputable section
namespace Noncomputability.Graph
open RandomPair Survival Finset

variable {b : ℕ}

private def readout (z : V b × Form (V b)) (t s : V b) : ZMod 2 :=
  z.2 t + dot z.1 s

private theorem unique_readout {a c : V b × Form (V b)}
    (eq : ∀ t s, readout a t s = readout c t s) : a = c := by
  apply Prod.ext
  · apply dot_ext
    intro s
    simpa [readout] using eq 0 s
  · exact LinearMap.ext fun t => by simpa [readout,dot] using eq t 0

open scoped Classical in
private def recover (f : V b → V b → ZMod 2) : V b × Form (V b) :=
  if h : ∃ z, ∀ t s, readout z t s = f t s then h.choose else 0

private theorem readout_recover (a : V b × Form (V b)) (f : V b → V b → ZMod 2)
    (eq : ∀ t s, readout a t s = f t s) : a = recover f := by
  have h : ∃ z, ∀ t s, readout z t s = f t s := ⟨a,eq⟩
  rw [recover,dif_pos h]
  exact unique_readout fun t s => (eq t s).trans (h.choose_spec t s).symm

private def encode : Help b ≃ Helpers (V b) :=
  Equiv.piCongrRight fun _ => (Equiv.refl (V b)).prodCongr (dual b).toEquiv

variable (G : Help b →+ Ctrl b)

private def coreRhs (_ : BlockChoice) (y : Helpers (V b)) : Core (V b) :=
  ((fun i => -(G (encode.symm y) i).swap),0)

private def helperRhs (_ : BlockChoice) (c : Core (V b)) (i : Fin 56)
    (y : Helpers (V b)) : V b × Form (V b) :=
  recover fun t s => - ctrlForm (c.1 + G (encode.symm y)) (G (Pi.single i (t,s)))

private theorem kernel_le [Fintype (Form (V b))] [DecidableEq (Form (V b))]
    (J : Change (V b)) (w : Fin 56 → Change (V b)) (u : BlockChoice) :
    Nat.card {x : Data b // Kernel G J w u x} ≤
      (jointSolutions J (coreRhs G) (helperRhs G) u w).card := by
  let a := (Equiv.refl (Core (V b))).prodCongr (encode (b := b))
  have mem (x : Data b) (hx : Kernel G J w u x) :
      (x.1,encode x.2) ∈ jointSolutions J (coreRhs G) (helperRhs G) u w := by
    have filtered {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {z : α} :
        z ∈ @Finset.filter α p d s ↔ z ∈ s ∧ p z := by
      letI := d
      exact Finset.mem_filter
    unfold jointSolutions
    rw [filtered, and_iff_right (Finset.mem_univ _)]
    refine ⟨?_, ?_⟩
    · simpa only [coreRhs, Equiv.symm_apply_apply] using! core_equations hx
    unfold SmallRadical.solutions
    rw [filtered, and_iff_right (Finset.mem_univ _)]
    intro i
    simp only [helperRhs, Equiv.symm_apply_apply]
    refine ⟨fun hi => ?_,fun hn => ?_⟩
    · exact readout_recover _ _ (helper_test hx i hi)
    · change ((x.2 i).1,dual b (x.2 i).2) = 0
      simp [hx.1.2.2 i hn]
  let f : {x : Data b // Kernel G J w u x} →
      ↥(jointSolutions J (coreRhs G) (helperRhs G) u w) :=
    fun x => ⟨a x.val, mem x.val x.property⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  simpa using Nat.card_le_card_of_injective f hf

theorem common_kernel (b : ℕ) (hb : 2 ≤ b) (G : Help b →+ Ctrl b) (J : Change (V b)) :
    ∃ w : Fin 56 → Change (V b), ∀ u : BlockChoice,
      Nat.card {x : Data b // Kernel G J w u x} < 2^162 := by
  classical
  letI : Fintype (Form (V b)) := Fintype.ofEquiv (V b) (dual b).toEquiv
  letI : Fintype (Change (V b)) := Fintype.ofInjective
    (fun w : Change (V b) => (w : V b → V b)) (fun _ _ h => LinearEquiv.ext (congrFun h))
  have h : 8 ≤ Fintype.card (V b) := by
    simp only [V,Sharing.Word,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ b+b)
  obtain ⟨w,hw⟩ := simultaneous_core (V b) h J (coreRhs G) (helperRhs G)
  exact ⟨w,fun u => lt_of_le_of_lt (kernel_le G J w u) (hw u)⟩

end Noncomputability.Graph
end
end

/- Noncomputability.PhysicalGraph -/
section
/-!
# Small radicals for the physical Pauli graph

A register may be selected independently of every other register. The
packing map identifies its supported vectors with the allowed tests in
the coupled equations. Testing the physical commutator therefore sends
the whole radical injectively into the counted kernel.
-/
namespace Noncomputability.Graph
open RandomPair Mask Finset

set_option maxRecDepth 4000
set_option maxHeartbeats 600000
variable {b : ℕ}

theorem support_pack (S : Finset Site) (x : Mask.Label (widths b)) :
    Supported (selection S) (pack b x) ↔ ∀ i, i ∉ S → x i = 0 := by
  have eq (i : Fin 3) : i.castSucc ∈ (selection S).2 ↔ Sum.inl (Sum.inl i) ∈ S := by
    simp [selection]
  have ep : 3 ∈ (selection S).2 ↔ Sum.inr () ∈ S := by
    simp only [selection,mem_filter,mem_univ,true_and]
    rfl
  have eh (i : Fin 56) : i ∈ (selection S).1 ↔ Sum.inl (Sum.inr i) ∈ S := by
    simp [selection]
  simp only [Supported,eq,ep,eh]
  constructor
  · rintro ⟨hc,hp,hh⟩ ((i|j)|⟨⟩) h
    · exact hc i h
    · exact hh j h
    · exact (map_eq_zero_iff (join b) (join b).injective).mp (hp h)
  · intro h
    exact ⟨fun i => h (.inl (.inl i)), fun hi => by
      change join b (x (.inr ())) = 0
      rw [h _ hi]
      exact map_zero (join b),fun j => h (.inl (.inr j))⟩

theorem supported_register (S : Finset Site) (x : Mask.Pieces (widths b) S) :
    Supported (selection S) (register S x) :=
  (support_pack S _).mpr fun i hi => by simp [includeBlocks,hi]

theorem register_of_supported (S : Finset Site) (x : Data b) (hx : Supported (selection S) x) :
    ∃ y : Mask.Pieces (widths b) S, register S y = x := by
  let z := (pack b).symm x
  have hz : pack b z = x := (pack b).apply_symm_apply _
  have out := (support_pack S z).mp (hz.symm ▸ hx)
  refine ⟨fun i => z i.val, (congrArg (pack b) ?_).trans hz⟩
  funext i
  by_cases hi : i ∈ S
  · simp [includeBlocks,hi]
  · simp [includeBlocks,hi,out i hi]

theorem register_injective (S : Finset Site) :
    Function.Injective (register (b := b) S) := by
  intro x y h
  have eq := (pack b).injective h
  funext i
  simpa [includeBlocks,i.property] using congrFun eq i.val

theorem physical_form {b : ℕ} (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (S : Finset Site) (x y : Mask.Pieces (widths b) S) :
    RealPauli.commForm (Mask.localLabels (widths b) (physical L w) S) x y =
      coupled (signs L) (swap b) w (register S x) (register S y) := by
  let t := shear (signs L) kind w
  exact (flat_genForm b (t (register S x)) (t (register S y))).trans
    (shear_form (signs L) kind w (signs_rule L) (swap b) (register S x) (register S y))

theorem radical_le (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b))
    (S : Finset Site) :
    2 ^ nullity (widths b) (physical L w) S ≤
      Nat.card {x : Data b // Kernel (signs L) (swap b) w (selection S) x} := by
  classical
  let p := localLabels (widths b) (physical L w) S
  let R := RealPauli.radical p
  let f : R → {x : Data b // Kernel (signs L) (swap b) w (selection S) x} :=
    fun x => ⟨register S x.val, supported_register S x.val,by
      intro y hy
      obtain ⟨z,rfl⟩ := register_of_supported S y hy
      rw [← physical_form]
      exact x.property z⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (register_injective S (congrArg Subtype.val h))
  have card : Nat.card R = 2 ^ nullity (widths b) (physical L w) S := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card (α := ZMod 2),
      ZMod.card]
    rfl
  exact card.symm.le.trans (Nat.card_le_card_of_injective f hf)

theorem small_unions (b : ℕ) (hb : 2 ≤ b) (L : Fin 5 → RandomPair.Change (V b)) :
    ∃ w : Fin 56 → RandomPair.Change (V b), ∀ S : Finset Site,
      nullity (widths b) (physical L w) S < 162 := by
  obtain ⟨w,hw⟩ := common_kernel b hb (signs L) (swap b)
  refine ⟨w,fun S => ?_⟩
  have h := (radical_le L w S).trans_lt (hw (selection S))
  exact (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp h

end Noncomputability.Graph
end

/- Noncomputability.Individual -/
section
/-!
# Nondegeneracy of each physical graph block

With no helper coordinates left, the homogeneous core equations have
only the zero solution. For a single helper the two control contributions
commute, and its own two coordinates are detected by the paired tests.
-/

namespace Noncomputability.Graph
open Mask RandomPair RealPauli Survival

variable {b : ℕ}

private theorem zero_of_no_helper {G : Help b →+ Ctrl b} {J : Change (V b)}
    {w : Fin 56 → Change (V b)} {u : BlockChoice} {x : Data b}
    (hx : Kernel G J w u x) (hh : x.2 = 0) : x = 0 := by
  have h : CoreEquations J u.2 0 x.1 := by simpa [hh] using! core_equations hx
  have z : CoreEquations J u.2 0 0 := by simp [CoreEquations]
  exact Prod.ext (((core_iff _ _ _ _).mp h).trans ((core_iff _ _ _ _).mp z).symm) hh

variable (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

private theorem zero_nullity (S : Finset Site)
    (vanish : ∀ x : Data b, Kernel (signs L) (swap b) w (selection S) x → x.2 = 0) :
    nullity (widths b) (physical L w) S = 0 := by
  have hr : radical (localLabels (widths b) (physical L w) S) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hk : Kernel (signs L) (swap b) w (selection S) (register S x) := by
      refine ⟨supported_register S x, fun y hy => ?_⟩
      obtain ⟨z, rfl⟩ := register_of_supported S y hy
      rw [← physical_form]
      exact hx z
    rw [Submodule.mem_bot]
    apply register_injective S
    rw [zero_of_no_helper hk (vanish _ hk)]
    simp [register]
  rw [nullity, hr, finrank_bot]

/-- Any subset of the three controls and the payload is nondegenerate. -/
theorem core_nullity (S : Finset Site) (hn : ∀ j, j ∉ (selection S).1) :
    nullity (widths b) (physical L w) S = 0 :=
  zero_nullity L w S fun _ hx => funext fun j => hx.1.2.2 j (hn j)

/-- A single helper, with or without the payload, is nondegenerate
whenever no controls are selected. -/
theorem helper_nullity (S : Finset Site) (i : Fin 56)
    (hh : ∀ j, j ∈ (selection S).1 ↔ j = i)
    (hc : ∀ j : Fin 3, j.castSucc ∉ (selection S).2) :
    nullity (widths b) (physical L w) S = 0 := by
  apply zero_nullity L w S
  intro x hx
  have ctrl : x.1.1 = 0 := funext fun j => hx.1.1 j (hc j)
  have only : x.2 = Pi.single i (x.2 i) := by
    funext j
    by_cases e : j = i
    · rw [e, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne e]
      exact hx.1.2.2 j (fun h => e ((hh j).mp h))
  have test (t s : V b) :
      dot (x.2 i).2 (w i t) + dot (w i (x.2 i).1) s = 0 := by
    have eq := helper_test hx i ((hh i).mpr rfl) t s
    rw [dual_apply, ctrl, zero_add] at eq
    conv_rhs at eq => rw [only, signs_commute, neg_zero]
    exact eq
  have first : (x.2 i).1 = 0 := by
    apply (w i).injective
    rw [map_zero]
    apply dot_ext
    intro s
    simpa [dot] using test 0 s
  have second : (x.2 i).2 = 0 := by
    apply dot_ext
    intro t
    simpa [dot] using test ((w i).symm t) 0
  have hz : x.2 i = 0 := Prod.ext first second
  rw [only, hz, Pi.single_zero]

/-- Every named block defines a nondegenerate Pauli subspace, for
all invertible choices of the five routes and the helper matrices. -/
theorem individual (i : Site) :
    nullity (widths b) (physical L w) {i} = 0 := by
  rcases i with ((i | j) | ⟨⟩)
  · apply core_nullity
    simp [selection]
  · apply helper_nullity L w _ j <;> simp [selection]
  · apply core_nullity
    simp [selection]

end Noncomputability.Graph
end

/- Noncomputability.LayoutSelect -/
section
/-! # A bounded search for the graph layout

The test counts the solutions of the coupled commutation equations.
These counts bound the actual radical sizes by the physical embedding.
The same table must pass the test for every selection of blocks.
-/
noncomputable section
namespace Noncomputability.Layout
open Graph RandomPair Primrec
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000

def Passes (b t : ℕ) : Prop :=
  let L := controls b t
  let w := helpers b t
  t < bound b ∧ Valid b t ∧ L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
    ∀ u : BlockChoice, Nat.card {x : Data b // Kernel (signs L) (Graph.swap b) w u x} < 2^162

theorem expands_rec {α : Type} [Primcodable α] {r : α → ℕ} (hr : Primrec r)
    (L : ∀ a, Fin 5 → Change (Sharing.Word (r a)))
    (hL : ∀ i, MapRec (fun a x => L a i x)) :
    PrimrecPred fun a => Expander.Expands (L a) :=
  (growth_rec (L := fun z i x => L z i x) hr hL).of_eq fun z => growth_iff (L z)

theorem passes_rec : PrimrecRel Passes := by
  let L (z : ℕ × ℕ) := controls z.1 z.2
  let w (z : ℕ × ℕ) := helpers z.1 z.2
  have hL (i) : MapRec (fun z x => L z i x) := change_rec fst snd (const i.val)
  have hw (i) : MapRec (fun z x => w z i x) := change_rec fst snd (const (5+i.val))
  have hr : Primrec (fun z : ℕ × ℕ => z.1 + z.1) := nat_add.comp fst fst
  have first : PrimrecPred fun z => L z 0 = LinearEquiv.refl _ _ := by
    have eq : PrimrecPred fun z => ∀ x, L z 0 x = x := by
      apply word_all_rec hr
      intro β _ f hf x hx
      exact (hL 0 β f hf x hx).eq hx
    exact eq.of_eq fun _ => ⟨fun h => by apply LinearEquiv.ext; exact h, fun h x => by rw [h]; rfl⟩
  have expand : PrimrecPred fun z => Expander.Expands (L z) :=
    expands_rec hr L hL
  change PrimrecPred fun z : ℕ × ℕ => Passes z.1 z.2
  unfold Passes
  refine (nat_lt.comp snd (bound_rec fst)).and ((valid_rec fst snd).and
    (first.and (expand.and (finite_all ?_))))
  intro u
  exact nat_lt.comp (kernel_count_rec fst L w
    (fun i => transpose_rec fst (fun z => L z i) (hL i)) hw u) (const (2^162))

theorem passes_exists (b : ℕ) (hb : 8 ≤ b) : ∃ t, Passes b t := by
  obtain ⟨L,first,expand⟩ := Expander.exists_expander (b+b) (by omega)
  obtain ⟨w,small⟩ := common_kernel b (by omega) (signs L) (Graph.swap b)
  obtain ⟨t,lt,hv,hL,hw⟩ := store_layout L w
  refine ⟨t,lt,hv,?_⟩
  rw [hL, hw]
  exact ⟨first,expand,small⟩

/-- Largest passing index below the explicit bit bound, or zero if none exists. -/
def chooseCode (b : ℕ) : ℕ := Nat.findGreatest (Passes b) (bound b - 1)

theorem chooseCode_rec : Primrec chooseCode :=
  nat_findGreatest (nat_sub.comp (bound_rec .id) (const 1)) passes_rec

theorem chosen (b : ℕ) (hb : 8 ≤ b) : Passes b (chooseCode b) := by
  obtain ⟨t,h⟩ := passes_exists b hb
  have ht : t < bound b := h.1
  exact Nat.findGreatest_spec (P := Passes b) (show t ≤ bound b - 1 by omega) h

def L (b : ℕ) := controls b (chooseCode b)
def W (b : ℕ) := helpers b (chooseCode b)

theorem L_rec (i : Fin 5) : MapRec (fun b x => L b i x) :=
  change_rec .id chooseCode_rec (const i.val)

theorem W_rec (i : Fin 56) : MapRec (fun b x => W b i x) :=
  change_rec .id chooseCode_rec (const (5+i.val))

theorem selected (b : ℕ) (hb : 8 ≤ b) :
    Encodes b (chooseCode b) (L b) (W b) ∧
    L b 0 = LinearEquiv.refl _ _ ∧ Expander.Expands (L b) ∧
    (∀ i, Mask.nullity (widths b) (physical (L b) (W b)) {i} = 0) ∧
    (∀ S, Mask.nullity (widths b) (physical (L b) (W b)) S < 162) := by
  obtain ⟨lt,hv,first,expand,small⟩ := chosen b hb
  refine ⟨encodes lt hv,first,expand,individual _ _,fun S => ?_⟩
  have h := (radical_le (L b) (W b) S).trans_lt (small (selection S))
  exact (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp h

end Noncomputability.Layout
end
end

/- Noncomputability.EffectiveLayout -/
section
/-! The program produces the entries of the 61 binary linear maps.
The nullity conditions are on the physical Pauli labels, for every union. -/
namespace Noncomputability.Layout
open Graph RandomPair Primrec

theorem effective_layout :
    ∃ t : ℕ → ℕ, Primrec t ∧ ∀ b, 8 ≤ b →
      ∃ (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b)),
        Encodes b (t b) L w ∧ L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
        (∀ i, Mask.nullity (widths b) (physical L w) {i} = 0) ∧
        (∀ S, Mask.nullity (widths b) (physical L w) S < 162) := by
  exact ⟨chooseCode,chooseCode_rec,fun b hb => ⟨L b,W b,selected b hb⟩⟩

theorem read_layout :
    ∃ F : ℕ × ℕ × ℕ → ℕ, Primrec F ∧ ∀ b, 8 ≤ b →
      ∃ (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b)),
        L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
        (∀ i, Mask.nullity (widths b) (physical L w) {i} = 0) ∧
        (∀ S, Mask.nullity (widths b) (physical L w) S < 162) ∧
        (∀ (i : Fin 5) x, F (b,i.val,(Binary.wordEquiv (b+b) x).val) =
          (Binary.wordEquiv (b+b) (L i x)).val) ∧
        (∀ (j : Fin 56) x, F (b,5+j.val,(Binary.wordEquiv (b+b) x).val) =
          (Binary.wordEquiv (b+b) (w j x)).val) := by
  let F (z : ℕ × ℕ × ℕ) := value z.1 (chooseCode z.1) z.2.1 z.2.2
  have hF : Primrec F :=
    Binary.row_rec (nat_add.comp fst fst)
      (Binary.row_rec (bits_rec fst) (chooseCode_rec.comp fst) (fst.comp snd)) (snd.comp snd)
  refine ⟨F,hF,fun b hb => ?_⟩
  obtain ⟨⟨_,c,h⟩,first,expand,one,small⟩ := selected b hb
  exact ⟨L b,W b,first,expand,one,small,c,h⟩

end Noncomputability.Layout
end

/- Noncomputability.LayoutFlat -/
section
/-! # Effective flattening of both physical Pauli coordinates -/
namespace Noncomputability.Layout
open Graph Primrec Sharing

/-- Word i starts at bit r·i of the flattened binary string. -/
theorem flattenWords_val {m r : ℕ} (x : Fin m → Word r) :
    (Binary.wordEquiv (m*r) (flattenWords m r x)).val =
      ∑ i, (Binary.wordEquiv r (x i)).val * 2^(r*i.val) := by
  let e : Fin m × Fin r ≃ Fin (m*r) := finProdFinEquiv
  rw [Binary.wordEquiv_val, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Binary.wordEquiv_val, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have bit : flattenWords m r x (e (i,j)) = x i j :=
    congrArg (fun t : Fin m × Fin r => x t.1 t.2) (e.symm_apply_apply (i,j))
  rw [bit, show (e (i,j)).val = j.val + r*i.val from rfl, pow_add, mul_assoc]

variable {α : Type} [Primcodable α]

/-- The number of registers is fixed. Their common width can vary with the input. -/
theorem flattenWords_rec {m : ℕ} {r : α → ℕ} (hr : Primrec r)
    {x : ∀ a, Fin m → Word (r a)} (hx : ∀ i, WRec (fun a => x a i)) :
    WRec (fun a => flattenWords m (r a) (x a)) := by
  have sum (s : Finset (Fin m)) :
      Primrec fun a => ∑ i ∈ s, (Binary.wordEquiv (r a) (x a i)).val * 2^(r a*i.val) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact const 0
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact nat_add.comp (nat_mul.comp (hx i)
        (Binary.pow_rec.comp (const 2) (nat_mul.comp hr (const i.val)))) ih
  exact (sum Finset.univ).of_eq fun a => (flattenWords_val (x a)).symm

variable {b : α → ℕ}

private theorem axis_rec (hb : Primrec b) (y : ∀ a, Axis (b a))
    (hc : ∀ i, WRec (fun a => (y a).1.1 i)) (hh : ∀ j, WRec (fun a => (y a).1.2 j))
    (hp : WRec (fun a => (y a).2)) :
    WRec (fun a => flattenAxis (b a) (y a)) := by
  have hr := nat_add.comp hb hb
  have h₃ := nat_mul.comp (const 3) hr
  have h₅₆ := nat_mul.comp (const 56) hr
  have c := flattenWords_rec hr (x := fun a => (y a).1.1) hc
  have h := flattenWords_rec hr (x := fun a => (y a).1.2) hh
  exact (c.concat h h₃).concat hp (nat_add.comp h₃ h₅₆)

/-- Flatten the shift and phase independently in control, helper, payload order. -/
theorem flat_rec (hb : Primrec b) {x : ∀ a, Data (b a)} (hx : DRec x) :
    (Primrec fun a => (Binary.wordEquiv (total (b a)) ((flat (b a) (x a)).1 0)).val) ∧
    (Primrec fun a => (Binary.wordEquiv (total (b a)) ((flat (b a) (x a)).2 0)).val) :=
  ⟨axis_rec hb (fun a => (axes (b a) (x a)).1)
    (fun i => (hx.1 i).1) (fun j => (hx.2.2 j).1) (hx.2.1.left (s := b) hb),
   axis_rec hb (fun a => (axes (b a) (x a)).2)
    (fun i => (hx.1 i).2) (fun j => (hx.2.2 j).2) (hx.2.1.right (s := b) hb)⟩

end Noncomputability.Layout
end

/- Noncomputability.LayoutUnflat -/
section
/-! # Effective conversion between physical labels and graph registers -/
namespace Noncomputability.Layout
open Graph Primrec FlagTables Sharing

variable {α : Type} [Primcodable α] {b : α → ℕ}

theorem total_rec (hb : Primrec b) : Primrec fun a => total (b a) :=
  let hr := nat_add.comp hb hb
  nat_add.comp (nat_add.comp (nat_mul.comp (const 3) hr) (nat_mul.comp (const 56) hr)) hb

private theorem one_val {r : ℕ} (x : Survival.Rows r 1) :
    (Binary.rowsEquiv r 1 x).val = (Binary.wordEquiv r (x 0)).val := by
  simp [Binary.rowsEquiv_val]

/-- The shift is the quotient and the phase the remainder in the label code. -/
theorem flat_label_rec (hb : Primrec b) {x : ∀ a, Data (b a)} (hx : DRec x) :
    LRec (fun a => flat (b a) (x a)) := by
  obtain ⟨hs,hp⟩ := flat_rec hb hx
  unfold LRec
  refine (nat_add.comp hp (nat_mul.comp (dimension_rec (total_rec hb) (const 1)) hs)).of_eq
    fun a => ?_
  let y := flat (b a) (x a)
  change _ = (Binary.rowsEquiv _ 1 y.2).val +
    2^(total (b a)*1) * (Binary.rowsEquiv _ 1 y.1).val
  rw [one_val, one_val]

/-- Reading a word from the flattened string is a radix digit extraction. -/
private theorem row_val {m r : ℕ} (x : Word (m*r)) (i : Fin m) :
    Binary.row r (Binary.wordEquiv (m*r) x).val i.val =
      (Binary.wordEquiv r ((flattenWords m r).symm x i)).val := by
  obtain ⟨y, rfl⟩ := (flattenWords m r).surjective x
  rw [AddEquiv.symm_apply_apply, ← Binary.row_eq y i, Binary.rowsEquiv_val, flattenWords_val]
  simp only [pow_mul]

private theorem unrows_rec {m : ℕ} {r : α → ℕ} (hr : Primrec r)
    {x : ∀ a, Word (m*r a)} (hx : WRec x) (i : Fin m) :
    WRec (fun a => (flattenWords m (r a)).symm (x a) i) :=
  (Binary.row_rec hr hx (const i.val)).of_eq fun a => row_val (x a) i

private theorem unaxis_rec (hb : Primrec b) {x : ∀ a, Word (total (b a))} (hx : WRec x) :
    (∀ i, WRec (fun a => ((flattenAxis (b a)).symm (x a)).1.1 i)) ∧
    (∀ j, WRec (fun a => ((flattenAxis (b a)).symm (x a)).1.2 j)) ∧
    WRec (fun a => ((flattenAxis (b a)).symm (x a)).2) := by
  have hr := nat_add.comp hb hb
  have hc := nat_mul.comp (const 3) hr
  have hh := nat_mul.comp (const 56) hr
  have both := hx.left (s := b) (nat_add.comp hc hh)
  have ctrl := both.left (s := fun a => 56 * (b a + b a)) hc
  have help := both.right (s := fun a => 56 * (b a + b a)) hc
  exact ⟨unrows_rec hr ctrl, unrows_rec hr help, hx.right (s := b) (nat_add.comp hc hh)⟩

/-- Recover all graph words, recombining the two b-bit payload coordinates. -/
theorem unflat_rec (hb : Primrec b) {x : ∀ a, Survival.Label (total (b a)) 1} (hx : LRec x) :
    DRec (fun a => (flat (b a)).symm (x a)) := by
  have hs : WRec (fun a => (x a).1 0) :=
    (hx.left (total_rec hb) (const 1)).of_eq fun a => one_val (x a).1
  have hp : WRec (fun a => (x a).2 0) :=
    (hx.right (total_rec hb) (const 1)).of_eq fun a => one_val (x a).2
  obtain ⟨cs,hs',ps⟩ := unaxis_rec hb hs
  obtain ⟨cp,hp',pp⟩ := unaxis_rec hb hp
  exact ⟨fun i => ⟨cs i, cp i⟩, ps.concat pp hb, fun j => ⟨hs' j, hp' j⟩⟩

end Noncomputability.Layout
end

/- Noncomputability.LayoutShear -/
section
/-! # Effective evaluation of the physical shear on arbitrary labels -/

namespace Noncomputability.Layout
open Graph RandomPair Primrec

variable {α : Type} [Primcodable α] {b : α → ℕ}

private theorem controlShift_rec {p : ∀ a, V (b a)} (hp : WRec p) :
    CRec (fun a => controlShift (p a)) := by
  intro i
  have hz := wzero (r := fun a => b a + b a)
  by_cases h : i = 0
  · simpa [controlShift,h] using And.intro hp hz
  · simpa [controlShift,h] using And.intro hz hz

private theorem correction_rec (hb : Primrec b) (k : Option Bool)
    (M : ∀ a, Change (V (b a))) (hM : MapRec (fun a x => M a x))
    {p : ∀ a, V (b a)} (hp : WRec p) :
    WRec (fun a => (correction k (M a) (p a)).1) ∧
    WRec (fun a => (correction k (M a) (p a)).2) := by
  rcases k with _|(_|_)
  · exact ⟨wzero,wzero⟩
  · exact ⟨wzero,(inverseTranspose_rec hb M hM).apply hp⟩
  · exact ⟨hp,wzero⟩

/-- Each output word uses only the input words, the graph signs and
the corrections computed from the payload. -/
theorem shear_rec (hb : Primrec b) (L : ∀ a, Fin 5 → Change (V (b a)))
    (w : ∀ a, Fin 56 → Change (V (b a)))
    (hL : ∀ i, MapRec (fun a x => L a i x)) (hw : ∀ i, MapRec (fun a x => w a i x))
    {x : ∀ a, Data (b a)} (hx : DRec x) :
    DRec (fun a => shear (signs (L a)) kind (w a) (x a)) := by
  have ctrl : CRec (fun a => (x a).1.1) := hx.1
  have hs := signs_rec hb L (fun i => transpose_rec hb (fun a => L a i) (hL i)) hx
  refine ⟨(ctrl.add hs hb).add (controlShift_rec hx.2.1) hb, hx.2.1, ?_⟩
  intro i
  obtain ⟨u,v⟩ := hx.2.2 i
  obtain ⟨p,q⟩ := correction_rec hb (kind i) (fun a => w a i) (hw i) hx.2.1
  exact ⟨((hw i).apply u).add p (nat_add.comp hb hb), v.add q (nat_add.comp hb hb)⟩

end Noncomputability.Layout
end

/- Noncomputability.LayoutUnshear -/
section
/-! # Effective recovery of the preimage of a graph label -/

namespace Noncomputability.Layout
open Graph RandomPair Primrec

variable {α : Type} [Primcodable α] {b : α → ℕ}

theorem DRec.eq {x y : ∀ a, Data (b a)} (hx : DRec x) (hy : DRec y) :
    PrimrecPred fun a => x a = y a := by
  have ctrl : PrimrecPred fun a => ∀ i, ((x a).1.1 i).1 = ((y a).1.1 i).1 ∧
      ((x a).1.1 i).2 = ((y a).1.1 i).2 :=
    finite_all fun i => ((hx.1 i).1.eq (hy.1 i).1).and ((hx.1 i).2.eq (hy.1 i).2)
  have help : PrimrecPred fun a => ∀ i, ((x a).2 i).1 = ((y a).2 i).1 ∧
      ((x a).2 i).2 = ((y a).2 i).2 :=
    finite_all fun i => ((hx.2.2 i).1.eq (hy.2.2 i).1).and ((hx.2.2 i).2.eq (hy.2.2 i).2)
  refine (ctrl.and ((hx.2.1.eq hy.2.1).and help)).of_eq fun a => ?_
  constructor
  · rintro ⟨c,p,h⟩
    exact Prod.ext (Prod.ext (funext fun i => Prod.ext (c i).1 (c i).2) p)
      (funext fun i => Prod.ext (h i).1 (h i).2)
  · intro e
    simp only [e, and_self, implies_true]

/-- Recover an arbitrary data label from a uniform equality test.
For each coordinate, test all labels that satisfy the given graph. -/
theorem drec_of_graph (hb : Primrec b) (x : ∀ a, Data (b a))
    (graph : ∀ (β : Type) [Primcodable β] (s : β → α), Primrec s →
      ∀ y : (z : β) → Data (b (s z)), DRec y → PrimrecPred fun z => x (s z) = y z) :
    DRec x := by
  have coord (F : ∀ k, Data k → V k)
      (hF : ∀ (γ : Type) [Primcodable γ] (r : γ → ℕ) (y : ∀ z, Data (r z)),
        DRec y → WRec (fun z => F (r z) (y z))) :
      WRec (fun a => F (b a) (x a)) := by
    apply wrec_of_graph (nat_add.comp hb hb)
    intro β _ s hs u hu
    have test : PrimrecPred fun z => ∀ y, x (s z) = y → F (b (s z)) y = u z := by
      apply data_all_rec (hb.comp hs)
      intro γ _ t ht y hy
      exact imp_rec (graph γ _ (hs.comp ht) y hy) ((hF γ _ y hy).eq (hu.comp ht))
    exact test.of_eq fun _ => ⟨fun h => h _ rfl, fun h _ e => e ▸ h⟩
  exact ⟨fun i => ⟨coord (fun _ y => (y.1.1 i).1) (fun _ _ _ _ h => (h.1 i).1),
      coord (fun _ y => (y.1.1 i).2) (fun _ _ _ _ h => (h.1 i).2)⟩,
    coord (fun _ y => y.1.2) (fun _ _ _ _ h => h.2.1),
    fun j => ⟨coord (fun _ y => (y.2 j).1) (fun _ _ _ _ h => (h.2.2 j).1),
      coord (fun _ y => (y.2 j).2) (fun _ _ _ _ h => (h.2.2 j).2)⟩⟩

/-- A uniformly effective permutation of the finite data labels has a
uniformly effective inverse. -/
theorem data_inverse_rec (hb : Primrec b) (E : ∀ a, Equiv.Perm (Data (b a)))
    (hE : ∀ (β : Type) [Primcodable β] (s : β → α), Primrec s →
      ∀ y : (z : β) → Data (b (s z)), DRec y → DRec (fun z => E (s z) (y z)))
    {x : ∀ a, Data (b a)} (hx : DRec x) : DRec (fun a => (E a).symm (x a)) := by
  apply drec_of_graph hb
  intro β _ s hs y hy
  exact ((hx.comp hs).eq (hE β s hs y hy)).of_eq fun z => (E (s z)).symm_apply_eq.symm

theorem unshear_rec (hb : Primrec b) (L : ∀ a, Fin 5 → Change (V (b a)))
    (w : ∀ a, Fin 56 → Change (V (b a)))
    (hL : ∀ i, MapRec (fun a x => L a i x)) (hw : ∀ i, MapRec (fun a x => w a i x))
    {x : ∀ a, Data (b a)} (hx : DRec x) :
    DRec (fun a => (shear (signs (L a)) kind (w a)).symm (x a)) := by
  refine data_inverse_rec hb (fun a => (shear (signs (L a)) kind (w a)).toEquiv) ?_ hx
  intro β _ s hs y hy
  exact shear_rec (hb.comp hs) (fun z => L (s z)) (fun z => w (s z))
    (fun i => (hL i).comp hs) (fun i => (hw i).comp hs) hy

end Noncomputability.Layout
end

/- Noncomputability.LayoutTransport -/
section
/-! # Effective conversion between block and physical Pauli labels

Both programs act on the entire alphabet, including the identity. In
particular the inverse can be used to test whether a physical Pauli is
retained by a mask specified in block coordinates.
-/
noncomputable section
namespace Noncomputability.Layout
open Graph RandomPair FlagTables Primrec
set_option maxHeartbeats 900000

def transport (b : ℕ) : Survival.Label (total b) 1 ≃+ Survival.Label (total b) 1 :=
  (flat b).symm.trans ((shear (signs (L b)) kind (W b)).trans (flat b))

theorem transport_apply (b : ℕ) (x : Mask.Label (widths b)) :
    transport b (flat b (pack b x)) = physical (L b) (W b) x := by
  simp only [transport, physical, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

variable {α : Type} [Primcodable α] {b : α → ℕ} {x : ∀ a, Survival.Label (total (b a)) 1}

theorem forward_rec (hb : Primrec b) (hx : LRec x) :
    LRec (fun a => transport (b a) (x a)) :=
  flat_label_rec hb (shear_rec hb (fun a => L (b a)) (fun a => W (b a))
    (fun i => (L_rec i).comp hb) (fun i => (W_rec i).comp hb) (unflat_rec hb hx))

theorem backward_rec (hb : Primrec b) (hx : LRec x) :
    LRec (fun a => (transport (b a)).symm (x a)) :=
  flat_label_rec hb (unshear_rec hb (fun a => L (b a)) (fun a => W (b a))
    (fun i => (L_rec i).comp hb) (fun i => (W_rec i).comp hb) (unflat_rec hb hx))

private theorem read_index {b m : ℕ} (x : Survival.Label b m) :
    FlagTables.read b m (labelEquiv b m x) = x := by
  unfold FlagTables.read
  rw [show Fin.ofNat _ (labelEquiv b m x).val = labelEquiv b m x from
    Fin.ext (Nat.mod_eq_of_lt (labelEquiv b m x).isLt)]
  exact Equiv.symm_apply_apply _ _

theorem effective_labels :
    ∃ (t : ℕ → ℕ) (F G : ℕ × ℕ → ℕ), Primrec t ∧ Primrec F ∧ Primrec G ∧
      ∀ b, 8 ≤ b → ∃ (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b)),
        Encodes b (t b) L w ∧ L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
        (∀ i, Mask.nullity (widths b) (physical L w) {i} = 0) ∧
        (∀ S, Mask.nullity (widths b) (physical L w) S < 162) ∧
        ∀ x : Mask.Label (widths b),
          let e := labelEquiv (total b) 1
          let j := (e (flat b (pack b x))).val
          let k := (e (physical L w x)).val
          F (b,j) = k ∧ G (b,k) = j := by
  let z (p : ℕ × ℕ) := FlagTables.read (total p.1) 1 p.2
  have hz : LRec z := read_rec (total_rec fst) (const 1) snd
  let F (p : ℕ × ℕ) := (labelEquiv (total p.1) 1 (transport p.1 (z p))).val
  let G (p : ℕ × ℕ) := (labelEquiv (total p.1) 1 ((transport p.1).symm (z p))).val
  refine ⟨chooseCode,F,G,chooseCode_rec,forward_rec fst hz,backward_rec fst hz,?_⟩
  intro b hb
  obtain ⟨tab,first,expand,one,small⟩ := selected b hb
  refine ⟨L b,W b,tab,first,expand,one,small,?_⟩
  intro x
  dsimp only [F,G,z]
  rw [read_index,read_index,← transport_apply,AddEquiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

end Noncomputability.Layout
end
end

/- Noncomputability.WordTwirl -/
section
/-! # One mask branch on the word register

One family of displacement unitaries works for every flag. The averaging
subgroup depends on the flag, so we pad each Kraus family with zeros to
put every branch on the same environment.
-/
noncomputable section
namespace Noncomputability.Mask

open Nonadditivity.Channels Sharing Finset
open scoped Matrix

section Padding

variable {B A G : Type} [Fintype B] [DecidableEq B] [Fintype A] [Fintype G]

private def pad (f : A ↪ G) (T : KrausChannel B B A) : KrausChannel B B G where
  kraus := Function.extend f T.kraus 0
  complete := by
    refine Eq.trans ?_ T.complete
    symm
    refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
    · intro g hg
      rw [Function.extend_apply' _ _ _ hg]
      simp
    · intro a
      rw [f.injective.extend_apply]

private theorem pad_adjoint (f : A ↪ G) (T : KrausChannel B B A) (P : Matrix B B ℂ) :
    (pad f T).adjointMap P = T.adjointMap P := by
  unfold KrausChannel.adjointMap
  symm
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro g hg
    simp [pad, Function.extend_apply' _ _ _ hg]
  · intro a
    simp only [pad, f.injective.extend_apply]

private theorem uniform_adjoint [Nonempty A] (U : A → unitary (Matrix B B ℂ))
    (P : Matrix B B ℂ) :
    (KrausChannel.uniformUnitary U).adjointMap P =
      (Fintype.card A : ℂ)⁻¹ • ∑ a, (U a).valᴴ * P * (U a).val := by
  rw [KrausChannel.adjointMap, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h : (0 : ℝ) ≤ 1 / Fintype.card A := by positivity
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h]
  simp

end Padding

variable {Ω : Type} (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)

private theorem word_displacements :
    ∃ U : Dual d → unitary (Matrix (Word b) (Word b) ℂ), ∀ φ z,
      (U φ).valᴴ * singleW d e z * (U φ).val = RealPauli.sign (φ z) • singleW d e z := by
  obtain ⟨V,hV⟩ := displacements d e
  let E : Word b ≃ Survival.Rows b 1 :=
    ⟨fun x _ => x, fun y => y 0, fun _ => rfl, fun y => funext fun i => congrArg y (Fin.eq_zero i).symm⟩
  let U (φ : Dual d) : unitary (Matrix (Word b) (Word b) ℂ) :=
    ⟨(V φ).val.submatrix E E, by
      rw [Unitary.mem_iff]
      have h := Unitary.mem_iff.mp (V φ).property
      simp only [Matrix.star_eq_conjTranspose] at h ⊢
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, h.1, h.2, Matrix.submatrix_one_equiv]
      exact ⟨rfl,rfl⟩⟩
  refine ⟨U,fun φ z => ?_⟩
  change ((V φ).val.submatrix E E)ᴴ * (RealPauli.W (e z)).submatrix E E *
    (V φ).val.submatrix E E = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    hV]
  rfl

/-- Every flag gives the desired multiplier on all single-word observables. -/
theorem word_twirl [Fintype Ω] [DecidableEq Ω] :
    ∃ N : Flag d → KrausChannel (Word b) (Word b) (Dual d), ∀ g z,
      (N g).adjointMap (singleW d e z) = if keep d g z then singleW d e z else 0 := by
  classical
  obtain ⟨U, hU⟩ := word_displacements d e
  let N (g : Flag d) : KrausChannel (Word b) (Word b) (Dual d) :=
    pad (⟨Subtype.val, Subtype.val_injective⟩ : ↥(erase d g) ↪ Dual d)
      (KrausChannel.uniformUnitary (fun a => U a.val))
  refine ⟨N, fun g z => ?_⟩
  unfold N
  rw [pad_adjoint, uniform_adjoint]
  simp_rw [hU]
  rw [← sum_smul, smul_smul]
  have mean := ReferencePurity.character_mean (erase d g) (fun φ => RealPauli.sign (φ z))
    (fun φ θ => RealPauli.sign_add (φ z) (θ z))
  rw [mean]
  by_cases h : keep d g z = true
  · simp [h, (keep_iff d g z).mp h]
  · simp only [if_neg h, if_neg (mt (keep_iff d g z).mpr h), zero_smul]

end Noncomputability.Mask
end
end

/- Noncomputability.SubgroupChannel -/
section
/-! # A common Kraus environment for all subgroup twirls -/

namespace Noncomputability.Mask
open Nonadditivity Channels RealPauli Finset
open scoped Matrix Classical

/-- Extending a Kraus family by zero preserves each of the sums defining
completeness, the channel, and its adjoint. -/
private theorem extend_sum {A G B : Type} [Fintype A] [Fintype G] (f : A ↪ G)
    (K : A → Matrix B B ℂ) (F : Matrix B B ℂ → Matrix B B ℂ) (hz : F 0 = 0) :
    (∑ g, F (Function.extend f K 0 g)) = ∑ a, F (K a) := by
  symm
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro g hg
    rw [Function.extend_apply' _ _ _ hg]
    exact hz
  · intro a
    rw [f.injective.extend_apply]

/-- The subgroup average keeps exactly the Pauli observables annihilated
by every member of the subgroup. The environment is the full dual group. -/
theorem subgroup_channel {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} (e : Label d ≃+ Survival.Label b m)
    (U : Dual d → unitary (Register b m)) (act : ActsBySigns d e U)
    (H : AddSubgroup (Dual d)) :
    ∃ T : KrausChannel (Survival.Rows b m) (Survival.Rows b m) (Dual d),
      (∀ X, T.map X = (KrausChannel.uniformUnitary (fun a : H => U a.val)).map X) ∧
      ∀ z, T.adjointMap (W (e z)) = if (∀ φ ∈ H, φ z = 0) then W (e z) else 0 := by
  let K := KrausChannel.uniformUnitary (fun a : H => U a.val)
  let f : H ↪ Dual d := ⟨Subtype.val,Subtype.val_injective⟩
  let T : KrausChannel (Survival.Rows b m) (Survival.Rows b m) (Dual d) :=
    ⟨Function.extend f K.kraus 0,
      (extend_sum f K.kraus (fun Y => Yᴴ * Y) (by simp)).trans K.complete⟩
  refine ⟨T, fun X => extend_sum f K.kraus (fun Y => Y * X * Yᴴ) (by simp), ?_⟩
  intro z
  refine (extend_sum f K.kraus (fun Y => Yᴴ * W (e z) * Y) (by simp)).trans ?_
  have term (a : H) : (K.kraus a)ᴴ * W (e z) * K.kraus a =
      ((Fintype.card H : ℂ)⁻¹ * sign (a.val z)) • W (e z) := by
    simp only [K, KrausChannel.uniformUnitary, KrausChannel.randomUnitary,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, act a.val z]
    have h : (0 : ℝ) ≤ 1 / Fintype.card H := by positivity
    rw [Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h]
    simp
  simp_rw [term]
  rw [← sum_smul, ← mul_sum, ReferencePurity.character_mean H
    (fun φ => sign (φ z)) (fun φ θ => sign_add (φ z) (θ z))]
  have trivial_on : (∀ a : H, sign (a.val z) = 1) ↔ ∀ φ ∈ H, φ z = 0 := by
    constructor
    · intro h φ hφ
      have hs : sign (φ z) = 1 := h ⟨φ,hφ⟩
      by_contra hn
      norm_num [sign,hn] at hs
    · intro h a
      rw [h _ a.property, sign_zero]
  simp only [trivial_on]
  split <;> simp

end Noncomputability.Mask
end

/- Noncomputability.LayoutMasks -/
section
/-! # Effective survival under the first ordinary mask

For a physical Pauli, first undo the graph corrections. Membership in
the retained blocks is now a test for zero on the other coordinates.
The same single-port displacements work at every public flag.
-/
noncomputable section
namespace Noncomputability.Layout
open Nonadditivity Channels Graph FlagTables Primrec
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192

def labels (b : ℕ) := physical (L b) (W b)

def maskTest (b : ℕ) (S : Finset Site) (z : Survival.Label (total b) 1) : Bool :=
  decide (Mask.support (widths b) ((labels b).symm z) ⊆ S)

variable {α : Type} [Primcodable α] {b : α → ℕ} {z : ∀ a, Survival.Label (total (b a)) 1}

theorem block_rec (hb : Primrec b) (hz : LRec z) (i : Site) :
    WRec (fun a => ((labels (b a)).symm (z a) i).1) ∧
    WRec (fun a => ((labels (b a)).symm (z a) i).2) := by
  have data := unflat_rec hb (backward_rec hb hz)
  have h : DRec (fun a => pack (b a) ((labels (b a)).symm (z a))) := by
    have one (a) : (flat (b a)).symm ((transport (b a)).symm (z a)) =
        pack (b a) ((labels (b a)).symm (z a)) := by
      apply (flat (b a)).injective
      rw [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_eq, transport_apply]
      exact ((labels (b a)).apply_symm_apply (z a)).symm
    simp_rw [one] at data
    exact data
  rcases i with ((i|j)|⟨⟩)
  · exact h.1 i
  · exact h.2.2 j
  · have payload : WRec (fun a => concat (b a) (b a)
        (((labels (b a)).symm (z a)) (.inr ()))) := h.2.1
    have h₁ := payload.left (s := b) hb
    have h₂ := payload.right (s := b) hb
    have cancel (a : α) := (concat (b a) (b a)).symm_apply_apply
      (((labels (b a)).symm (z a)) (.inr ()))
    simpa only [cancel] using! And.intro h₁ h₂

theorem maskTest_rec (hb : Primrec b) (hz : LRec z) (S : Finset Site) :
    PrimrecPred fun a => maskTest (b a) S (z a) = true := by
  have all : PrimrecPred fun a =>
      ∀ i : Site, (labels (b a)).symm (z a) i ≠ 0 → i ∈ S := by
    apply finite_all
    intro i
    obtain ⟨p,q⟩ := block_rec hb hz i
    have test : PrimrecPred fun a => (labels (b a)).symm (z a) i = 0 :=
      ((p.eq wzero).and (q.eq wzero)).of_eq fun a => by simp [Prod.ext_iff]
    exact imp_rec test.not ⟨fun _ => inferInstance,const (decide (i ∈ S))⟩
  exact all.of_eq fun a => by
    simp [maskTest,Mask.support,Finset.subset_iff]

abbrev Row (b : ℕ) := Survival.Rows (total b) 1
abbrev Env (b : ℕ) := Mask.Dual (widths b)
abbrev Branch (b : ℕ) := KrausChannel (Row b) (Row b) (Env b)

theorem mask_branches (b : ℕ) (U : Env b → unitary (RealPauli.Register (total b) 1))
    (act : Mask.ActsBySigns (widths b) (labels b) U) :
    ∃ T : Finset Site → Branch b,
      (∀ S X, (T S).map X = (KrausChannel.uniformUnitary
        (fun a : Mask.forget (widths b) S => U a.val)).map X) ∧
      ∀ S z, (T S).adjointMap (RealPauli.W z) =
        if maskTest b S z then RealPauli.W z else 0 := by
  choose T ht ha using fun S =>
    Mask.subgroup_channel (widths b) (labels b) U act (Mask.forget (widths b) S)
  refine ⟨T,ht,fun S z => ?_⟩
  obtain ⟨x,rfl⟩ := (labels b).surjective z
  rw [ha,maskTest, AddEquiv.symm_apply_apply]
  have iff : (∀ φ ∈ Mask.forget (widths b) S, φ x = 0) ↔ Mask.support (widths b) x ⊆ S := by
    constructor
    · intro h
      exact (Mask.forget_iff (widths b) S x).mpr fun φ => by
        rw [h _ φ.property, RealPauli.sign_zero]
    · exact fun h φ mem => mem x h
  simp only [iff, decide_eq_true_eq]

end Noncomputability.Layout
end
end

/- Noncomputability.HalfFlags -/
section
/-! # Effective flags for the second ordinary mask

Number the full product of the sixty general linear groups. Decoding
a flag returns one linear transformation per site. This is the same
sample space and law used in the entropy estimates.
-/
noncomputable section
namespace Noncomputability.Layout
open Graph FlagTables Primrec
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192

theorem width_rec {α : Type} [Primcodable α] {b : α → ℕ}
    (hb : Primrec b) (i : Site) : Primrec fun a => widths (b a) i := by
  cases i with
  | inl i => exact nat_add.comp hb hb
  | inr i => exact hb

abbrev Flags (b : ℕ) := Mask.Flag (widths b)
abbrev Index (b : ℕ) := Fin (Fintype.card (Flags b))

def readFlag (u : Site → ℕ × ℕ → ℕ) (b j : ℕ) : Flags b :=
  fun i => readBlock (widths b i) (u i (b,j))

theorem flag_data :
    Primrec (fun b => Fintype.card (Flags b)) ∧
    ∃ (E : ∀ b, Flags b ≃ Index b) (u : Site → ℕ × ℕ → ℕ),
      (∀ i, Primrec (u i)) ∧ ∀ b (g : Flags b) i,
        u i (b,(E b g).val) = ((blockEquiv (widths b i)).symm (g i)).val.val := by
  let m (b : ℕ) (i : Site) := 2^(tableBits (widths b i))
  have hm (i : Site) : Primrec (fun b => m b i) :=
    Binary.pow_rec.comp (const 2) (bits_rec (width_rec .id i))
  have bound (b : ℕ) (i : Site) : m b i ≤ 2^(tableBits (b+b)) := by
    have h : widths b i ≤ b+b := by cases i <;> simp [widths]
    have h' := Nat.add_le_add h h
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact Nat.mul_le_mul h' (Nat.pow_le_pow_right (by decide) h')
  obtain ⟨hc,E,u,hu,he⟩ := rank_array (bits_rec (nat_add.comp .id .id)) hm bound
    (fun b i => validBlock (widths b i)) (fun i => validBlock_rec (width_rec fst i) snd)
    (fun b i => blockEquiv (widths b i))
  refine ⟨hc,E,u,hu,fun b g i => ?_⟩
  rw [he, Equiv.symm_apply_apply]

theorem flag_index :
    Primrec (fun b => Fintype.card (Flags b)) ∧
    ∃ (E : ∀ b, Flags b ≃ Index b) (u : Site → ℕ × ℕ → ℕ),
      (∀ i, Primrec (u i)) ∧ ∀ b (g : Flags b), readFlag u b (E b g).val = g := by
  obtain ⟨hc,E,u,hu,he⟩ := flag_data
  refine ⟨hc,E,u,hu,fun b g => funext fun i => ?_⟩
  unfold readFlag
  rw [he, ← blockEquiv_apply, Equiv.apply_symm_apply]

theorem flag_tables :
    Primrec (fun b => Fintype.card (Mask.Flag (widths b))) ∧
    ∃ (E : ∀ b, Mask.Flag (widths b) ≃ Fin (Fintype.card (Mask.Flag (widths b))))
      (u : Site → ℕ × ℕ → ℕ), (∀ i, Primrec (u i)) ∧
    ∀ b (g : Mask.Flag (widths b)) i,
      let d := widths b i
      let c := u i (b,(E b g).val)
      c < 2^(tableBits d) ∧
      ∀ x, lookup (d+d) c (Graph.join d x) = Graph.join d (g i x) := by
  obtain ⟨hc,E,u,hu,he⟩ := flag_data
  refine ⟨hc,E,u,hu,fun b g i => ?_⟩
  dsimp only
  rw [he]
  exact ⟨((blockEquiv _).symm (g i)).val.isLt, table_spec _ _⟩

def halfTest (u : Site → ℕ × ℕ → ℕ) (b j : ℕ) (z : Survival.Label (total b) 1) : Bool :=
  Mask.keep (widths b) (readFlag u b j) ((labels b).symm z)

theorem halfTest_rec {u : Site → ℕ × ℕ → ℕ} (hu : ∀ i, Primrec (u i))
    {α : Type} [Primcodable α] {b j : α → ℕ} {z : ∀ a, Survival.Label (total (b a)) 1}
    (hb : Primrec b) (hj : Primrec j) (hz : LRec z) :
    PrimrecPred fun a => halfTest u (b a) (j a) (z a) = true := by
  have all : PrimrecPred fun a =>
      ∀ i, (readFlag u (b a) (j a) i ((labels (b a)).symm (z a) i)).2 = 0 := by
    apply finite_all
    intro i
    obtain ⟨hp,hq⟩ := block_rec hb hz i
    have w := readBlock_rec (width_rec hb i) ((hu i).comp (hb.pair hj))
      (x := fun a => (labels (b a)).symm (z a) i) hp hq
    exact w.eq wzero
  exact all.of_eq fun a => by simp only [halfTest, Mask.keep, decide_eq_true_eq]

end Noncomputability.Layout
end
end

/- Noncomputability.FilterEntryModel -/
section
/-! # Rational entries of a projection in Pauli coordinates -/

namespace Noncomputability.RealPauli
open Survival

/-- The coefficient taking the input matrix unit (u,v) to output entry (a,c).
The unnormalized Pauli matrices have squared norm equal to the register dimension. -/
def filterCoeff {b m : ℕ} (keep : Label b m → Bool) (u v a c : Rows b m) : ℚ :=
  ((∑ z : Label b m, if keep z then integerEntry z u v * integerEntry z a c else 0 : ℤ) : ℚ) /
    2^(b*m)

end Noncomputability.RealPauli
end

/- Noncomputability.FilterEntries -/
section
/-! # Exact matrix entries of a Pauli filter

Expand the adjoint of the output matrix unit and use trace duality.
Taking the adjoint in the expansion accounts for the skew-symmetric
members of the real Pauli basis.
-/

namespace Noncomputability.RealPauli
open Survival Nonadditivity.Channels Finset
open scoped Matrix

theorem filter_single {b m : ℕ} {K : Type} [Fintype K]
    (N : KrausChannel (Rows b m) (Rows b m) K) (keep : Label b m → Bool)
    (act : ∀ z, N.adjointMap (W z) = if keep z then W z else 0)
    (u v a c : Rows b m) :
    N.map (Matrix.single u v (1 : ℂ)) a c = (filterCoeff keep u v a c : ℂ) := by
  have hc : Fintype.card (Rows b m) = 2^(b*m) := by
    simp only [Rows, Sharing.Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  have h := congrArg (fun X : Matrix (Rows b m) (Rows b m) ℂ =>
    (Xᴴ * N.map (Matrix.single u v 1)).trace) (single_expansion W W_basis a c)
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_single, star_one,
    star_natCast, Matrix.conjTranspose_sum, star_star, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_single_mul, one_mul, Matrix.trace_sum,
    smul_eq_mul] at h
  simp only [hc, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [filterCoeff, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
    eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)), mul_comm, h, Int.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.trace_mul_comm, N.trace_duality, Matrix.trace_single_mul, one_smul,
    W_adjoint, N.adjointMap_smul, act]
  split
  · rw [← W_adjoint, Matrix.conjTranspose_apply, Int.cast_mul, integerEntry_cast,
      integerEntry_cast, mul_comm]
    rw [← integerEntry_cast z u v, star_intCast]
  · simp

end Noncomputability.RealPauli
end

/- Noncomputability.FilterProgram -/
section
/-! # Exact computation of the matrix entries of a Pauli filter

Enumerate each label once. A retained label contributes the product of two
Pauli entries, each determined by a shift test and one binary pairing.
-/
noncomputable section
namespace Noncomputability.RealPauli
open Survival FlagTables Binary Primrec

section Formula
variable {b m : ℕ}

/-- Row and column indices are given by their integer codes. -/
private def codedEntry (z : Label b m) (u v : ℕ) : Fraction :=
  if u = Binary.add b m v (rowsEquiv b m z.1) then
    if pairing b m (rowsEquiv b m z.2) v = 0 then (1,0,0) else (0,1,0)
  else (0,0,0)

private theorem codedEntry_eq (z : Label b m) (u v : Rows b m) :
    (codedEntry z (rowsEquiv b m u) (rowsEquiv b m v)).rat = (integerEntry z u v : ℚ) := by
  have shift : (rowsEquiv b m u).val = (rowsEquiv b m (v + z.1)).val ↔ u = v + z.1 :=
    Fin.ext_iff.symm.trans (rowsEquiv b m).injective.eq_iff
  simp only [codedEntry, Binary.add_eq, pairing_eq, shift, ZMod.val_eq_zero,
    integerEntry, integerSign]
  split_ifs <;> simp [Fraction.rat]

private def term (keep : Label b m → Bool) (u v a c i : ℕ) : Fraction :=
  let z := FlagTables.read b m i
  if keep z then (codedEntry z u v).times (codedEntry z a c) else (0,0,0)

private def filterCode (keep : Label b m → Bool) (u v a c : ℕ) : Fraction :=
  (Fraction.sum (2^(b*m) * 2^(b*m)) (term keep u v a c)).over (2^(b*m))

private theorem filterCode_eq (keep : Label b m → Bool) (u v a c : Rows b m) :
    (filterCode keep (rowsEquiv b m u) (rowsEquiv b m v)
      (rowsEquiv b m a) (rowsEquiv b m c)).rat = filterCoeff keep u v a c := by
  rw [filterCode, Fraction.rat_over _ _ (by positivity), Fraction.rat_sum,
    filterCoeff, Int.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine (Equiv.sum_comp (labelEquiv b m) (fun i =>
    (term keep (rowsEquiv b m u) (rowsEquiv b m v) (rowsEquiv b m a)
      (rowsEquiv b m c) i).rat)).symm.trans ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  have read : FlagTables.read b m (labelEquiv b m z).val = z := by
    simp [FlagTables.read, Fin.ofNat_eq_cast]
  simp only [term, read]
  split
  · rw [Fraction.rat_times, codedEntry_eq, codedEntry_eq, Int.cast_mul]
  · simp [Fraction.rat]

end Formula

variable {α : Type} [Primcodable α] {b m : α → ℕ}

private theorem codedEntry_rec (hb : Primrec b) (hm : Primrec m)
    {x : ∀ t, Label (b t) (m t)} (hx : LRec x)
    {u v : α → ℕ} (hu : Primrec u) (hv : Primrec v) :
    Primrec fun t => codedEntry (x t) (u t) (v t) :=
  Primrec.ite (Primrec.eq.comp hu (add_comp hb hm hv (hx.left hb hm)))
    (Primrec.ite (Primrec.eq.comp (pairing_comp hb hm (hx.right hb hm) hv) (const 0))
      (const (1,0,0)) (const (0,1,0))) (const (0,0,0))

/-- A uniformly decidable label filter has a uniform exact rational entry program. -/
theorem filter_program (hb : Primrec b) (hm : Primrec m)
    (keep : ∀ t, Label (b t) (m t) → Bool)
    (hk : ∀ (β : Type) [Primcodable β] (f : β → α), Primrec f →
      ∀ x : ∀ z, Label (b (f z)) (m (f z)), LRec x → PrimrecPred fun z => keep (f z) (x z) = true) :
    ∃ q : α × ℕ × ℕ × ℕ × ℕ → Fraction, Primrec q ∧
      ∀ t u v a c, (q (t, (rowsEquiv (b t) (m t) u).val, (rowsEquiv (b t) (m t) v).val,
        (rowsEquiv (b t) (m t) a).val, (rowsEquiv (b t) (m t) c).val)).rat =
          filterCoeff (keep t) u v a c := by
  refine ⟨fun p => filterCode (keep p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
    ?_, fun t => filterCode_eq (keep t)⟩
  let Args := α × ℕ × ℕ × ℕ × ℕ
  have ht : Primrec (fun p : Args => p.1) := fst
  have d := dimension_rec (hb.comp ht) (hm.comp ht)
  refine Fraction.over_rec.comp (Fraction.sum_rec
    (f := fun p : Args => term (keep p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (nat_mul.comp d d) ?_) d
  have hf : Primrec (fun z : Args × ℕ => z.1.1) := fst.comp fst
  have hb' := hb.comp hf
  have hm' := hm.comp hf
  have hz := read_rec hb' hm' snd
  have rest : Primrec (fun z : Args × ℕ => z.1.2) := snd.comp fst
  exact (Primrec.ite (hk _ _ hf _ hz) (Fraction.times_rec.comp
    (codedEntry_rec hb' hm' hz (fst.comp rest) (fst.comp (snd.comp rest)))
    (codedEntry_rec hb' hm' hz (fst.comp (snd.comp (snd.comp rest)))
      (snd.comp (snd.comp (snd.comp rest))))) (const (0,0,0))).to₂

end Noncomputability.RealPauli
end
end

/- Noncomputability.VariableFilter -/
section
/-! # Uniformly compiling a variable family of public Pauli filters

The numerical flag digit is an input to a single survival test. This
allows both the number of flags and the register dimensions to vary.
Uniform weights require just one integer division of each branch entry.
-/

namespace Noncomputability.Mask
open Nonadditivity Channels Sharing RealPauli FlagTables Primrec

theorem indexed_flag_choi {F K : Type} [Fintype F] [DecidableEq F] [Fintype K] {b m : ℕ}
    (E : F ≃ Fin (Fintype.card F)) (p : FlagLaw F)
    (T : F → KrausChannel (Survival.Rows b m) (Survival.Rows b m) K)
    (i j : Fin (2^(b*m))) (x y : Fin (Fintype.card F * 2^(b*m))) :
    (indexedFlag E p T).choi (i,x) (j,y) =
      if x.divNat = y.divNat then
        (p.weight (E.symm x.divNat) : ℂ) * (T (E.symm x.divNat)).map
          (Matrix.single ((Binary.rowsEquiv b m).symm i) ((Binary.rowsEquiv b m).symm j) 1)
          ((Binary.rowsEquiv b m).symm x.modNat) ((Binary.rowsEquiv b m).symm y.modNat)
      else 0 := by
  let r := Binary.rowsEquiv b m
  let e := (E.prodCongr r).trans finProdFinEquiv
  have unit : Matrix.single i j (1 : ℂ) =
      Matrix.reindex r r (Matrix.single (r.symm i) (r.symm j) 1) := by
    ext a c : 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.single_apply,
      r.symm.injective.eq_iff]
  change (((flagged p T).reindex r e).reindexKraus (Fintype.equivFin _)).map
    (Matrix.single i j 1) x y = _
  rw [KrausChannel.reindexKraus_map, unit, KrausChannel.reindex_map]
  change (flagged p T).map (Matrix.single (r.symm i) (r.symm j) 1)
    (E.symm x.divNat, r.symm x.modNat) (E.symm y.divNat, r.symm y.modNat) = _
  rw [flagged_entry]
  by_cases h : x.divNat = y.divNat
  · rw [if_pos (congrArg E.symm h), if_pos h]
  · rw [if_neg (E.symm.injective.ne h), if_neg h]

variable {α : Type} [Primcodable α]

/-- Assemble the diagonal flag blocks in the order of the two output digits. -/
private theorem uniform_table {d k : α → ℕ} (hd : Primrec d) (hc : Primrec k)
    (pos : ∀ t, 0 < k t) (q : (α × ℕ) × ℕ × ℕ × ℕ × ℕ → Fraction) (hq : Primrec q) :
    ∃ Q : α × ℕ × ℕ × ℕ × ℕ → Fraction, Primrec Q ∧
      ∀ t (i j : Fin (d t)) (x y : Fin (k t * d t)),
      ((Q (t,i.val,x.val,j.val,y.val)).rat : ℂ) =
        if x.divNat = y.divNat then
          (k t : ℂ)⁻¹ * ((q ((t,x.divNat.val),i.val,j.val,x.modNat.val,y.modNat.val)).rat : ℂ)
        else 0 := by
  let Args := α × ℕ × ℕ × ℕ × ℕ
  have ht : Primrec (fun z : Args => z.1) := fst
  have hx : Primrec (fun z : Args => z.2.2.1) := fst.comp (snd.comp snd)
  have hjy : Primrec (fun z : Args => z.2.2.2) := snd.comp (snd.comp snd)
  have hy := snd.comp hjy
  have size := hd.comp ht
  have flag := nat_div.comp hx size
  have code := hq.comp ((ht.pair flag).pair ((fst.comp snd).pair ((fst.comp hjy).pair
    ((nat_mod.comp hx size).pair (nat_mod.comp hy size)))))
  refine ⟨_, Primrec.ite (Primrec.eq.comp flag (nat_div.comp hy size))
    (Fraction.over_rec.comp code (hc.comp ht)) (const (0,0,0)), ?_⟩
  intro t i j x y
  let v := q ((t,x.divNat.val),i.val,j.val,x.modNat.val,y.modNat.val)
  change (((if x.divNat.val = y.divNat.val then v.over (k t) else (0,0,0) : Fraction).rat :
    ℂ)) = _
  simp only [Fin.val_inj]
  split
  · rw [Fraction.rat_over _ _ (pos t), Rat.cast_div, Rat.cast_natCast, div_eq_mul_inv, mul_comm]
  · simp [Fraction.rat]

/-- The flag alphabet need not itself be coded. Only its size and the
survival predicate in the specified digit order enter the program. -/
theorem compile_variable {F : α → Type} [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
    {K : α → Type} [∀ t, Fintype (K t)] {b m : α → ℕ} (hb : Primrec b) (hm : Primrec m)
    (hcard : Primrec (fun t => Fintype.card (F t)))
    (E : ∀ t, F t ≃ Fin (Fintype.card (F t))) (p : ∀ t, FlagLaw (F t))
    (unif : ∀ t i, (p t).weight i = (Fintype.card (F t) : ℝ)⁻¹)
    (T : ∀ t, F t → KrausChannel (Survival.Rows (b t) (m t)) (Survival.Rows (b t) (m t)) (K t))
    (keep : ∀ t, ℕ → Survival.Label (b t) (m t) → Bool)
    (hk : ∀ (β : Type) [Primcodable β] (f : β → α) (i : β → ℕ), Primrec f → Primrec i →
      ∀ x : ∀ z, Survival.Label (b (f z)) (m (f z)), LRec x →
        PrimrecPred fun z => keep (f z) (i z) (x z) = true)
    (act : ∀ t i z, (T t i).adjointMap (W z) = if keep t (E t i).val z then W z else 0) :
    ∃ s : α → MatrixCode, Primrec s ∧ ∀ t, Encodes (s t) (indexedFlag (E t) (p t) (T t)) := by
  have fst' : Primrec (fun z : α × ℕ => z.1) := fst
  obtain ⟨q,hq,eq⟩ := filter_program (hb.comp fst') (hm.comp fst')
    (fun z => keep z.1 z.2) (fun β _ f hf => hk β _ _ (fst.comp hf) (snd.comp hf))
  have hd := dimension_rec hb hm
  have pos (t) : 0 < Fintype.card (F t) := Fintype.card_pos_iff.mpr (p t).nonempty
  obtain ⟨Q,hQ,Qeq⟩ := uniform_table hd hcard pos q hq
  let arr (t : α) (i x j y : ℕ) := Q (t,i,x,j,y)
  refine ⟨fun t => MatrixCode.pack (2^(b t*m t)) (Fintype.card (F t) * 2^(b t*m t)) (arr t),
    MatrixCode.pack_rec (f := arr) hd (nat_mul.comp hcard hd) ?_, ?_⟩
  · exact hQ.comp ((fst.comp (fst.comp (fst.comp fst))).pair
      ((snd.comp (fst.comp (fst.comp fst))).pair
        ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))))
  · intro t
    refine ⟨fun i x j y => Q (t,i.val,x.val,j.val,y.val), MatrixCode.pack_eq _ _ (arr t), ?_⟩
    intro i x j y
    erw [indexed_flag_choi (E t) (p t) (T t) i j x y, Qeq]
    split
    · rw [unif, Complex.ofReal_inv, Complex.ofReal_natCast]
      let e := Binary.rowsEquiv (b t) (m t)
      have h := eq (t,x.divNat.val) (e.symm i) (e.symm j) (e.symm x.modNat) (e.symm y.modNat)
      erw [e.apply_symm_apply i, e.apply_symm_apply j,
        e.apply_symm_apply x.modNat, e.apply_symm_apply y.modNat] at h
      rw [filter_single _ _ (act t ((E t).symm x.divNat)), Equiv.apply_symm_apply, h]
    · rfl

end Noncomputability.Mask
end

/- Noncomputability.SecondMask -/
section
/-! # A Choi program for the uniform second mask

The flag at a site is an invertible binary change of coordinates.
A Pauli survives exactly when its second word vanishes in those coordinates.
-/
noncomputable section
namespace Noncomputability.Layout
open Nonadditivity Channels Graph Sharing
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192

def halfLaw (b : ℕ) : FlagLaw (Flags b) :=
  ⟨Mask.weight _, Mask.weight_nonneg _, Mask.weight_sum _⟩

theorem half_branches (b : ℕ) (U : Env b → unitary (RealPauli.Register (total b) 1))
    (act : Mask.ActsBySigns (widths b) (labels b) U) :
    ∃ T : Flags b → Branch b,
      (∀ g X, (T g).map X = (KrausChannel.uniformUnitary
        (fun a : Mask.erase (widths b) g => U a.val)).map X) ∧
      ∀ g z, (T g).adjointMap (RealPauli.W z) =
        if Mask.keep (widths b) g ((labels b).symm z) then RealPauli.W z else 0 := by
  choose T ht ha using fun g =>
    Mask.subgroup_channel (widths b) (labels b) U act (Mask.erase (widths b) g)
  refine ⟨T,ht,fun g z => ?_⟩
  obtain ⟨x,rfl⟩ := (labels b).surjective z
  rw [ha, AddEquiv.symm_apply_apply]
  have iff : (∀ φ ∈ Mask.erase (widths b) g, φ x = 0) ↔ Mask.keep (widths b) g x = true := by
    constructor
    · intro h
      exact (Mask.keep_iff (widths b) g x).mpr fun φ => by
        rw [h _ φ.property, RealPauli.sign_zero]
    · exact fun h φ mem => mem x h
  simp only [iff]

theorem second_program (U : ∀ b, Env b → unitary (RealPauli.Register (total b) 1))
    (act : ∀ b, Mask.ActsBySigns (widths b) (labels b) (U b)) :
    ∃ (E : ∀ b, Flags b ≃ Index b) (s : ℕ → MatrixCode), Primrec s ∧
    ∀ b, ∃ T : Flags b → Branch b,
      (∀ g X, (T g).map X = (KrausChannel.uniformUnitary
        (fun a : Mask.erase (widths b) g => U b a.val)).map X) ∧
      Noncomputability.Encodes (s b) (Mask.indexedFlag (E b) (halfLaw b) T) := by
  obtain ⟨hc,E,u,hu,he⟩ := flag_index
  choose T eq ha using fun b => half_branches b (U b) (act b)
  have unif (b) (g : Flags b) :
      (halfLaw b).weight g = (Fintype.card (Flags b) : ℝ)⁻¹ := one_div _
  have test (b) (g : Flags b) (z) : (T b g).adjointMap (RealPauli.W z) =
      if halfTest u b (E b g).val z then RealPauli.W z else 0 := by
    rw [ha,halfTest,he]
  obtain ⟨s,hs,enc⟩ := Mask.compile_variable (total_rec Primrec.id) (Primrec.const 1)
    hc E halfLaw unif T (halfTest u) (fun _ _ _ _ hf hi _ hx => halfTest_rec hu hf hi hx) test
  exact ⟨E,s,hs,fun b => ⟨T b,eq b,enc b⟩⟩

end Noncomputability.Layout
end
end


