-- Prove2me | solution 2 for OpenProblems.QEDM045.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T09:12:14.466582+00:00
-- url     : https://prove2.me/submissions/d52566bc-fbda-4be6-9246-e6a3ad4c9eb4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045
import Theorems.hex_09.hex_df.Thm_OpenProblems_QEDM045Aux_return_strips
set_option autoImplicit false
open OpenProblems.QEDM045

private lemma abc_lipschitz : LipschitzWith 2 abc := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro v w
  have hcoord : ∀ j : Fin 3, |v j - w j| ≤ dist v w := by
    intro j
    simpa [Real.dist_eq] using dist_le_pi_dist v w j
  change dist (abc v) (abc w) ≤ (2 : ℝ) * dist v w
  rw [dist_pi_le_iff (by positivity : 0 ≤ (2 : ℝ) * dist v w)]
  intro i
  fin_cases i <;> simp [abc, Real.dist_eq]
  · have h1 := Real.abs_sin_sub_sin_le (v 2) (w 2)
    have h2 := Real.abs_cos_sub_cos_le (v 1) (w 1)
    have h1' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have h2' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have hsum := abs_add_le (Real.sin (v 2) - Real.sin (w 2))
      (Real.cos (v 1) - Real.cos (w 1))
    have heq : Real.sin (v 2) + Real.cos (v 1) - (Real.sin (w 2) + Real.cos (w 1))
        = (Real.sin (v 2) - Real.sin (w 2)) + (Real.cos (v 1) - Real.cos (w 1)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 0) (w 0)
    have h2 := Real.abs_cos_sub_cos_le (v 2) (w 2)
    have h1' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have h2' : |v 2 - w 2| ≤ dist v w := hcoord 2
    have hsum := abs_add_le (Real.sin (v 0) - Real.sin (w 0))
      (Real.cos (v 2) - Real.cos (w 2))
    have heq : Real.sin (v 0) + Real.cos (v 2) - (Real.sin (w 0) + Real.cos (w 2))
        = (Real.sin (v 0) - Real.sin (w 0)) + (Real.cos (v 2) - Real.cos (w 2)) := by ring
    rw [heq]
    linarith
  · have h1 := Real.abs_sin_sub_sin_le (v 1) (w 1)
    have h2 := Real.abs_cos_sub_cos_le (v 0) (w 0)
    have h1' : |v 1 - w 1| ≤ dist v w := hcoord 1
    have h2' : |v 0 - w 0| ≤ dist v w := hcoord 0
    have hsum := abs_add_le (Real.sin (v 1) - Real.sin (w 1))
      (Real.cos (v 0) - Real.cos (w 0))
    have heq : Real.sin (v 1) + Real.cos (v 0) - (Real.sin (w 1) + Real.cos (w 0))
        = (Real.sin (v 1) - Real.sin (w 1)) + (Real.cos (v 0) - Real.cos (w 0)) := by ring
    rw [heq]
    linarith

private lemma flow_add (Φ : ℝ → R3 → R3) (hΦ : IsABCFlow Φ) (t s : ℝ) (x : R3) :
    Φ (t + s) x = Φ s (Φ t x) := by
  let f : ℝ → R3 := fun u => Φ (t + u) x
  let g : ℝ → R3 := fun u => Φ u (Φ t x)
  have hf : ∀ u : ℝ, HasDerivAt f (abc (f u)) u ∧ f u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    have hder := (hΦ x).2 (t + u)
    have hcomp := hder.comp_const_add t u
    simpa [f] using hcomp
  have hg : ∀ u : ℝ, HasDerivAt g (abc (g u)) u ∧ g u ∈ (Set.univ : Set R3) := by
    intro u
    refine ⟨?_, trivial⟩
    simpa [g] using (hΦ (Φ t x)).2 u
  have hv : ∀ u : ℝ, LipschitzOnWith (2 : NNReal) (fun y => abc y) (Set.univ : Set R3) := by
    intro u
    exact abc_lipschitz.lipschitzOnWith
  have hfun : f = g :=
    ODE_solution_unique_univ (v := fun _ y => abc y) (s := fun _ => Set.univ)
      (K := 2) (f := f) (g := g) hv hf hg (t₀ := 0)
      (by simpa [f, g] using (hΦ (Φ t x)).1.symm)
  have := congrFun hfun s
  simpa [f, g] using this

private def traceOK (Φ : ℝ → R3 → R3) (R : Bool → Set R3) (L : Bool → ℝ) (W : ℝ) :
    (n : ℕ) → (Fin n → Bool) → R3 → Prop
  | 0, _, _ => True
  | n+1, w, x => x ∈ R (w 0) ∧ ∃ t ∈ Set.Icc (L (w 0)) (L (w 0)+W),
      traceOK Φ R L W n (Fin.tail w) (Φ t x)

theorem solution : OpenProblems.QEDM045.Claim := by
  intro Φ hΦ
  obtain ⟨T,ε,δ,W,L,R,P,hT,hε,hδ,hW,hL,⟨A,hA,box⟩,ne,cross,tube⟩ :=
    OpenProblems.QEDM045Aux.return_strips Φ hΦ
  have realize (n : ℕ) (w : Fin n → Bool) (B : Set R3) (hb : B ∈ P) :
      ∃ x ∈ B, traceOK Φ R L W n w x := by
    induction n generalizing B with
    | zero =>
      obtain ⟨x,hx⟩ := ne B hb
      exact ⟨x,hx,trivial⟩
    | succ n ih =>
      obtain ⟨C,hc,back⟩ := cross B hb (w 0)
      obtain ⟨y,hy,tail⟩ := ih (Fin.tail w) C hc
      obtain ⟨x,hx,rx,t,ht,eq⟩ := back y hy
      exact ⟨x,hx,rx,t,ht,eq.symm ▸ tail⟩
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨ε,hε,Real.log 2 / T,div_pos (Real.log_pos (by norm_num)) hTpos,?_⟩
  intro N
  let n := T*N
  have hn : N ≤ n := by simpa [n] using Nat.mul_le_mul_right N hT
  choose f hf ok using fun w : Fin N → Bool => realize N w A hA
  have decode (x y : R3)
      (close : ∀ k : ℕ, k < n → torusDist (Φ k x) (Φ k y) ≤ ε)
      (m : ℕ) (w z : Fin m → Bool) (a b : ℝ) (ha : 0 ≤ a)
      (budget : a + T * (m : ℝ) ≤ (n : ℝ)) (drift : |a-b| ≤ δ+W)
      (hx : traceOK Φ R L W m w (Φ a x)) (hy : traceOK Φ R L W m z (Φ b y)) :
      w = z := by
    induction m generalizing a b with
    | zero => exact Subsingleton.elim _ _
    | succ m ih =>
      rw [traceOK] at hx hy
      obtain ⟨rx,t,⟨tl,tu⟩,restx⟩ := hx
      obtain ⟨ry,s,⟨sl,su⟩,resty⟩ := hy
      rw [Nat.cast_succ,mul_add,mul_one] at budget
      let k := ⌊a⌋₊
      have kl : (k : ℝ) ≤ a := Nat.floor_le ha
      have ku : a < (k : ℝ)+1 := Nat.lt_floor_add_one _
      have kn : k < n := by
        have pos : 0 ≤ (T : ℝ)*m := by positivity
        exact_mod_cast (show (k : ℝ) < n by linarith)
      have rel := tube _ _ _ rx _ ry ((k : ℝ)-a) ⟨by linarith,by linarith⟩ ((k : ℝ)-b)
      rw [show (k : ℝ)-a-(k-b) = -(a-b) by ring,abs_neg,
        ← flow_add Φ hΦ,← flow_add Φ hΦ,add_sub_cancel,add_sub_cancel] at rel
      obtain ⟨same,reset⟩ := rel drift (close k kn)
      rw [← same] at sl su
      rw [← flow_add Φ hΦ] at restx resty
      have tail := ih (Fin.tail w) (Fin.tail z) (a+t) (b+s)
        (by linarith [(hL (w 0)).1]) (by linarith [(hL (w 0)).2])
        (by rw [abs_le] at reset ⊢; constructor <;> linarith) restx resty
      funext i
      cases i using Fin.cases with
      | zero => exact same
      | succ i => exact congrFun tail i
  have sep (w z : Fin N → Bool) (diff : w ≠ z) :
      ∃ k : ℕ, k < n ∧ ε < torusDist (Φ k (f w)) (Φ k (f z)) := by
    by_contra! h
    apply diff
    apply decode (f w) (f z) h N w z 0 0 le_rfl
    · simp [n]
    · simp; linarith
    · rw [(hΦ _).1]; exact ok w
    · rw [(hΦ _).1]; exact ok z
  have inj : Function.Injective f := by
    intro w z eq
    by_contra diff
    obtain ⟨k,_,h⟩ := sep w z diff
    rw [eq] at h
    simp [torusDist,circDist] at h
    linarith
  refine ⟨n,hn,Finset.univ.image f,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    exact box _ (hf w)
  · intro x hx y hy diff
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact sep w z (fun h => diff (congrArg f h))
  · have eq : Real.log 2 / T * (n : ℝ) = N * Real.log 2 := by
      dsimp [n]
      rw [Nat.cast_mul]
      field_simp
    rw [eq,Real.exp_nat_mul,Real.exp_log (by norm_num),Finset.card_image_of_injective _ inj]
    simp
