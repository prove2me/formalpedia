-- Prove2me | Definitions.hex_09.hex_f8.Def_YuHalf_M408
-- name    : YuHalf_M408
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T06:59:13.694876+00:00
-- url     : https://prove2.me/theorems/09f8ec5c-aaf4-560a-9584-20e46d284675

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Definitions.hex_72.hex_7f.Def_YuHalf_M407
import Definitions.hex_28.hex_9e.Def_YuHalf_M400
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Soundness of the C-B2 Bernstein certificate engine (generic part)

Real-number semantics of the computational definitions of `QStab/Cert/ClosureDefs.lean`:

* `evalG φ l u = Σ φ(lᵢ) uⁱ` (power basis), `evalQ P m x` for 2D integer polynomials;
* `hevG φ n l s t = Σ φ(lᵢ) sⁱ t^{n-i}` (homogeneous / unnormalised Bernstein basis of degree `n`);
* `evalB2 N K G u v` (2D Bernstein array of bidegree `(N, K)` on `[0, 1]²`).

Main result: `checkPT_sound` — if `checkPT N K P a h c₀ e t = true` then `P(a + h u, v (c₀ + e u)) > 0` for all
`u, v ∈ [0, 1]`.
-/

namespace QStab.Sec9.CB2

/-! ## Equation lemmas for the recursor-based combinators -/

section Eqns

variable {α β : Type}

@[simp] lemma ladd_nil (add : α → α → α) (q : List α) : ladd add [] q = q := rfl
@[simp] lemma ladd_cons_nil (add : α → α → α) (a : α) (p : List α) : ladd add (a :: p) [] = a :: p := rfl
@[simp] lemma ladd_cons_cons (add : α → α → α) (a b : α) (p q : List α) :
    ladd add (a :: p) (b :: q) = add a b :: ladd add p q := rfl

@[simp] lemma lmap_nil (f : α → β) : lmap f [] = [] := rfl
@[simp] lemma lmap_cons (f : α → β) (a : α) (l : List α) : lmap f (a :: l) = f a :: lmap f l := rfl

lemma lmap_eq_map (f : α → β) (l : List α) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp] lemma lfoldl_nil (f : β → α → β) (b : β) : lfoldl f [] b = b := rfl
@[simp] lemma lfoldl_cons (f : β → α → β) (a : α) (l : List α) (b : β) :
    lfoldl f (a :: l) b = lfoldl f l (f b a) := rfl

@[simp] lemma lfoldr_nil (f : α → β → β) (b : β) : lfoldr f b [] = b := rfl
@[simp] lemma lfoldr_cons (f : α → β → β) (b : β) (a : α) (l : List α) :
    lfoldr f b (a :: l) = f a (lfoldr f b l) := rfl

@[simp] lemma iterN_zero (f : β → β) (b : β) : iterN f 0 b = b := rfl
@[simp] lemma iterN_succ (f : β → β) (n : ℕ) (b : β) : iterN f (n + 1) b = iterN f n (f b) := rfl

@[simp] lemma epGo_nil (add : α → α → α) (c p : α) : epGo add c [] p = [add c p] := rfl
@[simp] lemma epGo_cons (add : α → α → α) (c r p : α) (R : List α) :
    epGo add c (r :: R) p = add r p :: epGo add c R r := rfl

@[simp] lemma slGo_nil (add : α → α → α) (dbl : α → α) (d p : α) : slGo add dbl d [] p = [add d p] := rfl
@[simp] lemma slGo_cons (add : α → α → α) (dbl : α → α) (d h p : α) (H : List α) :
    slGo add dbl d (h :: H) p = add (dbl h) p :: slGo add dbl d H h := rfl

@[simp] lemma srGo_nil (add : α → α → α) (dbl : α → α) (p : α) : srGo add dbl [] p = [dbl p] := rfl
@[simp] lemma srGo_cons (add : α → α → α) (dbl : α → α) (g p : α) (G : List α) :
    srGo add dbl (g :: G) p = add g (dbl p) :: srGo add dbl G g := rfl

@[simp] lemma srStart_nil (add : α → α → α) (dbl : α → α) (d : α) : srStart add dbl d [] = [d] := rfl
@[simp] lemma srStart_cons (add : α → α → α) (dbl : α → α) (d g : α) (G : List α) :
    srStart add dbl d (g :: G) = add g d :: srGo add dbl G g := rfl

@[simp] lemma subR_nil (add : α → α → α) (dbl : α → α) : subR add dbl ([] : List α) = [] := rfl
@[simp] lemma subR_cons (add : α → α → α) (dbl : α → α) (d : α) (l : List α) :
    subR add dbl (d :: l) = srStart add dbl d (subR add dbl l) := rfl

@[simp] lemma mlGo_nil (a h p : ℤ) : mlGo a h [] p = [Int.mul h p] := rfl
@[simp] lemma mlGo_cons (a h r p : ℤ) (R : List ℤ) :
    mlGo a h (r :: R) p = Int.add (Int.mul a r) (Int.mul h p) :: mlGo a h R r := rfl

@[simp] lemma tsGo_nil (a h c : ℤ) : tsGo a h c [] = [c] := rfl
@[simp] lemma tsGo_cons (a h c r : ℤ) (R : List ℤ) :
    tsGo a h c (r :: R) = Int.add c (Int.mul a r) :: mlGo a h R r := rfl

@[simp] lemma taylor_nil (a h : ℤ) : taylor a h [] = [] := rfl
@[simp] lemma taylor_cons (a h c : ℤ) (l : List ℤ) : taylor a h (c :: l) = tsGo a h c (taylor a h l) := rfl

@[simp] lemma substRows_nil (a h c0 e : ℤ) (k : ℕ) : substRows a h c0 e [] k = [] := rfl
@[simp] lemma substRows_cons (a h c0 e : ℤ) (r : List ℤ) (P : List (List ℤ)) (k : ℕ) :
    substRows a h c0 e (r :: P) k = iterN (fun R => mlGo c0 e R 0) k (taylor a h r) :: substRows a h c0 e P (k + 1) :=
  rfl

end Eqns

/-! ## Lengths -/

section Lengths

variable {α : Type}

lemma length_epGo (add : α → α → α) (c : α) (R : List α) (p : α) :
    (epGo add c R p).length = R.length + 1 := by
  induction R generalizing p with
  | nil => rfl
  | cons r R ih => simp [ih]

lemma length_slGo (add : α → α → α) (dbl : α → α) (d : α) (H : List α) (p : α) :
    (slGo add dbl d H p).length = H.length + 1 := by
  induction H generalizing p with
  | nil => rfl
  | cons h H ih => simp [ih]

lemma length_srGo (add : α → α → α) (dbl : α → α) (G : List α) (p : α) :
    (srGo add dbl G p).length = G.length + 1 := by
  induction G generalizing p with
  | nil => rfl
  | cons g G ih => simp [ih]

lemma length_srStart (add : α → α → α) (dbl : α → α) (d : α) (G : List α) :
    (srStart add dbl d G).length = G.length + 1 := by
  cases G with
  | nil => rfl
  | cons g G => simp [length_srGo]

lemma length_subR (add : α → α → α) (dbl : α → α) (l : List α) :
    (subR add dbl l).length = l.length := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [length_srStart, ih]

lemma length_lfoldl_epGo (add : α → α → α) (z : α) (l R : List α) :
    (lfoldl (fun R c => epGo add c R z) l R).length = R.length + l.length := by
  induction l generalizing R with
  | nil => simp
  | cons c l ih => simp [ih, length_epGo]; omega

lemma length_toBL (add : α → α → α) (z : α) (p : List α) : (toBL add z p).length = p.length := by
  unfold toBL
  simp [length_lfoldl_epGo]

lemma length_lfoldl_slGo (add : α → α → α) (dbl : α → α) (z : α) (l H : List α) :
    (lfoldl (fun H d => slGo add dbl d H z) l H).length = H.length + l.length := by
  induction l generalizing H with
  | nil => simp
  | cons c l ih => simp [ih, length_slGo]; omega

lemma length_subL (add : α → α → α) (dbl : α → α) (z : α) (l : List α) :
    (subL add dbl z l).length = l.length := by
  unfold subL
  simp [length_lfoldl_slGo]

lemma length_lmap {β : Type} (f : α → β) (l : List α) : (lmap f l).length = l.length := by
  simp [lmap_eq_map]

lemma length_ladd (add : α → α → α) (p q : List α) :
    (ladd add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q => simp [ih]

end Lengths

/-! ## Power-basis semantics -/

/-- Power-basis evaluation `evalG φ l u = Σ φ(lᵢ) uⁱ`. -/
noncomputable def evalG {α : Type} (φ : α → ℝ) : List α → ℝ → ℝ
  | [], _ => 0
  | a :: l, u => φ a + u * evalG φ l u

/-- 1D integer power-basis evaluation. -/
noncomputable def evalP (l : List ℤ) (u : ℝ) : ℝ := evalG (fun c : ℤ => (c : ℝ)) l u

/-- 2D integer power-basis evaluation: `evalQ P m x = Σ_q x^q Σ_p P_{q,p} m^p`. -/
noncomputable def evalQ (P : List (List ℤ)) (m x : ℝ) : ℝ := evalG (fun r => evalP r m) P x

section PowerBasis

variable {α : Type}

@[simp] lemma evalG_nil (φ : α → ℝ) (u : ℝ) : evalG φ [] u = 0 := rfl
@[simp] lemma evalG_cons (φ : α → ℝ) (a : α) (l : List α) (u : ℝ) :
    evalG φ (a :: l) u = φ a + u * evalG φ l u := rfl

lemma evalG_ladd {add : α → α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b)
    (p q : List α) (u : ℝ) : evalG φ (ladd add p q) u = evalG φ p u + evalG φ q u := by
  induction p generalizing q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q => simp only [ladd_cons_cons, evalG_cons, hadd, ih]; ring

lemma evalG_lmap {β : Type} {f : α → β} {φ : α → ℝ} {ψ : β → ℝ} {c : ℝ} (hf : ∀ a, ψ (f a) = c * φ a)
    (l : List α) (u : ℝ) : evalG ψ (lmap f l) u = c * evalG φ l u := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lmap_cons, evalG_cons, hf, ih]; ring

lemma evalG_congr {φ ψ : α → ℝ} {l : List α} (h : ∀ a ∈ l, φ a = ψ a) (u : ℝ) :
    evalG φ l u = evalG ψ l u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [evalG_cons]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)]

lemma evalG_replicate {φ : α → ℝ} {z : α} (hz : φ z = 0) (k : ℕ) (u : ℝ) :
    evalG φ (List.replicate k z) u = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, hz, ih]

lemma evalG_append_zeros {φ : α → ℝ} {z : α} (hz : φ z = 0) (l : List α) (k : ℕ) (u : ℝ) :
    evalG φ (l ++ List.replicate k z) u = evalG φ l u := by
  induction l with
  | nil => simp [evalG_replicate hz]
  | cons a l ih => simp [ih]

lemma evalG_comp_lmap {β : Type} (f : α → β) (ψ : β → ℝ) (l : List α) (u : ℝ) :
    evalG ψ (lmap f l) u = evalG (fun a => ψ (f a)) l u := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

@[simp] lemma evalP_nil (u : ℝ) : evalP [] u = 0 := rfl
@[simp] lemma evalP_cons (a : ℤ) (l : List ℤ) (u : ℝ) : evalP (a :: l) u = (a : ℝ) + u * evalP l u := rfl

lemma evalP_padd (p q : List ℤ) (u : ℝ) : evalP (padd p q) u = evalP p u + evalP q u :=
  evalG_ladd (fun a b => by simp [Int.add_def]) p q u

lemma evalP_psmul (c : ℤ) (p : List ℤ) (u : ℝ) : evalP (psmul c p) u = (c : ℝ) * evalP p u :=
  evalG_lmap (fun a => by simp [Int.mul_def]) p u

lemma evalP_pmul (p q : List ℤ) (u : ℝ) : evalP (pmul p q) u = evalP p u * evalP q u := by
  cases q with
  | nil =>
    show evalP [] u = evalP p u * evalP [] u
    simp
  | cons b q =>
    induction p with
    | nil => show evalP [] u = _; simp
    | cons a p ih =>
      show evalP (padd (psmul a (b :: q)) (0 :: pmul p (b :: q))) u = _
      have e : evalP (0 :: pmul p (b :: q)) u = u * evalP (pmul p (b :: q)) u := by simp
      rw [evalP_padd, evalP_psmul, e, ih]
      simp only [evalP_cons]
      ring

@[simp] lemma evalQ_nil (m x : ℝ) : evalQ [] m x = 0 := rfl
@[simp] lemma evalQ_cons (r : List ℤ) (P : List (List ℤ)) (m x : ℝ) :
    evalQ (r :: P) m x = evalP r m + x * evalQ P m x := rfl

lemma evalQ_qadd (P Q : List (List ℤ)) (m x : ℝ) : evalQ (qadd P Q) m x = evalQ P m x + evalQ Q m x :=
  evalG_ladd (fun a b => evalP_padd a b m) P Q x

lemma evalQ_qsmul (c : ℤ) (P : List (List ℤ)) (m x : ℝ) : evalQ (qsmul c P) m x = (c : ℝ) * evalQ P m x :=
  evalG_lmap (fun a => evalP_psmul c a m) P x

lemma evalQ_lmap_pmul (r : List ℤ) (Q : List (List ℤ)) (m x : ℝ) :
    evalQ (lmap (pmul r) Q) m x = evalP r m * evalQ Q m x :=
  evalG_lmap (fun a => evalP_pmul r a m) Q x

lemma evalQ_qmul (P Q : List (List ℤ)) (m x : ℝ) : evalQ (qmul P Q) m x = evalQ P m x * evalQ Q m x := by
  cases Q with
  | nil => show evalQ [] m x = _; simp
  | cons b Q =>
    induction P with
    | nil => show evalQ [] m x = _; simp
    | cons r P ih =>
      show evalQ (qadd (lmap (pmul r) (b :: Q)) ([] :: qmul P (b :: Q))) m x = _
      have e : evalQ ([] :: qmul P (b :: Q)) m x = x * evalQ (qmul P (b :: Q)) m x := by simp
      rw [evalQ_qadd, evalQ_lmap_pmul, e, ih]
      simp only [evalQ_cons]
      ring

lemma evalQ_sumN (n : ℕ) (f : ℕ → List (List ℤ)) (m x : ℝ) :
    evalQ (sumN qadd [] n f) m x = ∑ i ∈ Finset.range n, evalQ (f i) m x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, evalQ_qadd, ih, Finset.sum_range_succ]

lemma evalP_replicate_zero (k : ℕ) (u : ℝ) : evalP (List.replicate k 0) u = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

lemma evalP_replicate_append_one (p : ℕ) (u : ℝ) : evalP (List.replicate p 0 ++ [1]) u = u ^ p := by
  induction p with
  | zero => simp
  | succ p ih => simp [List.replicate_succ, ih, pow_succ]; ring

lemma evalQ_replicate_nil_append (q : ℕ) (P : List (List ℤ)) (m x : ℝ) :
    evalQ (List.replicate q [] ++ P) m x = x ^ q * evalQ P m x := by
  induction q with
  | zero => simp
  | succ q ih => simp [List.replicate_succ, ih, pow_succ]; ring

lemma evalQ_mono2 (p q : ℕ) (m x : ℝ) : evalQ (mono2 p q) m x = m ^ p * x ^ q := by
  unfold mono2
  rw [evalQ_replicate_nil_append, evalQ_cons, evalP_replicate_append_one]
  simp; ring

end PowerBasis

@[simp] lemma Int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
@[simp] lemma Int_mul_eq (a b : ℤ) : Int.mul a b = a * b := rfl

/-! ## Homogeneous (unnormalised Bernstein) semantics -/

/-- Homogeneous evaluation of degree `n`: `hevG φ n l s t = Σ φ(lᵢ) sⁱ t^{n-i}`. -/
noncomputable def hevG {α : Type} (φ : α → ℝ) : ℕ → List α → ℝ → ℝ → ℝ
  | _, [], _, _ => 0
  | n, a :: l, s, t => φ a * t ^ n + s * hevG φ (n - 1) l s t

section Hom

variable {α : Type}

@[simp] lemma hevG_nil (φ : α → ℝ) (n : ℕ) (s t : ℝ) : hevG φ n [] s t = 0 := rfl
@[simp] lemma hevG_cons (φ : α → ℝ) (n : ℕ) (a : α) (l : List α) (s t : ℝ) :
    hevG φ n (a :: l) s t = φ a * t ^ n + s * hevG φ (n - 1) l s t := rfl

lemma hevG_ladd {add : α → α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b)
    (n : ℕ) (p q : List α) (s t : ℝ) :
    hevG φ n (ladd add p q) s t = hevG φ n p s t + hevG φ n q s t := by
  induction p generalizing n q with
  | nil => simp
  | cons a p ih =>
    cases q with
    | nil => simp
    | cons b q => simp only [ladd_cons_cons, hevG_cons, hadd, ih]; ring

lemma hevG_lmap {β : Type} {f : α → β} {φ : α → ℝ} {ψ : β → ℝ} {c : ℝ} (hf : ∀ a, ψ (f a) = c * φ a)
    (n : ℕ) (l : List α) (s t : ℝ) : hevG ψ n (lmap f l) s t = c * hevG φ n l s t := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp only [lmap_cons, hevG_cons, hf, ih]; ring

lemma hevG_congr {φ ψ : α → ℝ} {l : List α} (h : ∀ a ∈ l, φ a = ψ a) (n : ℕ) (s t : ℝ) :
    hevG φ n l s t = hevG ψ n l s t := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    simp only [hevG_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

lemma hevG_const_mul (φ : α → ℝ) (c : ℝ) (n : ℕ) (l : List α) (s t : ℝ) :
    hevG (fun a => c * φ a) n l s t = c * hevG φ n l s t := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => simp only [hevG_cons, ih]; ring

lemma hevG_comp_lmap {β : Type} (f : α → β) (ψ : β → ℝ) (n : ℕ) (l : List α) (s t : ℝ) :
    hevG ψ n (lmap f l) s t = hevG (fun a => ψ (f a)) n l s t := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Homogeneity: `hevG φ n l (c s) (c t) = cⁿ hevG φ n l s t` (for `length l ≤ n + 1`). -/
lemma hevG_mul_mul (φ : α → ℝ) {n : ℕ} {l : List α} (hl : l.length ≤ n + 1) (c s t : ℝ) :
    hevG φ n l (c * s) (c * t) = c ^ n * hevG φ n l s t := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons] at hl
    rcases n with _ | n
    · have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl0
      simp
    · simp only [hevG_cons, Nat.add_sub_cancel]
      rw [ih (by omega)]
      ring

/-- Appending a top coefficient: `hevG φ k (l ++ [d]) s T = T · hevG φ (k-1) l s T + φ d sᵏ`. -/
lemma hevG_append_single (φ : α → ℝ) {k : ℕ} {l : List α} (hl : l.length = k) (d : α) (s T : ℝ) :
    hevG φ k (l ++ [d]) s T = T * hevG φ (k - 1) l s T + φ d * s ^ k := by
  induction l generalizing k with
  | nil => subst hl; simp
  | cons a l ih =>
    simp only [List.length_cons] at hl
    subst hl
    simp only [List.cons_append, hevG_cons, Nat.add_sub_cancel]
    rw [ih rfl]
    ring

/-- The elevation-and-push pass. -/
lemma hevG_epGo {add : α → α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b) (c : α) :
    ∀ {k : ℕ} {R : List α}, R.length = k → ∀ (p : α) (s t : ℝ),
      hevG φ k (epGo add c R p) s t = φ p * t ^ k + (s + t) * hevG φ (k - 1) R s t + φ c * s ^ k := by
  intro k R
  induction R generalizing k with
  | nil => intro hk p s t; subst hk; simp [hadd]; ring
  | cons r R ih =>
    intro hk p s t
    simp only [List.length_cons] at hk
    subst hk
    simp only [epGo_cons, hevG_cons, hadd, Nat.add_sub_cancel]
    rw [ih rfl]
    ring

lemma hevG_lfoldl_epGo {add : α → α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b)
    {z : α} (hz : φ z = 0) (u : ℝ) : ∀ (l R : List α),
      hevG φ (R.length + l.length - 1) (lfoldl (fun R c => epGo add c R z) l R) u (1 - u) =
        hevG φ (R.length - 1) R u (1 - u) + u ^ R.length * evalG φ l u := by
  intro l
  induction l with
  | nil => intro R; simp
  | cons c l ih =>
    intro R
    simp only [lfoldl_cons, List.length_cons]
    have hlen := length_epGo add c R z
    have h1 := ih (epGo add c R z)
    rw [hlen] at h1
    rw [show R.length + (l.length + 1) - 1 = R.length + 1 + l.length - 1 by omega, h1,
      Nat.add_sub_cancel, hevG_epGo hadd c rfl z u (1 - u), hz, evalG_cons]
    ring

/-- Power basis to homogeneous Bernstein basis. -/
lemma hevG_toBL {add : α → α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b)
    {z : α} (hz : φ z = 0) {n : ℕ} {p : List α} (hp : p.length = n + 1) (u : ℝ) :
    hevG φ n (toBL add z p) u (1 - u) = evalG φ p u := by
  have h := hevG_lfoldl_epGo hadd hz u p []
  simp only [List.length_nil, hp, Nat.add_sub_cancel, hevG_nil, pow_zero, one_mul, zero_add] at h
  exact h

/-- The left-halving pass. -/
lemma hevG_slGo {add : α → α → α} {dbl : α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b)
    (hdbl : ∀ a, φ (dbl a) = 2 * φ a) (d : α) :
    ∀ {k : ℕ} {H : List α}, H.length = k → ∀ (p : α) (s t : ℝ),
      hevG φ k (slGo add dbl d H p) s t = (s + 2 * t) * hevG φ (k - 1) H s t + φ p * t ^ k + φ d * s ^ k := by
  intro k H
  induction H generalizing k with
  | nil => intro hk p s t; subst hk; simp [hadd]; ring
  | cons h H ih =>
    intro hk p s t
    simp only [List.length_cons] at hk
    subst hk
    simp only [slGo_cons, hevG_cons, hadd, hdbl, Nat.add_sub_cancel]
    rw [ih rfl]
    ring

lemma hevG_lfoldl_slGo {add : α → α → α} {dbl : α → α} {φ : α → ℝ}
    (hadd : ∀ a b, φ (add a b) = φ a + φ b) (hdbl : ∀ a, φ (dbl a) = 2 * φ a) {z : α} (hz : φ z = 0)
    (s t : ℝ) : ∀ (l R pre : List α), R.length = pre.length →
      hevG φ (R.length - 1) R s t = hevG φ (pre.length - 1) pre s (s + 2 * t) →
      hevG φ (R.length + l.length - 1) (lfoldl (fun H d => slGo add dbl d H z) l R) s t =
        hevG φ (pre.length + l.length - 1) (pre ++ l) s (s + 2 * t) := by
  intro l
  induction l with
  | nil => intro R pre hlen h; simpa using h
  | cons d l ih =>
    intro R pre hlen h
    simp only [lfoldl_cons, List.length_cons]
    have hR' := length_slGo add dbl d R z
    have hpre' : (pre ++ [d]).length = pre.length + 1 := by simp
    have key : hevG φ ((slGo add dbl d R z).length - 1) (slGo add dbl d R z) s t =
        hevG φ ((pre ++ [d]).length - 1) (pre ++ [d]) s (s + 2 * t) := by
      rw [hR', hpre', Nat.add_sub_cancel, Nat.add_sub_cancel, hevG_slGo hadd hdbl d rfl z s t, hz,
        hevG_append_single φ rfl d s (s + 2 * t), h, hlen]
      ring
    have h2 := ih (slGo add dbl d R z) (pre ++ [d]) (by rw [hR', hpre', hlen]) key
    rw [hR', hpre'] at h2
    rw [show R.length + (l.length + 1) - 1 = R.length + 1 + l.length - 1 by omega, h2,
      show pre.length + 1 + l.length - 1 = pre.length + (l.length + 1) - 1 by omega]
    simp

/-- Left half: `hevG φ n (subL l) s t = hevG φ n l s (s + 2t)`. -/
lemma hevG_subL {add : α → α → α} {dbl : α → α} {φ : α → ℝ}
    (hadd : ∀ a b, φ (add a b) = φ a + φ b) (hdbl : ∀ a, φ (dbl a) = 2 * φ a) {z : α} (hz : φ z = 0)
    {n : ℕ} {l : List α} (hl : l.length = n + 1) (s t : ℝ) :
    hevG φ n (subL add dbl z l) s t = hevG φ n l s (s + 2 * t) := by
  have h := hevG_lfoldl_slGo hadd hdbl hz s t l [] [] rfl (by simp)
  unfold subL
  simpa [hl] using h

/-- The right-halving inner pass. -/
lemma hevG_srGo {add : α → α → α} {dbl : α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b)
    (hdbl : ∀ a, φ (dbl a) = 2 * φ a) :
    ∀ {k : ℕ} {G : List α}, G.length = k → ∀ (p : α) (s t : ℝ),
      hevG φ k (srGo add dbl G p) s t = (2 * s + t) * hevG φ (k - 1) G s t + 2 * φ p * t ^ k := by
  intro k G
  induction G generalizing k with
  | nil => intro hk p s t; subst hk; simp [hdbl]
  | cons g G ih =>
    intro hk p s t
    simp only [List.length_cons] at hk
    subst hk
    simp only [srGo_cons, hevG_cons, hadd, hdbl, Nat.add_sub_cancel]
    rw [ih rfl]
    ring

lemma hevG_srStart {add : α → α → α} {dbl : α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b)
    (hdbl : ∀ a, φ (dbl a) = 2 * φ a) (d : α) {k : ℕ} {G : List α} (hG : G.length = k) (s t : ℝ) :
    hevG φ k (srStart add dbl d G) s t = (2 * s + t) * hevG φ (k - 1) G s t + φ d * t ^ k := by
  cases G with
  | nil => subst hG; simp
  | cons g G =>
    simp only [List.length_cons] at hG
    subst hG
    simp only [srStart_cons, hevG_cons, hadd, Nat.add_sub_cancel]
    rw [hevG_srGo hadd hdbl rfl]
    ring

/-- Right half: `hevG φ n (subR l) s t = hevG φ n l (2s + t) t`. -/
lemma hevG_subR {add : α → α → α} {dbl : α → α} {φ : α → ℝ} (hadd : ∀ a b, φ (add a b) = φ a + φ b)
    (hdbl : ∀ a, φ (dbl a) = 2 * φ a) (s t : ℝ) : ∀ (l : List α),
      hevG φ (l.length - 1) (subR add dbl l) s t = hevG φ (l.length - 1) l (2 * s + t) t := by
  intro l
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [subR_cons, List.length_cons, Nat.add_sub_cancel, hevG_cons]
    rw [hevG_srStart hadd hdbl d (length_subR add dbl l), ih]
    ring

lemma hevG_nonneg {φ : α → ℝ} {l : List α} (hl : ∀ a ∈ l, 0 ≤ φ a) (n : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : 0 ≤ hevG φ n l s t := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp only [hevG_cons]
    have h1 : 0 ≤ φ a * t ^ n := mul_nonneg (hl a List.mem_cons_self) (pow_nonneg ht n)
    have h2 : 0 ≤ s * hevG φ (n - 1) l s t :=
      mul_nonneg hs (ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) (n - 1))
    linarith

lemma hevG_pos {φ : α → ℝ} {n : ℕ} {l : List α} (hlen : l.length = n + 1) (hl : ∀ a ∈ l, 0 < φ a)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) : 0 < hevG φ n l s t := by
  induction l generalizing n with
  | nil => simp at hlen
  | cons a l ih =>
    simp only [List.length_cons] at hlen
    simp only [hevG_cons]
    have ha := hl a List.mem_cons_self
    have hl' : ∀ b ∈ l, 0 < φ b := fun b hb => hl b (List.mem_cons_of_mem a hb)
    rcases lt_or_eq_of_le ht with htp | ht0
    · have h1 : 0 < φ a * t ^ n := mul_pos ha (pow_pos htp n)
      have h2 : 0 ≤ s * hevG φ (n - 1) l s t :=
        mul_nonneg hs (hevG_nonneg (fun b hb => (hl' b hb).le) (n - 1) hs ht)
      linarith
    · subst ht0
      have hsp : 0 < s := by linarith
      rcases n with _ | n
      · have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hl0
        simpa using ha
      · have h1 : φ a * (0 : ℝ) ^ (n + 1) = 0 := by simp
        rw [h1, zero_add, Nat.add_sub_cancel]
        exact mul_pos hsp (ih (by omega) hl')

lemma hevG_halfL (φ : α → ℝ) {n : ℕ} {l : List α} (hl : l.length ≤ n + 1) (w : ℝ) :
    hevG φ n l w (w + 2 * (1 - w)) = 2 ^ n * hevG φ n l (w / 2) (1 - w / 2) := by
  have h := hevG_mul_mul φ hl 2 (w / 2) (1 - w / 2)
  have e1 : (2 : ℝ) * (w / 2) = w := by ring
  have e2 : (2 : ℝ) * (1 - w / 2) = w + 2 * (1 - w) := by ring
  rw [e1, e2] at h
  exact h

lemma hevG_halfR (φ : α → ℝ) {n : ℕ} {l : List α} (hl : l.length ≤ n + 1) (w : ℝ) :
    hevG φ n l (2 * w + (1 - w)) (1 - w) = 2 ^ n * hevG φ n l ((1 + w) / 2) (1 - (1 + w) / 2) := by
  have h := hevG_mul_mul φ hl 2 ((1 + w) / 2) (1 - (1 + w) / 2)
  have e1 : (2 : ℝ) * ((1 + w) / 2) = 2 * w + (1 - w) := by ring
  have e2 : (2 : ℝ) * (1 - (1 + w) / 2) = 1 - w := by ring
  rw [e1, e2] at h
  exact h

end Hom

/-! ## 2D Bernstein arrays -/

/-- Evaluation of an integer row as a homogeneous polynomial of degree `N` at `(u, 1 - u)`. -/
noncomputable def rowEval (N : ℕ) (u : ℝ) (r : List ℤ) : ℝ := hevG (fun c : ℤ => (c : ℝ)) N r u (1 - u)

/-- Evaluation of a 2D Bernstein array of bidegree `(N, K)` at `(u, v)`. -/
noncomputable def evalB2 (N K : ℕ) (G : List (List ℤ)) (u v : ℝ) : ℝ := hevG (rowEval N u) K G v (1 - v)

lemma cast_hadd : ∀ x y : ℤ, (((Int.add x y : ℤ)) : ℝ) = (x : ℝ) + (y : ℝ) := fun x y => by simp
lemma cast_hdbl : ∀ x : ℤ, (((Int.add x x : ℤ)) : ℝ) = 2 * (x : ℝ) := fun x => by simp; ring
lemma cast_hz : (((0 : ℤ)) : ℝ) = 0 := by simp

lemma rowEval_ladd (N : ℕ) (u : ℝ) (a b : List ℤ) :
    rowEval N u (ladd Int.add a b) = rowEval N u a + rowEval N u b :=
  hevG_ladd (φ := fun c : ℤ => (c : ℝ)) cast_hadd N a b u (1 - u)

lemma rowEval_dblRow (N : ℕ) (u : ℝ) (r : List ℤ) : rowEval N u (dblRow r) = 2 * rowEval N u r :=
  hevG_lmap (φ := fun c : ℤ => (c : ℝ)) (ψ := fun c : ℤ => (c : ℝ)) cast_hdbl N r u (1 - u)

@[simp] lemma rowEval_nil (N : ℕ) (u : ℝ) : rowEval N u [] = 0 := rfl

lemma rowEval_subL {N : ℕ} {r : List ℤ} (hr : r.length = N + 1) (w : ℝ) :
    rowEval N w (subL Int.add (fun x => Int.add x x) 0 r) = 2 ^ N * rowEval N (w / 2) r := by
  unfold rowEval
  rw [hevG_subL (φ := fun c : ℤ => (c : ℝ)) cast_hadd cast_hdbl cast_hz hr, hevG_halfL _ hr.le]

lemma rowEval_subR {N : ℕ} {r : List ℤ} (hr : r.length = N + 1) (w : ℝ) :
    rowEval N w (subR Int.add (fun x => Int.add x x) r) = 2 ^ N * rowEval N ((1 + w) / 2) r := by
  unfold rowEval
  have h := hevG_subR (φ := fun c : ℤ => (c : ℝ)) cast_hadd cast_hdbl w (1 - w) r
  rw [hr, Nat.add_sub_cancel] at h
  rw [h, hevG_halfR _ hr.le]

lemma dimsOK_spec {N K : ℕ} {G : List (List ℤ)} (h : dimsOK N K G = true) :
    G.length = K + 1 ∧ ∀ r ∈ G, r.length = N + 1 := by
  unfold dimsOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

lemma dimsLe_spec {N K : ℕ} {Q : List (List ℤ)} (h : dimsLe N K Q = true) :
    Q.length ≤ K + 1 ∧ ∀ r ∈ Q, r.length ≤ N + 1 := by
  unfold dimsLe at h
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

lemma isPos_spec {a : ℤ} (h : isPos a = true) : 0 < a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => simp [isPos] at h
    | succ n =>
      have h1 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n
      exact h1
  | negSucc n => simp [isPos] at h

/-- Halving in `u`. -/
lemma evalB2_su_left {N K : ℕ} {G : List (List ℤ)} (hG : ∀ r ∈ G, r.length = N + 1) (w v : ℝ) :
    evalB2 N K (lmap (subL Int.add (fun x => Int.add x x) 0) G) w v = 2 ^ N * evalB2 N K G (w / 2) v := by
  unfold evalB2
  rw [hevG_comp_lmap, hevG_congr (fun r hr => rowEval_subL (hG r hr) w), hevG_const_mul]

lemma evalB2_su_right {N K : ℕ} {G : List (List ℤ)} (hG : ∀ r ∈ G, r.length = N + 1) (w v : ℝ) :
    evalB2 N K (lmap (subR Int.add (fun x => Int.add x x)) G) w v = 2 ^ N * evalB2 N K G ((1 + w) / 2) v := by
  unfold evalB2
  rw [hevG_comp_lmap, hevG_congr (fun r hr => rowEval_subR (hG r hr) w), hevG_const_mul]

/-- Halving in `v`. -/
lemma evalB2_sv_left {N K : ℕ} {G : List (List ℤ)} (hG : G.length = K + 1) (u w : ℝ) :
    evalB2 N K (subL (ladd Int.add) dblRow [] G) u w = 2 ^ K * evalB2 N K G u (w / 2) := by
  unfold evalB2
  rw [hevG_subL (rowEval_ladd N u) (rowEval_dblRow N u) (rowEval_nil N u) hG, hevG_halfL _ hG.le]

lemma evalB2_sv_right {N K : ℕ} {G : List (List ℤ)} (hG : G.length = K + 1) (u w : ℝ) :
    evalB2 N K (subR (ladd Int.add) dblRow G) u w = 2 ^ K * evalB2 N K G u ((1 + w) / 2) := by
  unfold evalB2
  have h := hevG_subR (rowEval_ladd N u) (rowEval_dblRow N u) w (1 - w) G
  rw [hG, Nat.add_sub_cancel] at h
  rw [h, hevG_halfR _ hG.le]

/-- Soundness of the split-tree check. -/
theorem checkT_sound {N K : ℕ} : ∀ (t : STree) (G : List (List ℤ)), checkT N K t G = true →
    ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 < evalB2 N K G u v := by
  intro t
  induction t with
  | leaf =>
    intro G h u v hu0 hu1 hv0 hv1
    simp only [checkT, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hdims, hpos⟩ := h
    obtain ⟨hlen, hrows⟩ := dimsOK_spec hdims
    unfold evalB2
    refine hevG_pos hlen (fun r hr => ?_) hv0 (by linarith) (by linarith)
    unfold rowEval
    refine hevG_pos (hrows r hr) (fun a ha => ?_) hu0 (by linarith) (by linarith)
    exact_mod_cast isPos_spec (hpos r hr a ha)
  | su l r ihl ihr =>
    intro G h u v hu0 hu1 hv0 hv1
    simp only [checkT, Bool.and_eq_true] at h
    obtain ⟨hdims, hl, hr⟩ := h
    obtain ⟨_, hrows⟩ := dimsOK_spec hdims
    rcases le_total u (1 / 2) with hu | hu
    · have h1 := ihl _ hl (2 * u) v (by linarith) (by linarith) hv0 hv1
      rw [evalB2_su_left hrows, show 2 * u / 2 = u by ring] at h1
      exact pos_of_mul_pos_right h1 (by positivity)
    · have h1 := ihr _ hr (2 * u - 1) v (by linarith) (by linarith) hv0 hv1
      rw [evalB2_su_right hrows, show (1 + (2 * u - 1)) / 2 = u by ring] at h1
      exact pos_of_mul_pos_right h1 (by positivity)
  | sv l r ihl ihr =>
    intro G h u v hu0 hu1 hv0 hv1
    simp only [checkT, Bool.and_eq_true] at h
    obtain ⟨hdims, hl, hr⟩ := h
    obtain ⟨hlen, _⟩ := dimsOK_spec hdims
    rcases le_total v (1 / 2) with hv | hv
    · have h1 := ihl _ hl u (2 * v) hu0 hu1 (by linarith) (by linarith)
      rw [evalB2_sv_left hlen, show 2 * v / 2 = v by ring] at h1
      exact pos_of_mul_pos_right h1 (by positivity)
    · have h1 := ihr _ hr u (2 * v - 1) hu0 hu1 (by linarith) (by linarith)
      rw [evalB2_sv_right hlen, show (1 + (2 * v - 1)) / 2 = v by ring] at h1
      exact pos_of_mul_pos_right h1 (by positivity)

/-! ## Conversion and substitution -/

lemma length_padTo {N : ℕ} {r : List ℤ} (hr : r.length ≤ N + 1) : (padTo N r).length = N + 1 := by
  unfold padTo
  simp only [List.length_append, List.length_replicate]
  omega

lemma evalP_padTo (N : ℕ) (r : List ℤ) (u : ℝ) : evalP (padTo N r) u = evalP r u :=
  evalG_append_zeros (by simp) r _ u

lemma evalB2_toB2 {N K : ℕ} {Q : List (List ℤ)} (h : dimsLe N K Q = true) (u v : ℝ) :
    evalB2 N K (toB2 N K Q) u v = evalQ Q u v := by
  obtain ⟨hlen, hrows⟩ := dimsLe_spec h
  unfold evalB2 toB2
  have hL : (lmap (fun r => toBL Int.add 0 (padTo N r)) Q ++ List.replicate (K + 1 - Q.length) []).length =
      K + 1 := by
    simp only [List.length_append, length_lmap, List.length_replicate]
    omega
  rw [hevG_toBL (rowEval_ladd N u) (rowEval_nil N u) hL, evalG_append_zeros (rowEval_nil N u),
    evalG_comp_lmap]
  unfold evalQ
  refine evalG_congr (fun r hr => ?_) v
  unfold rowEval
  rw [hevG_toBL (φ := fun c : ℤ => (c : ℝ)) cast_hadd cast_hz (length_padTo (hrows r hr)), ← evalP,
    evalP_padTo]

lemma evalP_mlGo (a h : ℤ) (u : ℝ) : ∀ (R : List ℤ) (p : ℤ),
    evalP (mlGo a h R p) u = ((a : ℝ) + h * u) * evalP R u + h * p := by
  intro R
  induction R with
  | nil => intro p; simp
  | cons r R ih => intro p; simp only [mlGo_cons, evalP_cons, ih, Int_add_eq, Int_mul_eq]; push_cast; ring

lemma evalP_tsGo (a h c : ℤ) (R : List ℤ) (u : ℝ) :
    evalP (tsGo a h c R) u = ((a : ℝ) + h * u) * evalP R u + c := by
  cases R with
  | nil => simp
  | cons r R => simp only [tsGo_cons, evalP_cons, evalP_mlGo, Int_add_eq, Int_mul_eq]; push_cast; ring

lemma evalP_taylor (a h : ℤ) (u : ℝ) : ∀ (p : List ℤ), evalP (taylor a h p) u = evalP p ((a : ℝ) + h * u) := by
  intro p
  induction p with
  | nil => rfl
  | cons c l ih => rw [taylor_cons, evalP_tsGo, ih, evalP_cons]; ring

lemma evalP_iterN_mlGo (c0 e : ℤ) (u : ℝ) : ∀ (k : ℕ) (R : List ℤ),
    evalP (iterN (fun R => mlGo c0 e R 0) k R) u = ((c0 : ℝ) + e * u) ^ k * evalP R u := by
  intro k
  induction k with
  | zero => intro R; simp
  | succ k ih => intro R; rw [iterN_succ, ih, evalP_mlGo]; push_cast; ring

lemma evalQ_substRows (a h c0 e : ℤ) (u v : ℝ) : ∀ (P : List (List ℤ)) (k : ℕ),
    evalQ (substRows a h c0 e P k) u v =
      ((c0 : ℝ) + e * u) ^ k * evalQ P ((a : ℝ) + h * u) (v * ((c0 : ℝ) + e * u)) := by
  intro P
  induction P with
  | nil => intro k; simp
  | cons r P ih =>
    intro k
    rw [substRows_cons, evalQ_cons, ih, evalP_iterN_mlGo, evalP_taylor, evalQ_cons]
    ring

/-- **Soundness of the trapezoid certificate**: `checkPT N K P a h c₀ e t = true` implies
`P(a + h u, v (c₀ + e u)) > 0` for all `u, v ∈ [0, 1]`. -/
theorem checkPT_sound {N K : ℕ} {P : List (List ℤ)} {a h c0 e : ℤ} {t : STree}
    (hc : checkPT N K P a h c0 e t = true) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) : 0 < evalQ P ((a : ℝ) + h * u) (v * ((c0 : ℝ) + e * u)) := by
  unfold checkPT at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hdims, hT⟩ := hc
  have h1 := checkT_sound t _ hT u v hu0 hu1 hv0 hv1
  rw [evalB2_toB2 hdims, evalQ_substRows, pow_zero, one_mul] at h1
  exact h1

lemma checkTraps_cons {N K : ℕ} {P : List (List ℤ)} (a h c0 e : ℤ) (t : STree)
    (rest : List (ℤ × ℤ × ℤ × ℤ × STree)) :
    checkTraps N K P ((a, h, c0, e, t) :: rest) = (checkPT N K P a h c0 e t && checkTraps N K P rest) := rfl

/-- Each trapezoid of a successful `checkTraps` passes `checkPT`. -/
theorem checkTraps_sound {N K : ℕ} {P : List (List ℤ)} : ∀ {L : List (ℤ × ℤ × ℤ × ℤ × STree)},
    checkTraps N K P L = true → ∀ T ∈ L, checkPT N K P T.1 T.2.1 T.2.2.1 T.2.2.2.1 T.2.2.2.2 = true := by
  intro L
  induction L with
  | nil => intro _ T hT; simp at hT
  | cons T0 L ih =>
    intro h T hT
    obtain ⟨a, h0, c0, e, t⟩ := T0
    rw [checkTraps_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact h.1
    · exact ih h.2 T hT'

end QStab.Sec9.CB2
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Cell semantics of the C-B2 certificate polynomials

For integer cell data `ci` matching a cell `c` (`MatchCI ci c`), the integer polynomials of
`QStab/Cert/ClosureDefs.lean` evaluate (in scaled coordinates `m' = S m`, `x' = S x`) to positive multiples of
`P̂`, `B̂`, `C`, `A`, `J₁`, `V₀`, `V₁` ((M) (9.9)-(9.11), Lemma 9.9). Together with the covering of `Ω` by the five
trapezoids of (M) l. 2970-2976 and `checkPT_sound`, this turns the kernel-checked certificates into
`ProfilePos c` and `ClosureEndpoints c` (`profilePos_of_certs`, `closureEndpoints_of_certs`).
-/

namespace QStab.Sec9.CB2

/-- `ci` is the integer data of the cell `c`. -/
structure MatchCI (ci : CI) (c : Cell) : Prop where
  r0 : (c.r0 : ℝ) = (ci.R0 : ℝ) / 10000
  r1 : (c.r1 : ℝ) = (ci.R1 : ℝ) / 10000
  al : (c.alpha : ℝ) = (ci.Al : ℝ) / 1000
  la : (c.Lam : ℝ) = (ci.La : ℝ) / 1000
  mu : (c.mu : ℝ) = (ci.Mu : ℝ) / 100000
  coef : ∀ j : Fin 12, c.coef j = ci.coef.getD j.val 0

lemma pcoef_eq {ci : CI} {c : Cell} (hc : MatchCI ci c) (j : ℕ) :
    (pcoef c j : ℝ) = (pcoefI ci j : ℝ) / 10 ^ 9 := by
  unfold pcoef pcoefI
  by_cases h0 : j = 0
  · simp [h0]
    norm_num
  · by_cases h12 : j ≤ 12
    · rw [if_neg h0, dif_pos h12, if_neg h0, if_pos h12, hc.coef ⟨j - 1, by omega⟩]
      push_cast
      ring
    · rw [if_neg h0, dif_neg h12, if_neg h0, if_neg h12]
      simp

lemma bcoef_eq {ci : CI} {c : Cell} (hc : MatchCI ci c) (k : ℕ) :
    (bcoef c k : ℝ) = (bcoefI ci k : ℝ) / 10 ^ 9 := by
  unfold bcoef bcoefI
  split_ifs with hk
  · push_cast
    rw [pcoef_eq hc, pcoef_eq hc]
    ring
  · push_cast
    rw [pcoef_eq hc]
    ring

lemma chooseI_eq : ∀ n k : ℕ, chooseI n k = Nat.choose n k
  | _, 0 => by simp [chooseI]
  | 0, _ + 1 => by simp [chooseI]
  | n + 1, k + 1 => by rw [chooseI, Nat.choose_succ_succ, chooseI_eq n k, chooseI_eq n (k + 1)]

lemma evalQ_ite (p : Prop) [Decidable p] (A : List (List ℤ)) (m x : ℝ) :
    evalQ (if p then A else []) m x = if p then evalQ A m x else 0 := by
  split_ifs <;> simp

lemma evalQ_const (a : ℤ) (m x : ℝ) : evalQ [[a]] m x = (a : ℝ) := by simp

lemma evalQ_X (m x : ℝ) : evalQ [[], [1]] m x = x := by simp

lemma evalQ_X2 (m x : ℝ) : evalQ [[], [], [1]] m x = x ^ 2 := by simp; ring

/-- `10⁹ S¹³ C(m, x)`. -/
theorem evalQ_Cpoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (S : ℤ) (m x : ℝ) :
    evalQ (Cpoly ci S) ((S : ℝ) * m) ((S : ℝ) * x) = 10 ^ 9 * (S : ℝ) ^ 13 * Cc c m x := by
  unfold Cpoly Cc ddC
  have hk : ∀ k ∈ Finset.range (14 + 1),
      evalQ (qsmul (bS ci S k) (sumN qadd [] (k + 1) fun j =>
        if j % 2 = 1 then qsmul (chooseI k j) (mono2 (k - j) (j - 1)) else []))
        ((S : ℝ) * m) ((S : ℝ) * x) =
      10 ^ 9 * (S : ℝ) ^ 13 * ((bcoef c k : ℝ) * ∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then (Nat.choose k j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) := by
    intro k hk
    rw [evalQ_qsmul, evalQ_sumN, bcoef_eq hc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [evalQ_ite]
    simp only [Finset.mem_range] at hk hj
    split_ifs with hodd
    · rw [evalQ_qsmul, evalQ_mono2, chooseI_eq]
      have hexp : (S : ℝ) ^ (14 - k) * (S : ℝ) ^ (k - j) * (S : ℝ) ^ (j - 1) = (S : ℝ) ^ 13 := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      unfold bS
      push_cast
      rw [mul_pow, mul_pow]
      linear_combination ((bcoefI ci k : ℝ) * (Nat.choose k j : ℝ) * m ^ (k - j) * x ^ (j - 1)) * hexp
    · simp
  rw [evalQ_sumN, Finset.sum_congr rfl hk, ← Finset.mul_sum]

/-- `10⁹ S¹² A(m, x)`. -/
theorem evalQ_Apoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (S : ℤ) (m x : ℝ) :
    evalQ (Apoly ci S) ((S : ℝ) * m) ((S : ℝ) * x) = 10 ^ 9 * (S : ℝ) ^ 12 * Ac c m x := by
  unfold Apoly Ac ddA
  have hk : ∀ k ∈ Finset.range (14 + 1),
      evalQ (qsmul (bS ci S k) (sumN qadd [] (k + 1) fun j =>
        if 2 ≤ j ∧ j % 2 = 0 then qsmul (chooseI k j) (mono2 (k - j) (j - 2)) else []))
        ((S : ℝ) * m) ((S : ℝ) * x) =
      10 ^ 9 * (S : ℝ) ^ 12 * ((bcoef c k : ℝ) * ∑ j ∈ Finset.range (k + 1),
        if 2 ≤ j ∧ j % 2 = 0 then (Nat.choose k j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) := by
    intro k hk
    rw [evalQ_qsmul, evalQ_sumN, bcoef_eq hc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [evalQ_ite]
    simp only [Finset.mem_range] at hk hj
    split_ifs with hev
    · rw [evalQ_qsmul, evalQ_mono2, chooseI_eq]
      have hexp : (S : ℝ) ^ (14 - k) * (S : ℝ) ^ (k - j) * (S : ℝ) ^ (j - 2) = (S : ℝ) ^ 12 := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      unfold bS
      push_cast
      rw [mul_pow, mul_pow]
      linear_combination ((bcoefI ci k : ℝ) * (Nat.choose k j : ℝ) * m ^ (k - j) * x ^ (j - 2)) * hexp
    · simp
  rw [evalQ_qsmul, evalQ_sumN, Finset.sum_congr rfl hk, ← Finset.mul_sum]
  push_cast
  ring

/-- `10⁹ S¹⁴ B̂(m)`. -/
theorem evalQ_Bpoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (S : ℤ) (m x : ℝ) :
    evalQ (Bpoly ci S) ((S : ℝ) * m) ((S : ℝ) * x) = 10 ^ 9 * (S : ℝ) ^ 14 * Bhat c m := by
  unfold Bpoly
  rw [Bhat_eq_polyEval, evalQ_sumN]
  unfold polyEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  simp only [Finset.mem_range] at hk
  dsimp only
  rw [evalQ_qsmul, evalQ_mono2, bcoef_eq hc]
  have hexp : (S : ℝ) ^ (14 - k) * (S : ℝ) ^ k = (S : ℝ) ^ 14 := by
    rw [← pow_add]
    congr 1
    omega
  unfold bS
  push_cast
  rw [mul_pow]
  linear_combination ((bcoefI ci k : ℝ) * m ^ k) * hexp

lemma Phat_eq_sum (c : Cell) (m : ℝ) : Phat c m = ∑ j ∈ Finset.range 13, (pcoef c j : ℝ) * m ^ j := by
  have hp : ∀ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1) =
      (pcoef c (j.val + 1) : ℝ) * m ^ (j.val + 1) := by
    intro j
    congr 1
    unfold pcoef
    have hj1 : j.val + 1 ≠ 0 := by omega
    have hj2 : j.val + 1 ≤ 12 := by omega
    rw [if_neg hj1, dif_pos hj2]
    have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin 12) = j := by ext; simp
    rw [hfin]
    push_cast
    rfl
  unfold Phat
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun k => (pcoef c (k + 1) : ℝ) * m ^ (k + 1)) 12,
    Finset.sum_range_succ' _ 12]
  have hp0 : pcoef c 0 = 1 := rfl
  rw [hp0]
  push_cast
  ring

/-- `10⁹ S¹² P̂(m)`. -/
theorem evalQ_Ppoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (S : ℤ) (m x : ℝ) :
    evalQ (Ppoly ci S) ((S : ℝ) * m) ((S : ℝ) * x) = 10 ^ 9 * (S : ℝ) ^ 12 * Phat c m := by
  unfold Ppoly
  rw [Phat_eq_sum, evalQ_sumN, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_range] at hj
  rw [evalQ_qsmul, evalQ_mono2, pcoef_eq hc]
  have hexp : (S : ℝ) ^ (12 - j) * (S : ℝ) ^ j = (S : ℝ) ^ 12 := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  rw [mul_pow]
  linear_combination ((pcoefI ci j : ℝ) * m ^ j) * hexp

/-- `6540 · 10⁹ S¹³ J₁(m, x)`. -/
theorem evalQ_J1P {ci : CI} {c : Cell} (hc : MatchCI ci c) (m x : ℝ) :
    evalQ (J1P ci) (16 * m) (16 * x) = 6540 * 10 ^ 9 * 16 ^ 13 * J1 c m x := by
  have h := evalQ_Cpoly hc 16 m x
  push_cast at h
  unfold J1P Jpoly J1 LG
  rw [evalQ_qadd, evalQ_qsmul, evalQ_const, h, hc.r1]
  push_cast
  ring

/-- `6540² · 10³¹ S²⁶ V(r)` for `r = R/10⁴`. -/
theorem evalQ_Vpoly {ci : CI} {c : Cell} (hc : MatchCI ci c) (R : ℤ) (m x : ℝ) :
    evalQ (Vpoly ci 16 R (Bpoly ci 16) (Cpoly ci 16) (Apoly ci 16)) (16 * m) (16 * x) =
      6540 ^ 2 * 10 ^ 31 * 16 ^ 26 * Vend c ((R : ℝ) / 10000) m x := by
  have hB := evalQ_Bpoly hc 16 m x
  have hC := evalQ_Cpoly hc 16 m x
  have hA := evalQ_Apoly hc 16 m x
  push_cast at hB hC hA
  unfold Vpoly Jpoly Vend closureRHS closureLHS LG
  simp only [evalQ_qadd, evalQ_qsmul, evalQ_qmul, evalQ_const, evalQ_X, evalQ_X2, hB, hC, hA]
  rw [hc.al, hc.la, hc.mu]
  push_cast
  ring

/-! ## Covering `Ω` by the five trapezoids ((M) l. 2970-2976) -/

/-- The five trapezoids `(a, h, c₀, e)` of `Ω`, scaled by 16: knots `(-16, 0), (-14, 2), (-6, 6), (6, 6), (14, 2),
(16, 0)`; the trapezoid between knots `(a, c₀)` and `(a + h, c₀ + e)` is `m' = a + h u`, `x' = v (c₀ + e u)`. -/
def trapsΩ : List (ℤ × ℤ × ℤ × ℤ) :=
  [(-16, 2, 0, 2), (-14, 8, 2, 4), (-6, 12, 6, 0), (6, 8, 6, -4), (14, 2, 2, -2)]

lemma cover_aux {m x a h c0 e : ℝ} (hh : 0 < h) (hma : a ≤ 16 * m) (hmb : 16 * m ≤ a + h)
    (hx0 : 0 ≤ x) (hxg : 16 * x ≤ c0 + e * ((16 * m - a) / h)) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ 16 * m = a + h * u ∧ 16 * x = v * (c0 + e * u) := by
  have hu0 : 0 ≤ (16 * m - a) / h := div_nonneg (by linarith) hh.le
  have hu1 : (16 * m - a) / h ≤ 1 := by rw [div_le_one hh]; linarith
  have hm : 16 * m = a + h * ((16 * m - a) / h) := by field_simp; ring
  rcases eq_or_lt_of_le (show 0 ≤ c0 + e * ((16 * m - a) / h) by linarith) with hg0 | hgpos
  · refine ⟨(16 * m - a) / h, 0, hu0, hu1, le_rfl, zero_le_one, hm, ?_⟩
    have hx : x = 0 := by linarith
    rw [hx]
    ring
  · refine ⟨(16 * m - a) / h, 16 * x / (c0 + e * ((16 * m - a) / h)), hu0, hu1,
      div_nonneg (by linarith) hgpos.le, (div_le_one hgpos).mpr hxg, hm, ?_⟩
    rw [div_mul_cancel₀ _ hgpos.ne']

lemma omega_cover {m x : ℝ} (hΩ : InOmega m x) :
    ∃ T ∈ trapsΩ, ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      16 * m = (T.1 : ℝ) + (T.2.1 : ℝ) * u ∧ 16 * x = v * ((T.2.2.1 : ℝ) + (T.2.2.2 : ℝ) * u) := by
  obtain ⟨hm0, hm1, hx0, hxb⟩ := hΩ
  have hb1 : bcap m ≤ 3 / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hb2 : bcap m ≤ 9 / 16 - |m| / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hb3 : bcap m ≤ 1 - |m| := min_le_right _ _
  rcases le_total m (-14 / 16) with h1 | h1
  · have habs : |m| = -m := abs_of_nonpos (by linarith)
    obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := -16) (h := 2) (c0 := 0) (e := 2) (by norm_num) (by linarith)
      (by linarith) hx0 (by rw [habs] at hb3; linarith)
    exact ⟨(-16, 2, 0, 2), by simp [trapsΩ], u, v, by push_cast; exact h⟩
  rcases le_total m (-6 / 16) with h2 | h2
  · have habs : |m| = -m := abs_of_nonpos (by linarith)
    obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := -14) (h := 8) (c0 := 2) (e := 4) (by norm_num) (by linarith)
      (by linarith) hx0 (by rw [habs] at hb2; linarith)
    exact ⟨(-14, 8, 2, 4), by simp [trapsΩ], u, v, by push_cast; exact h⟩
  rcases le_total m (6 / 16) with h3 | h3
  · obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := -6) (h := 12) (c0 := 6) (e := 0) (by norm_num) (by linarith)
      (by linarith) hx0 (by linarith)
    exact ⟨(-6, 12, 6, 0), by simp [trapsΩ], u, v, by push_cast; exact h⟩
  rcases le_total m (14 / 16) with h4 | h4
  · have habs : |m| = m := abs_of_nonneg (by linarith)
    obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := 6) (h := 8) (c0 := 6) (e := -4) (by norm_num) (by linarith)
      (by linarith) hx0 (by rw [habs] at hb2; linarith)
    exact ⟨(6, 8, 6, -4), by simp [trapsΩ], u, v, by push_cast; exact h⟩
  · have habs : |m| = m := abs_of_nonneg (by linarith)
    obtain ⟨u, v, h⟩ := cover_aux (m := m) (x := x) (a := 14) (h := 2) (c0 := 2) (e := -2) (by norm_num) (by linarith)
      (by linarith) hx0 (by rw [habs] at hb3; linarith)
    exact ⟨(14, 2, 2, -2), by simp [trapsΩ], u, v, by push_cast; exact h⟩

/-! ## From certificates to `ProfilePos` and `ClosureEndpoints` -/

/-- The certificate for one polynomial on the five trapezoids of `Ω`, with split trees `t₀, …, t₄`. -/
lemma certs_of_checkTraps {N K : ℕ} {P : List (List ℤ)} {t0 t1 t2 t3 t4 : STree}
    (h : checkTraps N K P [(-16, 2, 0, 2, t0), (-14, 8, 2, 4, t1), (-6, 12, 6, 0, t2), (6, 8, 6, -4, t3),
      (14, 2, 2, -2, t4)] = true) :
    ∀ T ∈ trapsΩ, ∃ t, checkPT N K P T.1 T.2.1 T.2.2.1 T.2.2.2 t = true := by
  intro T hT
  simp only [checkTraps_cons, Bool.and_eq_true] at h
  simp only [trapsΩ, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · exact ⟨t0, h.1⟩
  · exact ⟨t1, h.2.1⟩
  · exact ⟨t2, h.2.2.1⟩
  · exact ⟨t3, h.2.2.2.1⟩
  · exact ⟨t4, h.2.2.2.2.1⟩

/-- The certificate for one polynomial given trapezoid by trapezoid. -/
lemma certs_of_five {N K : ℕ} {P : List (List ℤ)} {t0 t1 t2 t3 t4 : STree}
    (h0 : checkPT N K P (-16) 2 0 2 t0 = true) (h1 : checkPT N K P (-14) 8 2 4 t1 = true)
    (h2 : checkPT N K P (-6) 12 6 0 t2 = true) (h3 : checkPT N K P 6 8 6 (-4) t3 = true)
    (h4 : checkPT N K P 14 2 2 (-2) t4 = true) :
    ∀ T ∈ trapsΩ, ∃ t, checkPT N K P T.1 T.2.1 T.2.2.1 T.2.2.2 t = true := by
  intro T hT
  simp only [trapsΩ, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · exact ⟨t0, h0⟩
  · exact ⟨t1, h1⟩
  · exact ⟨t2, h2⟩
  · exact ⟨t3, h3⟩
  · exact ⟨t4, h4⟩

/-- Positivity of a certified polynomial at the points of `Ω`. -/
lemma pos_of_certs {N K : ℕ} {P : List (List ℤ)}
    (hP : ∀ T ∈ trapsΩ, ∃ t, checkPT N K P T.1 T.2.1 T.2.2.1 T.2.2.2 t = true) {m x : ℝ}
    (hΩ : InOmega m x) : 0 < evalQ P (16 * m) (16 * x) := by
  obtain ⟨T, hT, u, v, hu0, hu1, hv0, hv1, hm, hx⟩ := omega_cover hΩ
  obtain ⟨t, ht⟩ := hP T hT
  rw [hm, hx]
  exact checkPT_sound ht hu0 hu1 hv0 hv1

/-- **Closure endpoints from the certificates** ((M) Lemma 9.9 hypotheses, Remark 9.10). -/
theorem closureEndpoints_of_certs {ci : CI} {c : Cell} (hc : MatchCI ci c)
    (hJ : ∀ T ∈ trapsΩ, ∃ t, checkPT 13 12 (J1P ci) T.1 T.2.1 T.2.2.1 T.2.2.2 t = true)
    (hV0 : ∀ T ∈ trapsΩ, ∃ t, checkPT 26 26 (V0P ci) T.1 T.2.1 T.2.2.1 T.2.2.2 t = true)
    (hV1 : ∀ T ∈ trapsΩ, ∃ t, checkPT 26 26 (V1P ci) T.1 T.2.1 T.2.2.1 T.2.2.2 t = true) :
    ClosureEndpoints c := by
  intro m x hΩ
  refine ⟨?_, ?_, ?_⟩
  · have h := pos_of_certs hJ hΩ
    rw [evalQ_J1P hc] at h
    have hk : (0 : ℝ) < 6540 * 10 ^ 9 * 16 ^ 13 := by norm_num
    exact pos_of_mul_pos_right h hk.le
  · have h := pos_of_certs hV0 hΩ
    unfold V0P at h
    rw [evalQ_Vpoly hc, ← hc.r0] at h
    have hk : (0 : ℝ) < 6540 ^ 2 * 10 ^ 31 * 16 ^ 26 := by norm_num
    exact pos_of_mul_pos_right h hk.le
  · have h := pos_of_certs hV1 hΩ
    unfold V1P at h
    rw [evalQ_Vpoly hc, ← hc.r1] at h
    have hk : (0 : ℝ) < 6540 ^ 2 * 10 ^ 31 * 16 ^ 26 := by norm_num
    exact pos_of_mul_pos_right h hk.le

/-- **Profile positivity from the certificate** ((M) Remark 9.10): `P̂ > 0` on `[-1, 0]` and `[0, 1]`. -/
theorem profilePos_of_certs {ci : CI} {c : Cell} (hc : MatchCI ci c) {t0 t1 : STree}
    (h : checkTraps 12 0 (PP ci) [(-16, 16, 0, 0, t0), (0, 16, 0, 0, t1)] = true) : ProfilePos c := by
  intro m hm0 hm1
  simp only [checkTraps_cons, Bool.and_eq_true] at h
  have key : 0 < evalQ (PP ci) (16 * m) (16 * 0) := by
    rcases le_total m 0 with hm | hm
    · have h1 := checkPT_sound h.1 (u := m + 1) (v := 0) (by linarith) (by linarith) le_rfl zero_le_one
      convert h1 using 2 <;> push_cast <;> ring
    · have h1 := checkPT_sound h.2.1 (u := m) (v := 0) hm hm1 le_rfl zero_le_one
      convert h1 using 2 <;> push_cast <;> ring
  unfold PP at key
  have h2 := evalQ_Ppoly hc 16 m 0
  push_cast at h2
  rw [h2] at key
  have hk : (0 : ℝ) < 10 ^ 9 * 16 ^ 12 := by norm_num
  exact pos_of_mul_pos_right key hk.le

end QStab.Sec9.CB2
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B2 certificates for cell 0 (generated by `scratch/cb23/gen_certs.py`; checked by the kernel)

Core-only (imports only the computational engine `QStab.Cert.ClosureDefs`). Bernstein positivity, after
the indicated halvings, of `P̂` on `[-1, 0]` and `[0, 1]` (`certP_0`), of `J₁` on the five trapezoids
of `Ω` (`certJ_0`) and of `V₀`, `V₁` on each trapezoid `i = 0, …, 4` (`certV0_0_i`, `certV1_0_i`);
see `QStab/Cert/ClosureCells.lean` for the semantics.
-/

namespace QStab.Sec9.CB2

theorem certP_0 : checkTraps 12 0 (PP ci0)
    [(-16, 16, 0, 0, .leaf), (0, 16, 0, 0, .leaf)] = true := by
  decide +kernel

theorem certJ_0 : checkTraps 13 12 (J1P ci0)
    [(-16, 2, 0, 2, .leaf), (-14, 8, 2, 4, .leaf), (-6, 12, 6, 0, .leaf), (6, 8, 6, -4, .leaf), (14, 2, 2, -2, .leaf)] = true := by
  decide +kernel

theorem certV0_0_0 : checkPT 26 26 (V0P ci0) (-16) 2 0 (2)
    .leaf = true := by
  decide +kernel

theorem certV0_0_1 : checkPT 26 26 (V0P ci0) (-14) 8 2 (4)
    (.su .leaf .leaf) = true := by
  decide +kernel

theorem certV0_0_2 : checkPT 26 26 (V0P ci0) (-6) 12 6 (0)
    (.su .leaf .leaf) = true := by
  decide +kernel

theorem certV0_0_3 : checkPT 26 26 (V0P ci0) (6) 8 6 (-4)
    (.su .leaf .leaf) = true := by
  decide +kernel

theorem certV0_0_4 : checkPT 26 26 (V0P ci0) (14) 2 2 (-2)
    (.su (.su (.su .leaf (.su .leaf .leaf)) .leaf) .leaf) = true := by
  decide +kernel

theorem certV1_0_0 : checkPT 26 26 (V1P ci0) (-16) 2 0 (2)
    (.su (.su .leaf .leaf) .leaf) = true := by
  decide +kernel

theorem certV1_0_1 : checkPT 26 26 (V1P ci0) (-14) 8 2 (4)
    (.su (.su (.su .leaf .leaf) .leaf) .leaf) = true := by
  decide +kernel

theorem certV1_0_2 : checkPT 26 26 (V1P ci0) (-6) 12 6 (0)
    (.su .leaf .leaf) = true := by
  decide +kernel

theorem certV1_0_3 : checkPT 26 26 (V1P ci0) (6) 8 6 (-4)
    .leaf = true := by
  decide +kernel

theorem certV1_0_4 : checkPT 26 26 (V1P ci0) (14) 2 2 (-2)
    .leaf = true := by
  decide +kernel

end QStab.Sec9.CB2


