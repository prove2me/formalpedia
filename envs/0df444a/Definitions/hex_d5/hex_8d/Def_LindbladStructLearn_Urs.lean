-- Prove2me | Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
-- name    : LindbladStructLearn_Urs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:19:30.76824+00:00
-- url     : https://prove2.me/theorems/d58deb3e-286e-5cef-8620-1b82593da2d2
-- title:
--   Rooted Ursell transform of local Fourier coefficients: vocabulary of the corrected Theorem 1.1 route
-- statement:
--   This file defines the vocabulary of a corrected route to Theorem 1.1, built on the *rooted Ursell transform* of local Pauli–Fourier coefficients.
--
--   **Background.** The paper's error map $F(x)=(E(x)-E(\lambda))/t$ (eq. (5.2)) does not satisfy Corollary 5.3: at pair rows, products of coefficients of separated terms appear, and the $B_1$ Jacobian bound fails. Replacing each coefficient $E_{\bar P}$ by its rooted Ursell transform over the support of $\bar P$ removes these disconnected contributions.
--
--   **Definitions.**
--   1. `Lt P`: the Lindblad term $X\mapsto\sigma_{P_1}X\sigma_{P_2}-\frac12\{\sigma_{P_2}\sigma_{P_1},X\}$; `Lsum T y Y` $=\sum_{b\in Y}y_b\,\mathcal L_{T(b)}$.
--   2. `Ef T t y Y Q`: the local Fourier coefficient at $Q$ of $e^{t\,\mathrm{Lsum}}$; `rpair U Q`: the restriction of the pair $Q$ to the qubits $U$; `tsupp`: the qubits touched by a family of terms; `Sep2 T A B`: no term of $A$ overlaps a term of $B$.
--   3. `urs E S`: the rooted Ursell transform
--   $$\mathrm{urs}(E)(S)=E(S)-\sum_{V\subsetneq S,\ \min S\in V}\mathrm{urs}(E)(V)\,E(S\setminus V),$$
--   and `Kf T t y Y Q` $=\mathrm{urs}(U\mapsto E_{Q|_U})(S_Q)$.
--   4. `Rch`, `Anch`: reachability and anchored (connected-to-a-set) families of terms.
--   5. `FK n k t l x` $=(K(x)-K(l))/t$, the corrected error map on $k$-local pairs.
--   6. Explicit constants `uc`, `uD`, `uB`, `CG`, `uS`, `uL`, `KK` of the cluster bounds, and auxiliary linear-algebra predicates (row and column sum bounds, localized and trace-annihilating superoperators) used in the proofs.
--
--   **Formalization Note** Self-contained Lean code importing `Definitions.Def_LindbladStructLearn_Learner18`; two elementary lemmas used inside definitions (linearity of `applySuper`) are included.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Section 4 (Lemmas 4.1, 4.4, 4.7, eqs. (4.1)–(4.14)) and Section 5 (Theorem 5.2, Corollary 5.3, Algorithm 4); corrected via the rooted Ursell transform

import Mathlib
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.AAux
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Gibbs
end LindbladStructLearn.Gibbs

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn
lemma applySuper_add {I : Type*} [Fintype I] [DecidableEq I] (g h : Super I I) (X : Op I) :
    applySuper (g + h) X = applySuper g X + applySuper h X := by
  ext i j
  simp [applySuper, add_mul, Finset.sum_add_distrib]

lemma applySuper_smul {I : Type*} [Fintype I] [DecidableEq I] (c : ℂ) (g : Super I I) (X : Op I) :
    applySuper (c • g) X = c • applySuper g X := by
  ext i j
  simp [applySuper, mul_assoc, Finset.mul_sum]
end LindbladStructLearn.AAux


namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
def rpair (U : Finset (Fin n)) (Q : Pauli n × Pauli n) : Pauli n × Pauli n :=
  (restrict U Q.1, restrict U Q.2)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
def Lt (P : Pauli n × Pauli n) : Super (Qubits n) (Qubits n) :=
  leftRight (pauliMatrix P.1) (pauliMatrix P.2) -
    (1 / 2 : ℂ) • (leftRight (pauliMatrix P.2 * pauliMatrix P.1) 1 +
      leftRight 1 (pauliMatrix P.2 * pauliMatrix P.1))
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
def Lsum (y : ι → ℂ) (Y : Finset ι) : Super (Qubits n) (Qubits n) :=
  ∑ b ∈ Y, y b • Lt (T b)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
def Ef (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) : ℂ :=
  locFourier (NormedSpace.exp ((t : ℂ) • Lsum T y Y)) Q
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
def tsupp (Y : Finset ι) : Finset (Fin n) := Y.biUnion fun b => pairSupport (T b)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
def urs {α : Type*} [LinearOrder α] (E : Finset α → ℂ) (S : Finset α) : ℂ :=
  if h : S.Nonempty then
    E S - ∑ V ∈ (S.powerset.filter (fun V => V ≠ S ∧ S.min' h ∈ V)).attach,
      urs E V.1 * E (S \ V.1)
  else 0
termination_by S.card
decreasing_by
  have hV := V.2
  simp only [Finset.mem_filter, Finset.mem_powerset] at hV
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hV.1, hV.2.1⟩)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
def Kf (t : ℝ) (y : ι → ℂ) (Y : Finset ι) (Q : Pauli n × Pauli n) : ℂ :=
  urs (fun U => Ef T t y Y (rpair U Q)) (pairSupport Q)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
inductive Rch (X : Finset (Fin n)) (C : Finset ι) : ι → Prop
  | base {b : ι} : b ∈ C → ¬ Disjoint (s b) X → Rch X C b
  | step {b c : ι} : Rch X C b → c ∈ C → ¬ Disjoint (s b) (s c) → Rch X C c
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : ι → Finset (Fin n))
def Anch (X : Finset (Fin n)) (C : Finset ι) : Prop := ∀ b ∈ C, Rch s X C b
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n : ℕ}
def RowB {I : Type*} [Fintype I] (A : Matrix I I ℂ) : Prop := ∀ i, ∑ j, ‖A i j‖ ≤ 1
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n : ℕ}
def ColB {I : Type*} [Fintype I] (A : Matrix I I ℂ) : Prop := ∀ j, ∑ i, ‖A i j‖ ≤ 1
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_add' (M M' : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    applySuper (M + M') X = applySuper M X + applySuper M' X := by
  ext i j; simp [applySuper, add_mul, Finset.sum_add_distrib]
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma applySuper_smul' (c : ℂ) (M : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    applySuper (c • M) X = c • applySuper M X := by
  ext i j; simp [applySuper, Finset.mul_sum, mul_assoc]
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n : ℕ}
def LfL (Q : Pauli n × Pauli n) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun M := locFourier M Q
  map_add' M M' := by
    unfold locFourier pauliAvg
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun R _ => ?_
    dsimp only
    rw [applySuper_add', Matrix.mul_add, ntr_add]
  map_smul' c M := by
    unfold locFourier pauliAvg
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun R _ => ?_
    rw [applySuper_smul', Matrix.mul_smul, ntr_smul]
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
def wE (t : ℝ) (y : ι → ℂ) (Q : Pauli n × Pauli n) {m : ℕ} (w : Fin m → ι) : ℂ :=
  (∏ l, ((t : ℂ) * y (w l))) * locFourier ((List.ofFn fun l => Lt (T (w l))).prod) Q
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
def aS (g : Super (Qubits n) (Qubits n)) : Op (Qubits n) →ₗ[ℂ] Op (Qubits n) where
  toFun := applySuper g
  map_add' X Y := by
    funext i j; simp only [applySuper, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    funext i j
    simp only [applySuper, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
def Loc (U : Finset (Fin n)) : Submodule ℂ (Super (Qubits n) (Qubits n)) where
  carrier := {g | (∀ X ∈ OpOn U, applySuper g X ∈ OpOn U) ∧
    ∀ X ∈ OpOn U, ∀ Z ∈ OpOn (Finset.univ \ U), applySuper g (X * Z) = applySuper g X * Z}
  add_mem' {g h} hg hh := by
    refine ⟨fun X hX => ?_, fun X hX Z hZ => ?_⟩
    · rw [applySuper_add]; exact Submodule.add_mem _ (hg.1 X hX) (hh.1 X hX)
    · rw [applySuper_add, applySuper_add, hg.2 X hX Z hZ, hh.2 X hX Z hZ, add_mul]
  zero_mem' := by
    refine ⟨fun X _ => ?_, fun X _ Z _ => ?_⟩
    · rw [show applySuper (0 : Super (Qubits n) (Qubits n)) X = 0 by funext i j; simp [applySuper]]
      exact Submodule.zero_mem _
    · simp only [show ∀ Y : Op (Qubits n), applySuper (0 : Super (Qubits n) (Qubits n)) Y = 0 by
        intro Y; funext i j; simp [applySuper], zero_mul]
  smul_mem' c g hg := by
    refine ⟨fun X hX => ?_, fun X hX Z hZ => ?_⟩
    · rw [applySuper_smul]; exact Submodule.smul_mem _ _ (hg.1 X hX)
    · rw [applySuper_smul, applySuper_smul, hg.2 X hX Z hZ, smul_mul_assoc]
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.Supplement.H513
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι]
def Ann : Submodule ℂ (Super (Qubits n) (Qubits n)) where
  carrier := {g | ∀ X, ntr (applySuper g X) = 0}
  add_mem' {g h} hg hh X := by rw [applySuper_add, ntr_add, hg X, hh X, add_zero]
  zero_mem' X := by
    rw [show applySuper (0 : Super (Qubits n) (Qubits n)) X = 0 by funext i j; simp [applySuper]]
    simp [ntr]
  smul_mem' c g hg X := by rw [applySuper_smul, ntr_smul, hg X, mul_zero]
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {n : ℕ}
variable {ι : Type*} [DecidableEq ι] (T : ι → Pauli n × Pauli n)
def Sep2 (A B : Finset ι) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, Disjoint (pairSupport (T a)) (pairSupport (T b))
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
def uc : ℕ → ℝ
  | 0 => 1
  | m + 1 => 2 * uc m + 1
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
def uD : ℕ → ℝ
  | 0 => 0
  | m + 1 => 1 + 2 ^ (m + 1) * uD m
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
def uB : ℕ → ℝ
  | 0 => 0
  | m + 1 => 2 + 2 ^ (m + 2) * uB m
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
def CG (m : ℕ) : ℝ := 64 * (uB m + 1)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
def FK (n k : ℕ) (t : ℝ) (l x : Idx n k → ℂ) : Idx n k → ℂ := fun a =>
  (Kf (fun b : Idx n k => b.1) t x Finset.univ a.1 -
    Kf (fun b : Idx n k => b.1) t l Finset.univ a.1) / (t : ℂ)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
def cnt (y : Idx n k → ℂ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun b : Idx n k => i ∈ pairSupport b.1 ∧ y b ≠ 0)).card
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
open Classical in
def sS (f : Idx n k → ℝ) (i : Fin n) : ℝ := ∑ b : Idx n k, if i ∈ pairSupport b.1 then f b else 0
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
def Wa (t : ℝ) (y : Idx n k → ℂ) (a : Idx n k) (C : Finset (Idx n k)) : ℂ :=
  Wt (fun Y => Kf (fun b : Idx n k => b.1) t y Y a.1) C
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
def Unsplit (C : Finset (Idx n k)) : Prop :=
  ∀ A ⊆ C, A.Nonempty → (C \ A).Nonempty →
    ∃ b ∈ A, ∃ c ∈ C \ A, ¬ Disjoint (pairSupport b.1) (pairSupport c.1)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
def MC (t : ℝ) (l x : Idx n k → ℂ) (C : Finset (Idx n k)) : ℝ :=
  ∑ b ∈ C, ‖x b - l b‖ * ∏ c ∈ C.erase b, (Real.exp (2 * t * (‖x c‖ + ‖l c‖)) - 1)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
def KK (k : ℕ) : ℝ :=
  32 + 48 * Real.exp 1 * k * (uc k * 16 ^ k) + 3 * 16 ^ k * CG k +
    384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
def uS : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, M => M + 2 ^ (m + 1) * (uS m M * M)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
def uL : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, M => 1 + 2 ^ (m + 1) * (uL m M * M + uS m M)
end LindbladStructLearn.Urs


