-- Prove2me | Definitions.hex_12.hex_a8.Def_NCEntropy27
-- name    : NCEntropy27
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:00:28.958629+00:00
-- url     : https://prove2.me/theorems/12a89aca-58de-5a7d-8829-58628d8fa6f1
-- title:
--   Copying a comparison record before erasure
-- statement:
--   A comparison copies a prescribed function of the erased words into the retained register. The copying step admits an isometric description. Its entropy balance separates the cost of removing the original words from the information retained in the new record. This identifies the loss for matched Bell words independently of the choice of residual decomposition.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.BellWordBound, Noncomputability.CompareReadModel, Noncomputability.CompareReadAppend.

import Definitions.hex_0d.hex_6c.Def_NCEntropy26

/- Noncomputability.BellWordBound -/
section
/-! # The matched Bell estimate for every compatible residual decomposition -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))
    (store : StoresOutcome (sectorOperator L w V') Φ)
    (reportLaw : ∀ h t, ReportsLabel (payloadProjector L w) (readWord (some t) h) (Ψ h t))
    (pure : χ.vonNeumann = 0)
include store reportLaw pure

/-- The normalized residual at every local report is unique. Thus the
entropy identity applies to every decomposition with the specified local
matrices, independently of a choice of witnesses. -/
theorem word_balance (a : BellChoice b r.n)
    (T : Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Residual b r.n)
    (state : ∀ i, PairResidual L w U V' Φ (Ψ (a.table.1 i)) χ (a.table.1 i)
      (BellDraw.mask a.draw i) (a.second (r.π i)) (BellDraw.report a.draw i)
      (decide (r.π i ∈ BellDraw.switches a.draw)) (T i))
    (prod : ∀ x i j, (D x).matrix i j = ∏ l, (T l (x l)).matrix (i l) (j l)) :
    Function.FactorsThrough D (r.record a.flag a.table) ∧ r.balance a D := by
  letI := r.fd
  have each (i : Fin r.n) := pair_residual L w U V' actU actV r.valid.even
    Φ store (Ψ (a.table.1 i)) χ pure (a.table.1 i) (reportLaw (a.table.1 i))
    (BellDraw.mask a.draw i) (a.second (r.π i)) (BellDraw.report a.draw i)
    (decide (r.π i ∈ BellDraw.switches a.draw)) (BellDraw.eligible a.draw i)
    (fun sw => a.switched _ (of_decide_eq_true sw))
  choose W witness freedom cost using each
  have eq : T = W := funext fun i => pair_unique (state i) (witness i)
  subst T
  constructor
  · refine BellDraw.residual_visible r a.draw a.markX a.markY a.keepX a.keepY a.offerX a.offerY
      a.table W D prod ?_
    intro i absent
    exact (freedom i).resolve_left fun k => absent k.1
  · have binary (i) : BellDraw.secondWidth a.draw i ≠ some false := by
      unfold BellDraw.secondWidth initialSecond
      split <;> simp
    unfold BellPlan.balance BellChoice.initial BellChoice.base
    rw [BellDraw.dimensions, mean_residual_bits W D prod,
      copy_report_bits r.valid.even r.π _ _ binary a.table, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simpa only [BellDraw.firstWidth, BellDraw.secondWidth, initialSecond, decide_eq_true_eq]
      using cost i

/-- The conditional entropy estimate for every compatible matched output.
No hypothesis on the independence of spectator states is needed. -/
theorem matched_word_upper {Ω : Type} [Fintype Ω] [Nonempty Ω] (q : Ω → ℝ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (project : law q (fun i => (a i).draw) = BellDraw.mass up act sw)
    (u : ℝ) (value : bits q + BellPlan.preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (T : Ω → Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Ω → Residual b r.n)
    (state : ∀ i j, PairResidual L w U V' Φ (Ψ ((a i).table.1 j)) χ ((a i).table.1 j)
      (BellDraw.mask (a i).draw j) ((a i).second (r.π j)) (BellDraw.report (a i).draw j)
      (decide (r.π j ∈ BellDraw.switches (a i).draw)) (T i j))
    (prod : ∀ i x y z, (D i x).matrix y z = ∏ j, (T i j (x j)).matrix (y j) (z j))
    (side : ∀ i, Rows b r.n → QIT.State (BellDraw.Side r.π (a i).draw))
    (nn : ∀ i, 0 ≤ q i) (publicLaw : r.Public q (fun i => (a i).flag) c)
    (scale : (b:ℝ)*p^40 = 2) (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7) :
    bits q + (∑ i, q i * r.wordCost (a i) (c i) (D i) (side i)) ≤
      (m+1:ℝ) * (u - b * (deletionMean k p + F) + 2*k*(Δ:ℝ)^4) := by
  letI := r.fd
  have localData (i) := word_balance L w U V' actU actV r Φ Ψ χ store reportLaw pure
    (a i) (T i) (D i) (state i) (prod i)
  exact r.word_upper q up act sw a c project u value D
    (fun i => (localData i).1) (fun i => (localData i).2) side nn publicLaw
    r.valid.even scale small

/-- The same calculation supplies the block needed in the reduction when
the public ensemble has the conditional entropies of these outputs. -/
theorem matched_word_block {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype Z] [DecidableEq Z]
    (E : QIT.Ensemble Ω Z)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (project : law (fun i => (E.probs i : ℝ)) (fun i => (a i).draw) = BellDraw.mass up act sw)
    (publicLaw : r.Public (fun i => (E.probs i : ℝ)) (fun i => (a i).flag) c)
    (u : ℝ) (value : bits (fun i => (E.probs i : ℝ)) + BellPlan.preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (T : Ω → Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Ω → Residual b r.n)
    (state : ∀ i j, PairResidual L w U V' Φ (Ψ ((a i).table.1 j)) χ ((a i).table.1 j)
      (BellDraw.mask (a i).draw j) ((a i).second (r.π j)) (BellDraw.report (a i).draw j)
      (decide (r.π j ∈ BellDraw.switches (a i).draw)) (T i j))
    (prod : ∀ i x y z, (D i x).matrix y z = ∏ j, (T i j (x j)).matrix (y j) (z j))
    (side : ∀ i, Rows b r.n → QIT.State (BellDraw.Side r.π (a i).draw))
    (entropy : ∀ i, (E.states i).vonNeumann = r.wordCost (a i) (c i) (D i) (side i))
    (small : 80 * (Δ:ℝ) * (p^5)^2 ≤ 7) :
    Nonempty (BellBlock m k Δ b p u F E.cqState.vonNeumann) := by
  letI := r.fd
  have localData (i) := word_balance L w U V' actU actV r Φ Ψ χ store reportLaw pure
    (a i) (T i) (D i) (state i) (prod i)
  exact r.word_block E up act sw a c project publicLaw u value D
    (fun i => (localData i).1) (fun i => (localData i).2) side entropy r.valid.even small

end Noncomputability.Graph
end

/- Noncomputability.CompareReadModel -/
section
/-! # Copying a function of the erased register before discarding it -/

noncomputable section
namespace Noncomputability.Sampling

variable {A D : Type} [DecidableEq A] [DecidableEq D]

/-- Coherently append the difference label and leave the reference intact. -/
def comparisonMap (B : Type) [DecidableEq B] (f : A → D) :
    Matrix (A × (D × B)) (A × B) ℂ :=
  fun i j => if i = (j.1, f j.1, j.2) then 1 else 0

variable {B : Type} [DecidableEq B] [Fintype A] [Fintype B] [Fintype D]

/-- Matrix entries before erasure, with the computed label present. -/
def CopiesRead (ρ : QIT.State (A × B)) (f : A → D) (σ : QIT.State (A × (D × B))) : Prop :=
  ∀ a a' d d' x y, σ.matrix (a,d,x) (a',d',y) =
    if f a = d ∧ f a' = d' then ρ.matrix (a,x) (a',y) else 0

/-- Erasure retains the difference and the unchanged reference. -/
def ComparedRead (ρ : QIT.State (A × B)) (f : A → D) (τ : QIT.State (D × B)) : Prop :=
  ∀ d d' x y, τ.matrix (d,x) (d',y) =
    if d = d' then ∑ a, if f a = d then ρ.matrix (a,x) (a,y) else 0 else 0

end Noncomputability.Sampling
end
end

/- Noncomputability.CompareReadAppend -/
section
/-! # The isometry and the exact entropy loss at a comparison -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix ComplexOrder

private theorem isometry_entropy {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ : QIT.State X) (σ : QIT.State Y)
    (M : Matrix Y X ℂ) (iso : Mᴴ * M = 1) (eq : σ.matrix = M * ρ.matrix * Mᴴ) :
    σ.vonNeumann = ρ.vonNeumann := by
  have poly := QIT.Matrix.charpoly_isometry_conj M ρ.matrix iso
  rw [← eq] at poly
  have roots := QIT.Matrix.roots_re_xlog2_sum_eq_of_X_pow_mul_eq
    (Matrix.charpoly_monic σ.matrix).ne_zero (Matrix.charpoly_monic ρ.matrix).ne_zero poly
  rw [σ.pos.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues] at roots
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset]
  congr 1
  simpa [QIT.eigenvalueMultiset, Multiset.map_map, Function.comp_def] using roots

variable {A D B : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B]

/-- The isometry retains all coherences, including those between erased
symbols with distinct differences. No diagonality hypothesis is used. -/
theorem append_read (ρ : QIT.State (A × B)) (f : A → D) :
    let M := comparisonMap B f
    Mᴴ * M = 1 ∧ ∃ σ : QIT.State (A × (D × B)),
      σ.matrix = M * ρ.matrix * Mᴴ ∧ σ.vonNeumann = ρ.vonNeumann ∧ CopiesRead ρ f σ := by
  let M := comparisonMap B f
  have iso : Mᴴ * M = 1 := by
    ext ⟨a,x⟩ ⟨a',y⟩ : 1
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, comparisonMap,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true, Matrix.one_apply]
    by_cases he : a = a' <;> simp [he]
  let σ := QIT.POVM.isometryLiftState ρ M iso
  refine ⟨iso, σ, rfl, isometry_entropy ρ σ M iso rfl, ?_⟩
  have row (a : A) (d : D) (x : B) (j : A × B) :
      M (a,d,x) j = if f a = d then if j = (a,x) then 1 else 0 else 0 := by
    obtain ⟨a',y⟩ := j
    by_cases ha : a = a'
    · subst a'
      simp [M, comparisonMap, eq_comm, ite_and]
    · simp [M, comparisonMap, ha, Ne.symm ha]
  intro a a' d d' x y
  change (M * ρ.matrix * Mᴴ) (a,d,x) (a',d',y) = _
  by_cases h : f a = d <;> by_cases h' : f a' = d' <;>
    simp [Matrix.mul_apply, row, h, h']

/-- The marginal after discarding the erased tuple is the sum of the
diagonal blocks in each difference fiber. -/
theorem compared_read (ρ : QIT.State (A × B)) (f : A → D)
    (σ : QIT.State (A × (D × B))) (copy : CopiesRead ρ f σ) :
    ComparedRead ρ f σ.marginalB := by
  intro d d' x y
  unfold CopiesRead at copy
  rw [QIT.State.marginalB_matrix, QIT.partialTraceA]
  by_cases h : d = d'
  · subst d'
    simp [copy]
  · rw [if_neg h]
    refine sum_eq_zero fun a _ => ?_
    exact (copy a a d d' x y).trans (if_neg (fun e => h (e.1.symm.trans e.2)))

end Noncomputability.Sampling
end


