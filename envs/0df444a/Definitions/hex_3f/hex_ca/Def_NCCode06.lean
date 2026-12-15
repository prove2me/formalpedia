-- Prove2me | Definitions.hex_3f.hex_ca.Def_NCCode06
-- name    : NCCode06
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:18:40.435175+00:00
-- url     : https://prove2.me/theorems/3fcaabcd-d028-563d-a6fd-e4989e4cb2d1
-- title:
--   Finite approximation and strong converse exponents
-- statement:
--   Computable finite grids, rational projection data and channel descriptions relate one-sided entropy estimates to tests on a list of rates. A dimension bound controls the range of rates and accounts for padding the output to a power of two.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Advances.Net.Quantum, Advances.Oracle.Window, Advances.Decay.Table, Advances.Oracle.NoLower.

import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_b4.hex_45.Def_NCSharing04
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_ab.hex_3d.Def_NCOperators
import Mathlib.Data.Fin.SuccPred

/- Advances.Net.Quantum -/
section
/-! Finite evaluation of the one-use quantum optimum in nats.

The trace-polynomial truncation contributes at most one half nat and the
grid introduces at most another half nat. The search is uniform over the two
dimensions and the real rational Choi entries in the manuscript's input. -/

noncomputable section

namespace Noncomputability.Advances
namespace Net

open CapacityPositivity Nonadditivity Entropy Channels Channel
open RationalMatrix (Table matrix)
open scoped Matrix

variable {s : MatrixCode} {T : Channel} (he : Encodes s T)

include he in
theorem objective_eq {t : Table} {ρ : DensityMatrix (Fin T.input)}
    (hρ : ρ.matrix = matrix T.input t) :
    (objective s t).val = price T ρ (trunc T.input T.output) := by
  have hj : matrix (T.output * T.input) (Evaluate.joint s t) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (choiProduct T ρ.matrix) := by
    ext a b : 1
    obtain ⟨⟨x,i⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective a
    obtain ⟨⟨y,j⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective b
    rw [Evaluate.matrix_joint he]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      choiProduct, Matrix.of_apply, hρ]
  have hm (d : ℕ) (u : Table) (r : ℕ) : (RationalMatrix.entropySum (d,u) r).val =
      entropySum (matrix d u) r := RationalMatrix.val_entropySum d u r
  rw [objective, Fraction.val_plus, Fraction.val_flip, ← sub_eq_add_neg,
    he.dims.1, he.dims.2, hm, hm, Evaluate.matrix_receiver he, ← hρ, hj,
    entropySum_reindex, price, KrausChannel.output_matrix]

include he in
theorem score_eq {t : Table} {ρ : DensityMatrix (Fin T.input)}
    (hp : 0 < (matrix T.input t * (matrix T.input t)ᴴ).trace.re)
    (hρ : ρ.matrix = ((((matrix T.input t * (matrix T.input t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) •
      (matrix T.input t * (matrix T.input t)ᴴ)) :
    (score s t).val = price T ρ (trunc T.input T.output) := by
  rw [score, he.dims.1, if_pos (by rw [val_blank, Evaluate.val_mass]; exact hp)]
  exact objective_eq he (hρ.trans (Evaluate.matrix_normalize _ _).symm)

include he in
theorem score_le (t : Table) : (score s t).val ≤ quantumInfo T.kraus + 1 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  by_cases h : 0 < (matrix T.input t * (matrix T.input t)ᴴ).trace.re
  · let σ := gramState (matrix T.input t) h
    rw [score_eq (ρ := σ) he h rfl]
    have hh := (abs_le.mp (price_error T σ)).1
    linarith [coherent_le_quantumInfo T.kraus σ]
  · rw [score, he.dims.1, if_neg (by rw [val_blank, Evaluate.val_mass]; exact h), val_blank]
    exact add_nonneg (quantumInfo_nonneg T.kraus) zero_le_one

include he in
theorem coherent_le_solve (ρ : DensityMatrix (Fin T.input)) :
    coherent T.kraus ρ ≤ (solve s).val + 1 := by
  obtain ⟨t,ht,σ,hp,hσ,h⟩ := cover_density (mass_le_index T.input T.output) ρ
  have hb : (score s t).val ≤ (solve s).val := by
    apply le_best
    simpa only [he.dims.1, he.dims.2] using ht
  rw [score_eq he hp hσ] at hb
  have hd := (control_price T (mesh_pos _).le h _).trans (half_error T.input T.output)
  linarith only [hb, (abs_le.mp hd).2, (abs_le.mp (price_error T ρ)).2]

include he in
theorem accuracy : |(solve s).val - T.q 0 * Real.log 2| ≤ 1 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  have hq : T.q 0 * Real.log 2 = quantumInfo T.kraus := by
    rw [q, zero_add, Nat.cast_one, div_one,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    rfl
  have hlo : quantumInfo T.kraus ≤ (solve s).val + 1 := by
    refine csSup_le ?_ ?_
    · exact ⟨_, maximallyMixed _, rfl⟩
    rintro _ ⟨ρ,rfl⟩
    exact coherent_le_solve he ρ
  have hhi : (solve s).val ≤ quantumInfo T.kraus + 1 :=
    best_le (add_nonneg (quantumInfo_nonneg T.kraus) zero_le_one) (fun t _ => score_le he t)
  rw [hq, abs_le]
  constructor <;> linarith

end Net

/-- A total algorithm on matrix codes, with the stated error on every valid input. -/
theorem quantum_nat_unit : ∃ f : MatrixCode → Fraction, Computable f ∧
    ∀ s T, Encodes s T → |(f s).val - T.q 0 * Real.log 2| ≤ 1 := by
  exact ⟨Net.solve, Net.solve_rec.to_comp, fun _ _ he => Net.accuracy he⟩

end Noncomputability.Advances
end
end

/- Advances.Oracle.Window -/
section
/-! # A finite search below a proposed cutoff

A single approximation to log 2 from below can be used for all the
tests. The one-nat error allowance is charged before dividing by the
number of channel uses.
-/
noncomputable section
namespace Noncomputability.Advances
open Filter Topology Nonadditivity Entropy CapacityPositivity

private theorem finite_window {α : Type} [Primcodable α] {l : α → ℕ} {q : α × ℕ → Prop}
    (hl : Computable l) (hq : ComputablePred q) :
    ComputablePred (fun x => ∀ j : ℕ, j < l x → q (x,j)) := by
  classical
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hq
  have he : Computable fun x => decide (∀ i : Fin (l x), f (x,i.val) = true) := by
    refine (Computable.nat_rec (σ := Bool) (h := fun x z => z.2 && f (x,z.1))
      hl (Computable.const true) (Primrec.and.to_comp.comp
        (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
    intro x
    induction l x with
    | zero => simp
    | succ m ih =>
      refine Bool.eq_iff_iff.mpr ?_
      rw [decide_eq_true_eq,Fin.forall_fin_succ']
      change (Nat.rec (motive := fun _ => Bool) true (fun j t => t && f (x,j)) m &&
        f (x,m)) = true ↔ _
      rw [ih]
      simp
  exact ComputablePred.computable_iff.mpr
    ⟨_, he, funext fun x => propext (by simp [Fin.forall_iff])⟩

private abbrev lo (k : ℕ) : ℝ := entropySum (maximallyMixed (Fin 2)).matrix k

private theorem named_lo : Named lo := by
  have e : Named (fun k : ℕ => 2 / ((k : ℝ) + 1)) := by
    refine ⟨fun k => (2,0,k), (Computable.const 2).pair
      ((Computable.const 0).pair Computable.id), ?_⟩
    intro k
    simp [Fraction.val_eq]
  unfold lo
  simpa [logUpper] using logUpper_named.sub e

private theorem lower_log (k : ℕ) : lo k ≤ Real.log 2 := by
  simpa [lo, maximallyMixed_entropy] using
    sub_nonneg.mp (entropySum_bounds (maximallyMixed (Fin 2)) k).1

private theorem limit_log : Tendsto lo atTop (𝓝 (Real.log 2)) := by
  unfold lo
  simpa [maximallyMixed_entropy] using entropySum_tendsto (maximallyMixed (Fin 2))

theorem quantum_nats {M : Stage → Channel} (hM : Described M) :
    ∃ x : Stage × ℕ → ℝ, Named x ∧ ∀ i j,
      |x (i,j) - (↑(j+1:ℕ):ℝ) * (M i).q j * Real.log 2| ≤ 1 := by
  obtain ⟨s, hs, enc⟩ := hM
  obtain ⟨f,hf,h⟩ := quantum_nat_unit
  let code (t : Stage × ℕ) := ((s t.1).power t.2).rebuild
  have hc : Computable code := MatrixCode.rebuild_rec.to_comp.comp
    (MatrixCode.power_rec.to_comp.comp (hs.comp Computable.fst) Computable.snd)
  refine ⟨_, ⟨_, hf.comp hc, fun _ => rfl⟩, fun i j => ?_⟩
  simpa only [code, Channel.q_power, Channel.grouped] using h _ _ ((enc i).power j)

/-- A recursively enumerable test separating two finite-window inequalities. -/
theorem window {M : Stage → Channel} {u : Stage → ℝ} {l : Stage → ℕ}
    (hM : Described M) (hu : Named u) (hl : Computable l) :
    ∃ p : Stage → Prop, REPred p ∧
      (∀ i, p i → ∀ j, j < l i → (M i).q j < u i) ∧
      (∀ i, (M i).Q + 3 / Real.log 2 < u i → p i) := by
  obtain ⟨x,hx,h⟩ := quantum_nats hM
  let p (z : Stage × ℕ) := 0 < u z.1 ∧
    ∀ j : ℕ, j < l z.1 → x (z.1,j) + 1 < (↑(j+1:ℕ):ℝ) * (u z.1 * lo z.2)
  have hp : ComputablePred p := by
    have hz : Named (fun _ : Stage × ℕ => (0:ℝ)) := by simpa using Named.const (α := Stage × ℕ) 0
    refine search_and (hz.lt (hu.comp Computable.fst)) (finite_window
      (q := fun z : (Stage × ℕ) × ℕ => x (z.1.1,z.2) + 1 <
        (↑(z.2+1:ℕ):ℝ) * (u z.1.1 * lo z.1.2)) (hl.comp Computable.fst) ?_)
    have hx' : Named (fun z : (Stage × ℕ) × ℕ => x (z.1.1,z.2) + 1) := by
      simpa using (hx.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).add
        (Named.const 1)
    exact hx'.lt (Named.scale (Computable.succ.comp Computable.snd)
      (((hu.comp Computable.fst).mul (named_lo.comp Computable.snd)).comp Computable.fst))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨_, search_re hp, ?_, ?_⟩
  · rintro i ⟨t,hu',all⟩ j hj
    have ha := (abs_le.mp (h i j)).1
    have hb := (all j hj).trans_le (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (lower_log t) hu'.le) (by positivity))
    have hc : (↑(j+1:ℕ):ℝ) * ((M i).q j * Real.log 2) <
        (↑(j+1:ℕ):ℝ) * (u i * Real.log 2) := by
      rw [← mul_assoc]
      linarith only [ha,hb]
    exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left hc (by positivity)) h2.le
  · intro i low
    have hQ := ((M i).q_nonneg 0).trans ((M i).q_le_Q 0)
    have ha : (M i).Q * Real.log 2 + 2 < u i * Real.log 2 := by
      have hb := mul_lt_mul_of_pos_right low h2
      rw [add_mul, div_mul_cancel₀ _ h2.ne'] at hb
      linarith
    obtain ⟨t,ht⟩ := ((limit_log.const_mul (u i)).eventually_const_lt ha).exists
    refine ⟨t, lt_trans (by positivity) low, fun j _ => ?_⟩
    have hone : (1:ℝ) ≤ (↑(j+1:ℕ):ℝ) := by simp
    calc
      _ ≤ (↑(j+1:ℕ):ℝ) * (M i).q j * Real.log 2 + 2 := by
        linarith only [(abs_le.mp (h i j)).2]
      _ ≤ (↑(j+1:ℕ):ℝ) * ((M i).Q * Real.log 2 + 2) := by
        rw [mul_add, ← mul_assoc]
        exact add_le_add (by gcongr; exact (M i).q_le_Q j) (by linarith)
      _ < _ := mul_lt_mul_of_pos_left ht (by positivity)

end Noncomputability.Advances
end
end

/- Advances.Decay.Table -/
section
/-! # Computing a rational projection from a Choi table

The Gram factor is found by exact search. We sum over the input
coordinate to compute the range projection. No dilation or Kraus
coefficients are supplied to the algorithm.
-/
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix

theorem same_base {T S : Channel} {z : MatrixCode} (hT : Encodes z T) (hS : Encodes z S)
    (R : ℝ) : Lambda T R = Lambda S R := by
  suffices h : overlap T R = overlap S R by
    unfold Lambda rootOverlap
    rw [h]
  funext n
  obtain ⟨i,o,k,hi,ho,N⟩ := T
  obtain ⟨i',o',k',hi',ho',M⟩ := S
  have ei : i = i' := hT.dims.1.symm.trans hS.dims.1
  have eo : o = o' := hT.dims.2.symm.trans hS.dims.2
  subst i' o'
  have he : (positiveTensorPower N n).output = (positiveTensorPower M n).output := by
    apply Channel.output_eq_of_units
    intro a b
    ext x y : 1
    exact (hT.power_entry n a b x y).trans (hS.power_entry n a b x y).symm
  simp only [overlap, maxMass, he]

def projectionTable (z : MatrixCode × GramCode) : MatrixCode :=
  MatrixCode.pack z.1.2.1 z.2.1 fun i x j y =>
    Fraction.sum z.1.1 fun a =>
      (GramCode.value z.2 x a i).times (GramCode.value z.2 y a j)

open Primrec in
theorem projectionTable_rec : Primrec projectionTable := by
  unfold projectionTable
  refine MatrixCode.pack_rec (fst.comp (snd.comp fst)) (fst.comp snd) ?_
  let A := ((((MatrixCode × GramCode) × ℕ) × ℕ) × ℕ) × ℕ
  have hz : Primrec (fun p : A => p.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  refine Fraction.sum_rec (fst.comp (fst.comp hz)) (Primrec₂.mk ?_)
  have hw := (snd.comp hz).comp (fst (β := ℕ))
  exact Fraction.times_rec.comp
    (GramCode.value_rec hw (snd.comp (fst.comp (fst.comp fst))) snd
      (snd.comp (fst.comp (fst.comp (fst.comp fst)))))
    (GramCode.value_rec hw (snd.comp fst) snd (snd.comp (fst.comp fst)))

theorem effective_projections {A : Type} [Primcodable A] {T : A → Channel} (hT : Described T) :
    ∃ (z : A → MatrixCode) (S : A → Channel), Computable z ∧
      (∀ a, ProjectionInput (z a) (rangeProj (S a))) ∧
      ∀ a R, projectionBase (rangeProj (S a)) R = Lambda (T a) R := by
  obtain ⟨s,hs,enc⟩ := hT
  obtain ⟨w,hw,h⟩ := effective_dilation T s hs enc
  let S := fun a => (T a).ofGram (w a).1 (GramCode.factor (T a) (w a)) (h a).2
  have he (a) : Encodes (s a) (S a) := (enc a).ofGram _ _ (h a).2
  refine ⟨_,S,projectionTable_rec.to_comp.comp (hs.pair hw),?_,?_⟩
  · intro a
    refine ⟨rangeProj_hermitian _,rangeProj_idem _,rangeProj_ne_zero _,?_⟩
    let f := fun i x j y => Fraction.sum (T a).input fun b =>
      (GramCode.value (w a) x b i).times (GramCode.value (w a) y b j)
    refine ⟨fun i x j y => f i x j y, ?_, ?_⟩
    · rw [projectionTable,(enc a).dims.1,(enc a).dims.2]
      exact MatrixCode.pack_eq _ _ f
    · intro i x j y
      change (∑ b : Fin (T a).input, (GramCode.factor (T a) (w a) x (b,i) : ℂ) *
        star (GramCode.factor (T a) (w a) y (b,j) : ℂ)) = _
      simp only [f,Fraction.rat_sum,Fraction.rat_times,Rat.cast_sum,Rat.cast_mul,
        GramCode.factor,star_ratCast]
  · intro a R
    exact (projection_formula (S a) R).trans (same_base (he a) (enc a) R)

end Noncomputability.Advances
end

/- Advances.Oracle.NoLower -/
section
/-! # No uniform semidecision for strict entropy lower bounds -/
namespace Noncomputability.Advances

theorem named_positive_part {A : Type} [Primcodable A] {x : A → ℝ} (hx : Named x) :
    Named (fun a => max 0 (x a)) := by
  have zero : Named (fun _ : A => (0:ℝ)) := by simpa using Named.const (α := A) 0
  obtain ⟨test,ht,eq⟩ := ComputablePred.computable_iff.mp (hx.lt zero)
  obtain ⟨v,hv,ev⟩ := hx
  obtain ⟨z,hz,ez⟩ := zero
  refine ⟨_,Computable.cond ht hz hv,fun a => ?_⟩
  have h : test a = true ↔ x a < 0 := by
    change test a = true ↔ (fun b => x b < 0) a
    rw [eq]
  simp only [Bool.cond_eq_ite,h]
  split
  · rename_i hneg
    rw [ez,max_eq_left hneg.le]
  · rename_i hpos
    rw [ev,max_eq_right (le_of_not_gt hpos)]

theorem no_lower (tests : HardTests) (entropy : EntropyConstruction)
    (search : ∀ (T : Stage → Channel) (x : Stage → ℝ), Described T → Named x →
      REPred (fun i => x i < (T i).hInf)) : False := by
  obtain ⟨T,u,ht,hu,_,yes,no⟩ := entropy_margin tests entropy 0
  refine not_re_of_halting_separation _ ?_ ?_ (search T _ ht hu.neg)
  · intro c h k
    linarith only [yes c h k]
  · intro c h
    obtain ⟨k,hk⟩ := no c h
    exact ⟨k,by linarith only [hk]⟩

theorem no_nonnegative_lower (tests : HardTests) (entropy : EntropyConstruction)
    (search : ∀ (T : Stage → Channel) (x : Stage → ℝ), Described T → Named x →
      (∀ i, 0 ≤ x i) → REPred (fun i => x i < (T i).hInf)) : False := by
  apply no_lower tests entropy
  intro T x ht hx
  have zero : Named (fun _ : Stage => (0:ℝ)) := by simpa using Named.const (α := Stage) 0
  obtain ⟨test,hc,eq⟩ := ComputablePred.computable_iff.mp (hx.lt zero)
  have hp := search T _ ht (named_positive_part hx) (fun i => le_max_left _ _)
  refine (Partrec.cond hc (Computable.const ()).partrec hp).dom_re.of_eq ?_
  intro i
  have h : test i = true ↔ x i < 0 := by
    change test i = true ↔ (fun a => x a < 0) i
    rw [eq]
  simp only [Bool.cond_eq_ite,h]
  split
  · rename_i hneg
    exact iff_of_true trivial (hneg.trans_le (T i).hInf_nonneg)
  · rename_i hpos
    simp [max_eq_right (le_of_not_gt hpos),Part.dom_iff_mem,Part.mem_assert_iff]

end Noncomputability.Advances
end



/- Advances.Strong.Power -/
section
/-! # Relabeling a code and grouping channel uses -/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels RegularizedHolevo Channel
open Filter Topology
open scoped ComplexOrder

section Relabel
variable {I O K J P L : Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] [Fintype L]
  {N : KrausChannel I O K} {M : KrausChannel J P L}

def Achievable (T : KrausChannel I O K) (m : ℕ) (p : ℝ) : Prop :=
  ∃ (ρ : Fin m → DensityMatrix I) (E : Fin m → Matrix O O ℂ),
    (∀ i, (E i).PosSemidef) ∧ (∑ i, E i = 1) ∧
    p = (∑ i, ((T.output (ρ i)).matrix * E i).trace.re) / (m : ℝ)

theorem Achievable.relabel {m : ℕ} {p : ℝ} (h : Achievable N m p)
    (e : Relabel N M) : Achievable M m p := by
  obtain ⟨ρ,E,hE,hI,rfl⟩ := h
  let A := Matrix.reindexAlgEquiv ℂ ℂ e.output
  refine ⟨fun i => (ρ i).reindex e.input, fun i => A (E i),
    fun i => (hE i).submatrix _, ?_, ?_⟩
  · rw [← map_sum, hI, map_one]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e.state]
    change _ = (A (N.output (ρ i)).matrix * A (E i)).trace.re
    rw [← map_mul]
    exact congrArg Complex.re (e.output.symm.sum_comp
      (fun j => ((N.output (ρ i)).matrix * E i) j j)).symm

theorem success_relabel (e : Relabel N M) (m : ℕ) : success N m = success M m := by
  change sSup {p | Achievable N m p} = sSup {p | Achievable M m p}
  exact congrArg sSup (Set.ext fun _ => ⟨fun h => Achievable.relabel h e,
    fun h => Achievable.relabel h e.symm⟩)

end Relabel

theorem block_power (T : Channel) (r : ℝ) (m n : ℕ) :
    block (T.power m) (↑(m + 1 : ℕ) * r) n = block T r (grouped m n) := by
  rw [block, block, success_relabel (T.regroup m n), count, count, grouped_succ,
    Nat.cast_mul, mul_left_comm, mul_assoc]

theorem HasExponent.power {T : Channel} {r e : ℝ} (h : HasExponent T r e) (m : ℕ) :
    HasExponent (T.power m) (↑(m + 1 : ℕ) * r) (↑(m + 1 : ℕ) * e) := by
  unfold HasExponent at *
  refine (tendsto_const_nhds.mul (h.comp (grouped_tendsto m))).congr fun n => ?_
  simp only [Function.comp_apply, block_power, grouped_succ, Nat.cast_mul]
  have hm : (↑(m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

end Noncomputability.Advances.Strong
end
end

/- Noncomputability.LogCodeModel -/
section
/-! # Integer codes for rational linear combinations of binary logarithms -/

namespace Noncomputability

/-- The triple represents the logarithm of a positive rational divided by
a positive integer. All three positive integers are stored minus one. -/
abbrev LogCode := ℕ × ℕ × ℕ

namespace LogCode

noncomputable def value (c : LogCode) : ℝ :=
  (QIT.log2 (c.1+1 : ℝ) - QIT.log2 (c.2.1+1 : ℝ)) / (c.2.2+1 : ℝ)

/-- Round each logarithm upward after raising both integers to the same
power. The two rounding errors enter with opposite signs. -/
def approx (c : LogCode) (n : ℕ) : Fraction :=
  (Nat.clog 2 ((c.1+1)^(n+1)), Nat.clog 2 ((c.2.1+1)^(n+1)), (c.2.2+1)*(n+1)-1)

def add (c d : LogCode) : LogCode :=
  ((c.1+1)^(d.2.2+1) * (d.1+1)^(c.2.2+1) - 1,
   (c.2.1+1)^(d.2.2+1) * (d.2.1+1)^(c.2.2+1) - 1,
   (c.2.2+1)*(d.2.2+1)-1)

def weight (q : Fraction) (c : LogCode) : LogCode :=
  ((c.1+1)^q.1 * (c.2.1+1)^q.2.1 - 1,
   (c.2.1+1)^q.1 * (c.1+1)^q.2.1 - 1,
   (q.2.2+1)*(c.2.2+1)-1)

def term (q : Fraction) : LogCode :=
  weight q (q.1 - q.2.1 - 1, q.2.2, 0)

def sum (n : ℕ) (f : ℕ → LogCode) : LogCode :=
  Nat.rec (motive := fun _ => LogCode) (0,0,0) (fun i c => add c (f i)) n

end LogCode

/-- A computable family of exact logarithmic expressions. -/
def LogNamed {α : Type} [Primcodable α] (f : α → ℝ) : Prop :=
  ∃ u : α → LogCode, Computable u ∧ ∀ a, LogCode.value (u a) = f a

end Noncomputability
end

/- Noncomputability.LogArithmetic -/
section
/-! # Arithmetic on exact codes for base-two logarithms -/

namespace Noncomputability.LogCode

private theorem decode {n : ℕ} (h : 0 < n) : ((n - 1 : ℕ) : ℝ) + 1 = n := by
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel h]

private theorem log_product (a b r s : ℕ) :
    QIT.log2 ((((a+1)^r * (b+1)^s - 1 : ℕ) : ℝ) + 1) =
      r * QIT.log2 (a+1 : ℝ) + s * QIT.log2 (b+1 : ℝ) := by
  rw [decode (by positivity)]
  push_cast
  rw [QIT.log2_mul (by positivity) (by positivity)]
  unfold QIT.log2
  rw [Real.log_pow, Real.log_pow]
  ring

theorem value_add (c d : LogCode) : value (add c d) = value c + value d := by
  simp only [value, add, log_product]
  rw [decode (by positivity)]
  push_cast
  field_simp
  ring

theorem value_weight (q : Fraction) (c : LogCode) :
    value (weight q c) = q.val * value c := by
  simp only [value, weight, Fraction.val_eq, log_product]
  rw [decode (by positivity)]
  push_cast
  field_simp
  ring

theorem value_term (q : Fraction) (hq : 0 ≤ q.val) :
    value (term q) = QIT.xlog2 q.val := by
  rw [term, value_weight, QIT.xlog2_eq_mul_log2]
  rcases hq.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  have hs : q.2.1 < q.1 := by
    rw [Fraction.val_eq, div_pos_iff_of_pos_right (by positivity), sub_pos] at h
    exact_mod_cast h
  congr 1
  simp only [value, Nat.cast_zero, zero_add, div_one]
  rw [decode (Nat.sub_pos_of_lt hs), Nat.cast_sub hs.le, Fraction.val_eq]
  unfold QIT.log2
  rw [Real.log_div (by exact (sub_pos.mpr (by exact_mod_cast hs)).ne') (by positivity), sub_div]

theorem value_sum (n : ℕ) (f : ℕ → LogCode) :
    value (sum n f) = ∑ i : Fin n, value (f i) := by
  induction n with
  | zero => simp [sum, value]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show sum (n+1) f = add (sum n f) (f n) by rfl, value_add, ih]
    rfl

section
open Primrec

private theorem mul_code {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x - 1 :=
  nat_sub.comp (nat_mul.comp hf hg) (const 1)

private theorem top : Primrec (fun c : LogCode => c.1+1) := succ.comp fst
private theorem bot : Primrec (fun c : LogCode => c.2.1+1) := succ.comp (fst.comp snd)
private theorem den : Primrec (fun c : LogCode => c.2.2+1) := succ.comp (snd.comp snd)

theorem add_rec : Primrec₂ add :=
  (mul_code (Binary.pow_rec.comp (top.comp fst) (den.comp snd))
    (Binary.pow_rec.comp (top.comp snd) (den.comp fst))).pair
  ((mul_code (Binary.pow_rec.comp (bot.comp fst) (den.comp snd))
    (Binary.pow_rec.comp (bot.comp snd) (den.comp fst))).pair
    (mul_code (den.comp fst) (den.comp snd)))

theorem weight_rec : Primrec₂ weight :=
  (mul_code (Binary.pow_rec.comp (top.comp snd) (fst.comp fst))
    (Binary.pow_rec.comp (bot.comp snd) (fst.comp (snd.comp fst)))).pair
  ((mul_code (Binary.pow_rec.comp (bot.comp snd) (fst.comp fst))
    (Binary.pow_rec.comp (top.comp snd) (fst.comp (snd.comp fst)))).pair
    (mul_code (den.comp fst) (den.comp snd)))

theorem term_rec : Primrec term :=
  weight_rec.comp Primrec.id
    ((nat_sub.comp (nat_sub.comp fst (fst.comp snd)) (const 1)).pair
      ((snd.comp snd).pair (const 0)))

end

open Computable in
theorem sum_comp {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → LogCode}
    (hn : Computable n) (hf : Computable₂ f) :
    Computable fun a => sum (n a) (f a) :=
  nat_rec (σ := LogCode) (h := fun a p => add p.2 (f a p.1)) hn (const (0,0,0))
    (add_rec.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

end Noncomputability.LogCode
end

/- Noncomputability.LogNamed -/
section
/-! # Effective entropy sums with rational masses -/

namespace Noncomputability

variable {α β : Type} [Primcodable α] [Primcodable β] {f g : α → ℝ}

theorem Named.logNamed (hf : Named f) : LogNamed f := by
  obtain ⟨u,hu,eq⟩ := hf
  refine ⟨_, LogCode.weight_rec.to_comp.comp hu (Computable.const (1,0,0)), ?_⟩
  intro x
  rw [LogCode.value_weight,eq]
  have one : LogCode.value (1,0,0) = 1 := by
    norm_num [LogCode.value, QIT.log2_one, QIT.log2_two]
  rw [one,mul_one]

theorem Named.xlog2 (hf : Named f) (hn : ∀ a, 0 ≤ f a) :
    LogNamed fun a => QIT.xlog2 (f a) := by
  obtain ⟨u,hu,eq⟩ := hf
  refine ⟨_, LogCode.term_rec.to_comp.comp hu, ?_⟩
  intro x
  rw [LogCode.value_term _ (by rw [eq]; exact hn x),eq]

theorem LogNamed.comp (hf : LogNamed f) {i : β → α} (hi : Computable i) :
    LogNamed fun a => f (i a) := by
  obtain ⟨u,hu,eq⟩ := hf
  exact ⟨_,hu.comp hi,fun a => eq (i a)⟩

theorem LogNamed.add (hf : LogNamed f) (hg : LogNamed g) :
    LogNamed fun a => f a + g a := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,LogCode.add_rec.to_comp.comp hu hv,
    fun x => by rw [LogCode.value_add,eu,ev]⟩

theorem LogNamed.weight (hf : LogNamed f) (hg : Named g) :
    LogNamed fun a => g a * f a := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  exact ⟨_,LogCode.weight_rec.to_comp.comp hv hu,
    fun x => by rw [LogCode.value_weight,eu,ev]⟩

theorem LogNamed.neg (hf : LogNamed f) : LogNamed fun a => -f a := by
  simpa only [Nat.cast_one,neg_one_mul] using hf.weight (Named.const 1).neg

theorem LogNamed.sub (hf : LogNamed f) (hg : LogNamed g) :
    LogNamed fun a => f a - g a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem LogNamed.finSum {n : α → ℕ} {u : α × ℕ → ℝ}
    (hn : Computable n) (hu : LogNamed u) :
    LogNamed fun a => ∑ i : Fin (n a), u (a,i.val) := by
  obtain ⟨v,hv,ev⟩ := hu
  refine ⟨_,LogCode.sum_comp (f := fun a i => v (a,i)) hn hv,?_⟩
  intro a
  rw [LogCode.value_sum]
  exact Finset.sum_congr rfl fun i _ => ev (a,i.val)

theorem LogNamed.fintypeSum {I : Type} [Fintype I] {p : α → I → ℝ}
    (hp : ∀ i, LogNamed fun a => p a i) :
    LogNamed fun a => ∑ i, p a i := by
  classical
  suffices h : ∀ s : Finset I, LogNamed fun a => ∑ i ∈ s, p a i from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Nat.cast_zero] using
      (Named.const (α := α) 0).logNamed
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

theorem LogNamed.bits {I : Type} [Fintype I] {p : α → I → ℝ}
    (hp : ∀ i, Named fun a => p a i) (hn : ∀ a i, 0 ≤ p a i) :
    LogNamed fun a => Control.bits (p a) := by
  exact (LogNamed.fintypeSum (p := fun a i => QIT.xlog2 (p a i))
    fun i => (hp i).xlog2 fun a => hn a i).neg

/-- Values of the rational program outside the sum do not matter. -/
theorem LogNamed.codedBits {I : α → Type} [∀ a, Fintype (I a)] {p : ∀ a, I a → ℝ}
    {n : α → ℕ} (hn : Computable n) {u : α × ℕ → ℝ} (hu : Named u)
    (enum : ∀ a, ∃ e : Fin (n a) ≃ I a, ∀ i, u (a,i.val) = p a (e i))
    (pos : ∀ a i, 0 ≤ p a i) :
    LogNamed fun a => Control.bits (p a) := by
  obtain ⟨v,hv,eq⟩ := hu
  let y (a : α) (i : ℕ) := LogCode.term (v (a,i))
  have hy : Computable₂ y := LogCode.term_rec.to_comp.comp hv
  refine LogNamed.neg ⟨_,LogCode.sum_comp hn hy,?_⟩
  intro a
  obtain ⟨e,he⟩ := enum a
  rw [LogCode.value_sum]
  refine Eq.trans ?_ (e.sum_comp (fun i => QIT.xlog2 (p a i)))
  refine Finset.sum_congr rfl fun i _ => ?_
  change LogCode.value (LogCode.term (v (a,i.val))) = _
  rw [LogCode.value_term _ (by rw [eq,he]; exact pos _ _),eq,he]

end Noncomputability
end

/- Noncomputability.BellModeModel -/
section
/-! # Retained payloads and raw activations have distinct nomination rights -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.BellDraw

/-- The extra full-width outcome is a retained payload. It cannot be nominated. -/
abbrev Mode := Option Bool ⊕ Unit

def modeMass (θ a u : ℝ) : Mode → ℝ
  | .inr () => θ
  | .inl none => 1-θ-a-u
  | .inl (some true) => a
  | .inl (some false) => u

variable {b n : ℕ} (ω : BellDraw b n) (i : Fin n)

def modeX : Mode := if .inr () ∈ mask ω i then .inr () else .inl (report ω i)

def modeY : Mode := .inl (secondWidth ω i)

end Noncomputability.Sampling.Pivot.BellDraw
end
end

/- Noncomputability.PortDecisionModel -/
section
/-! # Conditional nominations after the two deletion coins -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.BellDraw
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

/-- Mass of an eligible raw port after marking at rate t and deleting
a marked port at rate d. -/
def eligibleRate (a t d : ℝ) := a * (1 - t*d)

/-- Prescribe the unconditional rates π and abstain with the balance. -/
def proposal (e : ℝ) (π : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1 - (∑ j, π j) / e
  | some j => π j / e

abbrev Decision (n : ℕ) := Bool × Bool × Option (Fin n)

/-- The first bit marks a port. The second says it survives if marked. -/
def decisionMass (a t d : ℝ) (π : Fin n → ℝ) (z : Decision n) : ℝ :=
  (if z.1 then t else 1-t) * (if z.2.1 then 1-d else d) *
    proposal (eligibleRate a t d) π z.2.2

def decision (v : Mode) (z : Decision n) : Port n :=
  match v with
  | .inr () => .inl (some true)
  | .inl (some true) =>
    if z.1 && !z.2.1 then .inl none else offer (some true) true z.2.2
  | .inl w => .inl w

/-- The three abstention outcomes and the nominations at a single port. -/
def portMass (θ e u : ℝ) (π : Fin n → ℝ) : Port n → ℝ
  | .inl none => 1-θ-e-u
  | .inl (some false) => u
  | .inl (some true) => θ+e-∑ j, π j
  | .inr j => π j

def marked (z : Fin n → Decision n) : Masks n := univ.filter fun i => (z i).1

def kept (z : Fin n → Decision n) : Masks n := univ.filter fun i => (z i).2.1

def proposed (z : Fin n → Decision n) (i : Fin n) := (z i).2.2

def finalFlags {b : ℕ} (ω : BellDraw b n) (x y : Fin n → Decision n) :=
  flags ω (marked x) (marked y) (kept x) (kept y) (proposed x) (proposed y)

end Noncomputability.Sampling.Pivot.BellDraw
end
end

/- Noncomputability.SignedRates -/
section
/-! # Exact rational expressions for the public choices -/

namespace Noncomputability
open Control Sampling.Pivot.BellDraw

variable {α : Type} [Primcodable α] {f g : α → ℝ}

theorem Named.ratConst (r : ℚ) : Named (fun _ : α => (r : ℝ)) := by
  obtain ⟨q,eq⟩ := Fraction.rat_surjective r
  exact ⟨_,Computable.const q,fun _ => by simp [Fraction.val,eq]⟩

theorem Named.cond {c : α → Bool} (hc : Computable c) (hf : Named f) (hg : Named g) :
    Named fun a => if c a then f a else g a := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  refine ⟨_,Computable.cond hc hu hv,fun a => ?_⟩
  cases e : c a <;> simp [e,eu,ev]

theorem Named.pow (hf : Named f) (n : ℕ) : Named fun a => (f a)^n := by
  induction n with
  | zero => simpa using (Named.const (α := α) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Named.inv (hf : Named f) : Named fun a => (f a)⁻¹ := by
  obtain ⟨u,hu,eu⟩ := hf
  let r (q : Fraction) : Fraction :=
    if q.2.1 < q.1 then (q.2.2+1, 0, q.1-q.2.1-1)
    else if q.1 < q.2.1 then (0, q.2.2+1, q.2.1-q.1-1) else (0,0,0)
  have hr : Primrec r := by
    open Primrec in
      exact Primrec.ite (nat_lt.comp (fst.comp snd) fst)
        ((succ.comp (snd.comp snd)).pair ((Primrec.const 0).pair
          (nat_sub.comp (nat_sub.comp fst (fst.comp snd)) (Primrec.const 1))))
        (Primrec.ite (nat_lt.comp fst (fst.comp snd))
          ((Primrec.const 0).pair ((succ.comp (snd.comp snd)).pair
            (nat_sub.comp (nat_sub.comp (fst.comp snd) fst) (Primrec.const 1)))) (Primrec.const (0,0,0)))
  have decode {m n : ℕ} (h : n < m) : ((m-n-1 : ℕ) : ℝ) + 1 = (m : ℝ) - n := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ m-n),
      Nat.cast_sub h.le]
  refine ⟨_,hr.to_comp.comp hu,fun a => ?_⟩
  change (r (u a)).val = (f a)⁻¹
  rw [← eu a, Fraction.val_eq,Fraction.val_eq, inv_div]
  dsimp only [r]
  split
  · rename_i h
    simp [decode h]
  · split
    · rename_i h
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_sub, decode h]
      rw [← neg_sub ((u a).1 : ℝ) (u a).2.1, neg_div_neg_eq]
    · have e : (u a).1 = (u a).2.1 := by omega
      simp [e]

theorem Named.div (hf : Named f) (hg : Named g) : Named fun a => f a / g a := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

/-- A program for the summands can receive indices outside a finite sum.
The identity for signed values removes any condition on those indices. -/
theorem Named.signedXlog (hf : Named f) : LogNamed fun a => QIT.xlog2 (f a) := by
  have two : Named (fun _ : α => (2:ℝ)) := by simpa using (Named.const (α := α) 2)
  have code := ((hf.pow 2).xlog2 fun _ => sq_nonneg _).weight (two.mul hf).inv
  convert code using 1
  funext a
  by_cases h : f a = 0
  · simp [h,QIT.xlog2_eq_mul_log2]
  rw [QIT.xlog2_eq_mul_log2,QIT.xlog2_eq_mul_log2,QIT.log2,QIT.log2,Real.log_pow]
  push_cast
  field_simp

theorem LogNamed.signedBits {I : Type} [Fintype I] {p : α → I → ℝ}
    (hp : ∀ i, Named fun a => p a i) : LogNamed fun a => Control.bits (p a) := by
  exact (LogNamed.fintypeSum (p := fun a i => QIT.xlog2 (p a i))
    fun i => (hp i).signedXlog).neg

theorem LogNamed.proposalBits {n : α → ℕ} {w : α × ℕ → ℝ}
    (hn : Computable n) (hf : Named f) (hw : Named w) :
    LogNamed fun a => Control.bits (proposal (f a) (fun i : Fin (n a) => w (a,i.val))) := by
  have one : Named (fun _ : α => (1:ℝ)) := by simpa using Named.const (α := α) 1
  have none := (one.sub ((Named.finSum hn hw).div hf)).signedXlog
  have some' := LogNamed.finSum hn (hw.div (hf.comp Computable.fst)).signedXlog
  simpa only [Control.bits, Fintype.sum_option, proposal] using (none.add some').neg

end Noncomputability
end

/- Advances.Oracle.Bounded -/
section
/-! # Finite conjunctions of semidecidable tests

The checks may diverge. Running them in order suffices because all
must accept before the finite conjunction accepts.
-/
namespace Noncomputability.Advances

theorem re_bounded {A : Type} [Primcodable A] {p : A × ℕ → Prop} {n : A → ℕ}
    (hp : REPred p) (hn : Computable n) : REPred (fun a => ∀ j, j < n a → p (a,j)) := by
  let f (a : A) (j : ℕ) := Part.assert (p (a,j)) (fun _ => Part.some ())
  have h : Partrec₂ (fun a : A => fun z : ℕ × Unit => f a z.1) :=
    (Partrec.comp hp (Computable.fst.pair (Computable.fst.comp Computable.snd))).to₂
  refine (Partrec.nat_rec hn (Computable.const ()).partrec h).dom_re.of_eq fun a => ?_
  let g := Nat.rec (motive := fun _ => Part Unit) (Part.some ())
    (fun j acc => acc.bind fun _ => f a j)
  change (g (n a)).Dom ↔ _
  induction n a with
  | zero => simp [g]
  | succ m ih =>
    change ((g m).bind (fun _ => f a m)).Dom ↔ _
    rw [Part.bind_dom,Nat.forall_lt_succ_right]
    have hf : (f a m).Dom ↔ p (a,m) := by
      simp [f,Part.dom_iff_mem, Part.mem_assert_iff]
    simp only [exists_const_iff,ih,hf,nonempty_prop]

end Noncomputability.Advances
end

/- Advances.Strong.Grid -/
section
/-!
# Lower cuts from a partial exponent estimator

For k = m + 1, use the k-fold channel at rates kD - jx for j = 0,...,k-1.
Accept this grid only if every answer exceeds x + ε. Soundness is inductive:
the preceding answers certify that the next query is above capacity.
Completeness uses a single lower bound on the exponent over the whole grid.
-/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity

variable {A : Type} [Primcodable A]

/-- A divergent call gives no witness. -/
private lemma re_high {g : A →. Fraction} (hg : Partrec g) {z : A → ℝ} (hz : Named z) :
    REPred fun a => ∃ y ∈ g a, z a < y.val := by
  have hy : Named (fun a : A × Fraction => a.2.val) := ⟨_, Computable.snd, fun _ => rfl⟩
  let test (a : A) (y : Fraction) := Part.assert (z a < y.val) (fun _ => Part.some ())
  have ht : Partrec₂ test := ((hz.comp Computable.fst).lt hy).to_re
  refine (hg.bind ht).dom_re.of_eq fun a => ?_
  simp [test, Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_assert_iff]

private def point (x : ℝ) (m j : ℕ) := (j:ℝ) * x / ((m+1 : ℕ) : ℝ)

private lemma point_nonneg {x : ℝ} (hx : 0 ≤ x) (m j : ℕ) : 0 ≤ point x m j := by
  unfold point
  positivity

private lemma point_mul (x : ℝ) (m j : ℕ) :
    ((m+1 : ℕ) : ℝ) * point x m j = (j:ℝ) * x :=
  mul_div_cancel₀ _ (by positivity)

private lemma grid_iff (T : Channel) (x ε : ℝ) (hx : 0 ≤ x) (hp : 0 < T.hInf)
    (pass : ℕ → ℕ → Prop)
    (hpass : ∀ m j, point x m j < T.hInf →
      (pass m j → x < ((m+1 : ℕ) : ℝ) * -Scalar.log2 (Lambda T (point x m j))) ∧
      (x + 2 * ε < ((m+1 : ℕ) : ℝ) * -Scalar.log2 (Lambda T (point x m j)) → pass m j)) :
    (∃ m, ∀ j < m+1, pass m j) ↔ x < T.hInf := by
  constructor
  · rintro ⟨m, hm⟩
    have hk : (0 : ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
    have hs (j : ℕ) (hj : j ≤ m+1) : point x m j < T.hInf := by
      induction j with
      | zero => simpa [point] using hp
      | succ j ih =>
        have hj' : j < m+1 := hj
        have ht := ih hj'.le
        have hlo := (hpass m j ht).1 (hm j hj')
        have hhi := (decay_loss T _ (point_nonneg hx m j) ht).2
        have h := hlo.trans_le (mul_le_mul_of_nonneg_left hhi hk.le)
        rw [mul_sub, point_mul] at h
        rw [point, div_lt_iff₀ hk, Nat.cast_succ j]
        linarith only [h]
    have hh := hs (m+1) le_rfl
    rwa [point, mul_div_cancel_left₀ _ hk.ne'] at hh
  · intro hx'
    have hp' := (decay_loss T x hx hx').1
    obtain ⟨m,hm⟩ := exists_nat_gt ((x + 2 * ε) / -Scalar.log2 (Lambda T x))
    have hh := (div_lt_iff₀ hp').mp (hm.trans (Nat.cast_lt.mpr (Nat.lt_succ_self m)))
    refine ⟨m, fun j hj => ?_⟩
    have hu : point x m j ≤ x := by
      rw [point, div_le_iff₀ (by positivity), mul_comm x]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hx
    have hl := Real.log_le_log (base_pos T _) (base_mono T _ hu)
    apply (hpass m j (hu.trans_lt hx')).2
    exact hh.trans_le (mul_le_mul_of_nonneg_left
      (neg_le_neg (div_le_div_of_nonneg_right hl Scalar.log_two_pos.le)) (by positivity))

/-- The test is required to return a reliable answer only at legal queries. -/
theorem grid_search (T M : A → Channel) (D : A → ℕ) (x : A → ℝ)
    (hm : Described M) (hd : Computable D) (hx : Named x) (hx0 : ∀ i, 0 ≤ x i)
    (hp : ∀ i, 0 < (T i).hInf) (hc : ∀ i, (M i).C = (D i : ℝ) - (T i).hInf)
    (he : ∀ i R, 0 ≤ R → R < (T i).hInf →
      HasExponent (M i) ((D i : ℝ) - R) (-Scalar.log2 (Lambda (T i) R)))
    (ε : ℚ) (hest : EstimatesExponent ε) : REPred fun i => x i < (T i).hInf := by
  obtain ⟨s, hs, enc⟩ := hm.powers
  obtain ⟨f, hf, err⟩ := hest
  let k (a : A × ℕ) := a.2 + 1
  have hk : Computable k := Computable.succ.comp Computable.snd
  have hx' : Named fun a : (A × ℕ) × ℕ => x a.1.1 :=
    hx.comp (Computable.fst.comp Computable.fst)
  have hr : Named (fun a : (A × ℕ) × ℕ =>
      (k a.1 : ℝ) * D a.1.1 - (a.2 : ℝ) * x a.1.1) :=
    (((Named.nat hd).comp (Computable.fst.comp Computable.fst)).scale
      (hk.comp Computable.fst)).sub (hx'.scale Computable.snd)
  obtain ⟨r, hr, er⟩ := hr
  let g (a : (A × ℕ) × ℕ) := f (s a.1, r a)
  have hg : Partrec g := hf.comp ((hs.comp Computable.fst).pair hr)
  have ht := re_high hg (hx'.add (Named.ratConst ε))
  refine (dovetail_re (re_bounded ht hk)).of_eq fun i => ?_
  let pass (m j : ℕ) := ∃ y ∈ g ((i,m),j), x i + (ε:ℝ) < y.val
  refine grid_iff (T i) (x i) ε (hx0 i) (hp i) pass ?_
  intro m j hj
  have hpos : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hq : (r ((i,m),j)).val = ((m+1 : ℕ) : ℝ) * ((D i : ℝ) - point (x i) m j) := by
    rw [er, mul_sub, point_mul]
  have hlegal : ((M i).power m).C < (r ((i,m),j)).val := by
    rw [hq, Channel.C_power, hc]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hj _) hpos
  have hpow := (he i _ (point_nonneg (hx0 i) m j) hj).power m
  rw [← hq] at hpow
  obtain ⟨y, hy, hy'⟩ := err _ _ (enc (i,m)) _ _ hlegal hpow
  have hdist := abs_le.mp hy'
  constructor
  · rintro ⟨z, hz, hlt⟩
    have heq := Part.mem_unique hz hy
    rw [heq] at hlt
    linarith only [hlt, hdist.2]
  · intro hlt
    exact ⟨y, hy, by linarith only [hlt, hdist.1]⟩

end Noncomputability.Advances.Strong
end
end

/- Advances.Strong.Limit -/
section
/-!
# Operational exponent from a comparison with projected overlap

A fixed positive prefactor changes the normalized logarithm by a term
of order 1/(n+1), hence does not change its limit.
-/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Filter Topology

private lemma scaled_limit (T : Channel) (R c : ℝ) (hR : 0 ≤ R) (hc : 0 < c) :
    Tendsto (fun n => -Scalar.log2 (c * overlap T R n) / ((n+1 : ℕ) : ℝ))
      atTop (𝓝 (-Scalar.log2 (Lambda T R))) := by
  have ht := (((root_limit T R hR).log (base_pos T R).ne').div_const (Real.log 2)).neg
  have hu := ht.sub (one_div_block_tendsto.mul_const (Scalar.log2 c))
  rw [zero_mul, sub_zero] at hu
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  have hlog := Real.log_mul hc.ne' (overlap_pos T R n).ne'
  have he : Real.log (overlap T R n) = ((n+1 : ℕ) : ℝ) * Real.log (rootOverlap T R n) :=
    (congrArg Real.log (root_pow T R n).symm).trans (Real.log_pow _ _)
  simp only [Scalar.log2, hlog, he]
  have h2 := Scalar.log_two_pos
  field_simp
  ring

private lemma neg_log2_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    -Scalar.log2 y / ((n+1 : ℕ) : ℝ) ≤ -Scalar.log2 x / ((n+1 : ℕ) : ℝ) :=
  div_le_div_of_nonneg_right (neg_le_neg
    (div_le_div_of_nonneg_right (Real.log_le_log hx hxy) Scalar.log_two_pos.le))
      (by positivity)

/-- The finite success inequalities determine the operational exponent. -/
theorem hasExponent_of_bounds (T M : Channel) (R r : ℝ) (hR : 0 ≤ R)
    (h : ∀ n, overlap T R n / 2 ≤ block M r n ∧ block M r n ≤ 3 * overlap T R n) :
    HasExponent M r (-Scalar.log2 (Lambda T R)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (scaled_limit T R 3 hR (by norm_num)) (scaled_limit T R (1/2) hR (by norm_num)) ?_ ?_
  · intro n
    have hp := div_pos (overlap_pos T R n) (by norm_num : (0:ℝ) < 2)
    exact neg_log2_antitone (hp.trans_le (h n).1) (h n).2 n
  · intro n
    have hp := mul_pos (by norm_num : (0:ℝ) < 1/2) (overlap_pos T R n)
    exact neg_log2_antitone hp (by rw [one_div, inv_mul_eq_div]; exact (h n).1) n

end Noncomputability.Advances.Strong
end
end

/- Advances.Strong.Mixed -/
section
/-!
# Appending a maximally mixed qubit

A fair public flag independent of the input adds exactly one bit per use
to minimum output entropy. The rational Choi matrix consists of two copies
of the original matrix scaled by one half, with zero off-diagonal blocks.
-/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels RegularizedHolevo StateEnsembles
open Noncomputability.Sharing Channel
open Filter Topology

namespace Mixed

def fair (F : Type) [Fintype F] [Nonempty F] : FlagLaw F where
  weight _ := 1 / Fintype.card F
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

lemma fair_state (F : Type) [Fintype F] [DecidableEq F] [Nonempty F] :
    (fair F).state = maximallyMixed F := by
  apply DensityMatrix.ext
  ext i j
  by_cases h : i = j <;> simp [FlagLaw.state, fair, maximallyMixed, h]

section
variable (F G : Type) [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype G] [DecidableEq G] [Nonempty G]
variable {I O K J P L : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype K]
    [Fintype J] [DecidableEq J] [Fintype P] [Fintype L]
    (N : KrausChannel I O K) (M : KrausChannel J P L)

def tag := flagged (fair F) (fun _ => N)

lemma tag_entropy [DecidableEq O] (ρ : DensityMatrix I) :
    ((tag F N).output ρ).vonNeumann =
      (N.output ρ).vonNeumann + Real.log (Fintype.card F) := by
  rw [tag, flagged_output (fair F) (fun _ => N) ρ (N.output ρ) (fun _ => rfl),
    fair_state, DensityMatrix.tensor_entropy, maximallyMixed_entropy, add_comm]

lemma tag_minimum [DecidableEq O] [Nonempty I] :
    (tag F N).minimumEntropy = N.minimumEntropy + Real.log (Fintype.card F) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf (N.outputs_nonempty.image DensityMatrix.vonNeumann) ?_
    rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    rw [sub_le_iff_le_add, ← tag_entropy]
    exact minimumEntropy_le (show (tag F N).output ρ ∈ (tag F N).outputs from ⟨ρ,rfl⟩)
  · refine le_csInf ((tag F N).outputs_nonempty.image DensityMatrix.vonNeumann) ?_
    rintro _ ⟨_, ⟨ρ,rfl⟩, rfl⟩
    rw [tag_entropy]
    exact add_le_add_left (minimumEntropy_le (show N.output ρ ∈ N.outputs from ⟨ρ,rfl⟩)) _

private def shuffle (A B C D : Type) : ((A × B) × C × D) ≃ ((A × C) × B × D) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent uniform flags regroup into a uniform flag on the product.
The input registers do not change. -/
def tag_tensor : Relabel ((tag F N).tensor (tag G M)) (tag (F × G) (N.tensor M)) where
  input := Equiv.refl _
  output := shuffle _ _ _ _
  env := shuffle _ _ _ _
  eq := by
    rintro ⟨⟨f,k⟩,⟨g,l⟩⟩ ⟨⟨x,b⟩,⟨y,c⟩⟩ ⟨i,j⟩
    change (tag F N).kraus (f,k) (x,b) i * (tag G M).kraus (g,l) (y,c) j =
      (tag (F × G) (N.tensor M)).kraus ((f,g),(k,l)) ((x,y),(b,c)) (i,j)
    simp only [tag, flagged_kraus, Prod.mk.injEq]
    by_cases hx : x = f
    · by_cases hy : y = g
      · have h : (fair (F × G)).weight (f,g) = (fair F).weight f * (fair G).weight g := by
          simp [fair, Fintype.card_prod, one_div, mul_comm]
        rw [if_pos hx, if_pos hy, if_pos ⟨hx,hy⟩, h,
          Real.sqrt_mul ((fair F).nonneg _), Complex.ofReal_mul]
        change _ = _ * (N.kraus k b i * M.kraus l c j)
        ring
      · simp [hy]
    · simp [hx]

end

/-- The high output digit stores the fair qubit. -/
def channel (T : Channel) : Channel where
  input := T.input
  output := 2 * T.output
  env := 2 * T.env
  input_pos := T.input_pos
  output_pos := Nat.mul_pos (by decide) T.output_pos
  kraus := ((tag (Fin 2) T.kraus).reindex (Equiv.refl _) finProdFinEquiv).reindexKraus
    finProdFinEquiv

def base (T : Channel) : Relabel (channel T).kraus (tag (Fin 2) T.kraus) where
  input := Equiv.refl _
  output := finProdFinEquiv.symm
  env := finProdFinEquiv.symm
  eq _ _ _ := rfl

def power (T : Channel) : (n : ℕ) → Relabel (positiveTensorPower (channel T).kraus n)
    (tag (PositiveTensorIndex (Fin 2) n) (positiveTensorPower T.kraus n))
  | 0 => base T
  | n+1 => ((power T n).tensor (base T)).trans (tag_tensor _ _ _ _)

theorem block (T : Channel) (n : ℕ) : (channel T).h n = T.h n + 1 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero (channel T).input := ⟨(channel T).input_pos.ne'⟩
  rw [Channel.h, (power T n).minimum_eq, tag_minimum, positiveTensorIndex_card,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, add_div, add_div,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', div_self (by positivity), Channel.h]

theorem limit (T : Channel) : (channel T).hInf = T.hInf + 1 :=
  tendsto_nhds_unique (channel T).h_tendsto_hInf
    ((T.h_tendsto_hInf.add tendsto_const_nhds).congr fun n => (block T n).symm)

def entry (x : MatrixCode) (i a j b : ℕ) : Fraction :=
  if a / x.2.1 = b / x.2.1 then
    (x.entry i (a % x.2.1) j (b % x.2.1)).over 2
  else (0,0,0)

def code (x : MatrixCode) : MatrixCode := MatrixCode.pack x.1 (2 * x.2.1) (entry x)

open Primrec in
theorem code_rec : Primrec code := by
  unfold code
  refine MatrixCode.pack_rec fst (nat_mul.comp (const 2) (fst.comp snd)) ?_
  let P := (((MatrixCode × ℕ) × ℕ) × ℕ) × ℕ
  have hx : Primrec (fun p : P => p.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun p : P => p.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have ha : Primrec (fun p : P => p.1.1.2) := snd.comp (fst.comp fst)
  have hj : Primrec (fun p : P => p.1.2) := snd.comp fst
  have hd := fst.comp (snd.comp hx)
  exact Primrec.ite (Primrec.eq.comp (nat_div.comp ha hd) (nat_div.comp snd hd))
    (Fraction.over_rec.comp
      (MatrixCode.entry_rec hx hi (nat_mod.comp ha hd) hj (nat_mod.comp snd hd)) (const 2))
    (const (0,0,0))

private lemma prod_div {d e : ℕ} (x : Fin d × Fin e) :
    (finProdFinEquiv x).val / e = x.1.val :=
  congrArg (fun z : Fin d × Fin e => z.1.val) (finProdFinEquiv.symm_apply_apply x)

private lemma prod_mod {d e : ℕ} (x : Fin d × Fin e) :
    (finProdFinEquiv x).val % e = x.2.val :=
  congrArg (fun z : Fin d × Fin e => z.2.val) (finProdFinEquiv.symm_apply_apply x)

theorem encodes {x : MatrixCode} {T : Channel} (h : Encodes x T) :
    Encodes (code x) (channel T) := by
  rw [code, h.dims.1, h.dims.2, MatrixCode.pack_eq]
  refine ⟨fun i a j b => entry x i a j b, rfl, ?_⟩
  change ∀ (i : Fin T.input) (a : Fin (2 * T.output))
    (j : Fin T.input) (b : Fin (2 * T.output)), _
  intro i a j b
  obtain ⟨⟨f,u⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨g,v⟩,rfl⟩ := finProdFinEquiv.surjective b
  change (((tag (Fin 2) T.kraus).reindex (Equiv.refl _) finProdFinEquiv).reindexKraus
    finProdFinEquiv).map (Matrix.single i j 1) (finProdFinEquiv (f,u)) (finProdFinEquiv (g,v)) =
    ((entry x i (finProdFinEquiv (f,u)) j (finProdFinEquiv (g,v))).rat : ℂ)
  have hm := (tag (Fin 2) T.kraus).reindex_map (Equiv.refl _) finProdFinEquiv
    (Matrix.single i j 1)
  rw [Matrix.reindex_refl_refl] at hm
  rw [KrausChannel.reindexKraus_map, hm, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, tag, flagged_entry, entry, h.dims.2,
    prod_div, prod_div, prod_mod, prod_mod]
  simp only [Fin.val_inj]
  by_cases hf : f = g
  · rw [if_pos hf, if_pos hf, h.entry, Fraction.rat_over _ _ (by decide)]
    simp [fair, div_eq_mul_inv, mul_comm]
  · simp [hf, Fraction.rat]

end Mixed

/-- A computable Choi transformation increases every block minimum, and
its regularization, by one bit per channel use. -/
theorem mixed_transfer :
    ∃ (N : Channel → Channel) (g : MatrixCode → MatrixCode), Computable g ∧
      (∀ s T, Encodes s T → Encodes (g s) (N T)) ∧
      ∀ T, (N T).output = 2 * T.output ∧ (∀ n, (N T).h n = T.h n + 1) ∧
        (N T).hInf = T.hInf + 1 :=
  ⟨Mixed.channel, Mixed.code, Mixed.code_rec.to_comp, fun _ _ h => Mixed.encodes h,
    fun T => ⟨rfl, Mixed.block T, Mixed.limit T⟩⟩

end Noncomputability.Advances.Strong
end
end

/- Advances.Strong.Argument -/
section
/-! # Estimating the operational exponent would enumerate lower entropy cuts

Adjoin a maximally mixed qubit so the first grid point is strictly above
capacity. A successful prefix certifies the legality of the next query.
A single sufficiently fine grid works whenever the proposed lower bound
is strict. This avoids assuming any behavior off the promise.
-/
namespace Noncomputability.Advances.Strong
open Nonadditivity

theorem operational_reduction (tests : HardTests) (entropy : EntropyConstruction)
    (transfer : ∃ (M : Channel → Channel) (f : MatrixCode → MatrixCode), Computable f ∧
      (∀ s T, Encodes s T → Encodes (f s) (M T)) ∧ ∀ T,
        (M T).output = 2^(Nat.clog 2 T.output) ∧
        (∀ n, (M T).c n = (Nat.clog 2 T.output : ℝ) - T.h n) ∧
        (M T).C = (Nat.clog 2 T.output : ℝ) - T.hInf ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ (Nat.clog 2 T.output : ℝ) → ∀ n,
          overlap T R n / 2 ≤ block (M T) ((Nat.clog 2 T.output : ℝ) - R) n ∧
          block (M T) ((Nat.clog 2 T.output : ℝ) - R) n ≤ 3 * overlap T R n)
    (ε : ℝ) : ¬ EstimatesExponent ε := by
  intro est
  obtain ⟨k,hk⟩ := exists_nat_gt ε
  have est' : EstimatesExponent ((k:ℚ):ℝ) := by
    obtain ⟨p,hp,he⟩ := est
    refine ⟨p,hp,fun s T hs r e hr hl => ?_⟩
    obtain ⟨v,hv,err⟩ := he s T hs r e hr hl
    exact ⟨v,hv,err.trans (by simpa using hk.le)⟩
  obtain ⟨N,g,hg,ge,hN⟩ := mixed_transfer
  obtain ⟨M,f,hf,fe,hM⟩ := transfer
  apply no_nonnegative_lower tests entropy
  rintro T x ⟨s,hs,enc⟩ hx hx0
  let U := fun i => N (T i)
  let V := fun i => M (U i)
  let D := fun i => Nat.clog 2 (U i).output
  have e (i) : Encodes (g (s i)) (U i) := ge _ _ (enc i)
  have hm : Described V := ⟨_,hf.comp (hg.comp hs),fun i => fe _ _ (e i)⟩
  have hd : Computable D :=
    Sampling.clog_two_rec.to_comp.comp
      ((Computable.fst.comp (Computable.snd.comp (hg.comp hs))).of_eq fun i => (e i).dims.2)
  have hu (i) : (U i).hInf = (T i).hInf + 1 := (hN (T i)).2.2
  have hp (i) : 0 < (U i).hInf := by rw [hu]; exact add_pos_of_nonneg_of_pos (T i).hInf_nonneg one_pos
  have hc (i) : (V i).C = (D i : ℝ) - (U i).hInf := (hM (U i)).2.2.1
  have he (i) (R : ℝ) (hr : 0 ≤ R) (hlt : R < (U i).hInf) :
      HasExponent (V i) ((D i : ℝ) - R) (-Scalar.log2 (Lambda (U i) R)) := by
    have hq := ((V i).q_nonneg 0).trans ((V i).q_le_Q 0)
    have hl := hq.trans (classical_interval (V i)).1
    rw [hc] at hl
    exact hasExponent_of_bounds _ _ _ _ hr ((hM (U i)).2.2.2 R hr (hlt.le.trans (sub_nonneg.mp hl)))
  have hn : Named (fun i => x i + 1) := by simpa using hx.add (Named.const 1)
  exact (grid_search U V D _ hm hd hn (fun i => add_nonneg (hx0 i) one_pos.le)
    hp hc he k est').of_eq fun i => by rw [hu]; simp

end Noncomputability.Advances.Strong
end

/- Advances.Strong.Pauli -/
section
/-!
# Pauli error bases in the computational basis

On one qubit the label `(x,z)` acts by `X^x Z^z`. Tensoring and splitting
off the last binary digit gives the same ordering on basis vectors and
on both components of the label. The empty string acts as the identity.
-/

noncomputable section
namespace Noncomputability.Advances.Strong

open Nonadditivity Nonadditivity.Entropy Nonadditivity.NonadditiveEntropy
open scoped Matrix

private def bitMatrix (a : Bool × Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j =>
    if i = Bool.xor a.1 j then (if a.2 && j then -1 else 1) else 0

private theorem bit_unitary (a : Bool × Bool) :
    bitMatrix a ∈ unitary (Matrix Bool Bool ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j : 1
  obtain ⟨x, z⟩ := a
  cases x <;> cases z <;> cases i <;> cases j <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, bitMatrix, Bool.xor]

private def bitBasis : ErrorBasis Bool (Bool × Bool) where
  U a := ⟨bitMatrix a, bit_unitary a⟩
  index := Equiv.refl _
  orth := by
    rintro ⟨x, z⟩ ⟨u, v⟩
    cases x <;> cases z <;> cases u <;> cases v <;>
      simp [Matrix.trace, Matrix.mul_apply, bitMatrix, Bool.xor, one_add_one_eq_two]

private def emptyBasis : ErrorBasis (Fin 1) (Fin 1 × Fin 1) where
  U _ := 1
  index := Equiv.refl _
  orth a b := by simp [Subsingleton.elim a b]

/-- Transport an error basis by the same permutation on rows and columns. -/
private def transportBasis {d e G : Type} [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [DecidableEq G] (s : e ≃ d) (B : ErrorBasis d G) :
    ErrorBasis e (e × e) :=
  let f := (s.prodCongr s).trans B.index
  { U := fun a => ⟨(B.U (f a) : Matrix d d ℂ).submatrix s s, by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
        Unitary.coe_star_mul_self, Matrix.submatrix_one_equiv]⟩
    index := Equiv.refl _
    orth := by
      intro a b
      have tr (M : Matrix d d ℂ) : (M.submatrix s s).trace = M.trace :=
        s.sum_comp fun i => M i i
      change (((B.U (f a) : Matrix d d ℂ).submatrix s s)ᴴ *
        (B.U (f b) : Matrix d d ℂ).submatrix s s).trace = _
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, tr, B.orth,
        Fintype.card_congr s]
      simp only [Equiv.apply_eq_iff_eq] }

private def splitBit (q : ℕ) : Fin (2 ^ (q + 1)) ≃ Fin (2 ^ q) × Bool :=
  (finCongr (pow_succ 2 q)).trans
    (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv))

/-- The Pauli strings on `q` qubits, indexed by their shift and phase words. -/
def pauliBasis : (q : ℕ) → ErrorBasis (Fin (2 ^ q)) (Fin (2 ^ q) × Fin (2 ^ q))
  | 0 => emptyBasis
  | q + 1 => transportBasis (splitBit q) ((pauliBasis q).tensor bitBasis)

end Noncomputability.Advances.Strong
end
end

/- Advances.Strong.PauliTable -/
section
/-!
# Computing Pauli entries

One step reads the low bit of both labels and both matrix indices, then
divides each word by two. The low-bit factor is the entry of the one-qubit
shift followed in matrix multiplication order by the phase.
-/

namespace Noncomputability.Advances.Strong

def entryOne : Fraction := (1,0,0)
def entryZero : Fraction := (0,0,0)

noncomputable def entryVal (a : Fraction) : ℂ := a.rat

theorem entryVal_zero : entryVal entryZero = 0 := by simp [entryVal, entryZero, Fraction.rat]
theorem entryVal_one : entryVal entryOne = 1 := by simp [entryVal, entryOne, Fraction.rat]
theorem entryVal_times (x y : Fraction) : entryVal (x.times y) = entryVal x * entryVal y := by
  simp only [entryVal, Fraction.rat_times, Rat.cast_mul]
theorem entryVal_sum (n : ℕ) (f : ℕ → Fraction) :
    entryVal (Fraction.sum n f) = ∑ i : Fin n, entryVal (f i) := by
  simp only [entryVal, Fraction.rat_sum, Rat.cast_sum]

private def lowBit (n : ℕ) : Bool :=
  finTwoEquiv ⟨n % 2, Nat.mod_lt _ (by decide)⟩

private def pauliDigit (t : (Bool × Bool) × Bool × Bool) : Fraction :=
  if t.2.1 = Bool.xor t.1.1 t.2.2 then
    if t.1.2 && t.2.2 then (0,1,0) else entryOne
  else entryZero

private abbrev PauliState := Fraction × (ℕ × ℕ) × ℕ × ℕ

private def pauliStep (s : PauliState) : PauliState :=
  let (r, (z, w), a, b) := s
  (Fraction.times (pauliDigit ((lowBit z, lowBit w), lowBit a, lowBit b)) r,
    (z / 2, w / 2), a / 2, b / 2)

def pauliEntry (x z w a b : ℕ) : Fraction :=
  (pauliStep^[x] (entryOne, (z, w), a, b)).1

section
open Primrec

private theorem lowBit_rec : Primrec lowBit := by
  have h : Primrec (fun n : ℕ => (⟨n % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) :=
    fin_val_iff.mp (nat_mod.comp .id (const 2))
  exact (dom_finite finTwoEquiv).comp h

private theorem pauliStep_rec : Primrec pauliStep := by
  have z : Primrec (fun s : PauliState => s.2.1.1) := fst.comp (fst.comp snd)
  have w : Primrec (fun s : PauliState => s.2.1.2) := snd.comp (fst.comp snd)
  have a : Primrec (fun s : PauliState => s.2.2.1) := fst.comp (snd.comp snd)
  have b : Primrec (fun s : PauliState => s.2.2.2) := snd.comp (snd.comp snd)
  have bit := (dom_finite pauliDigit).comp
    (((lowBit_rec.comp z).pair (lowBit_rec.comp w)).pair
      ((lowBit_rec.comp a).pair (lowBit_rec.comp b)))
  exact (Fraction.times_rec.comp bit fst).pair
    (((nat_div.comp z (const 2)).pair (nat_div.comp w (const 2))).pair
      ((nat_div.comp a (const 2)).pair (nat_div.comp b (const 2))))

theorem pauliEntry_rec {α : Type} [Primcodable α] {x z w a b : α → ℕ}
    (hx : Primrec x) (hz : Primrec z) (hw : Primrec w) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun t => pauliEntry (x t) (z t) (w t) (a t) (b t) :=
  fst.comp (nat_iterate (h := fun _ => pauliStep) hx
    ((const entryOne).pair ((hz.pair hw).pair (ha.pair hb))) (pauliStep_rec.comp snd).to₂)

end

private theorem pauliDigit_val (t : (Bool × Bool) × Bool × Bool) :
    entryVal (pauliDigit t) =
      if t.2.1 = Bool.xor t.1.1 t.2.2 then
        (if t.1.2 && t.2.2 then -1 else 1) else 0 := by
  unfold pauliDigit
  split_ifs
  · simp [entryVal, Fraction.rat]
  · exact entryVal_one
  · exact entryVal_zero

private theorem pauli_index (x : ℕ) (z w : Fin (2 ^ x)) :
    (pauliBasis x).index (z, w) = (z, w) := by
  cases x <;> rfl

private theorem pauli_accumulator (x : ℕ) (z w a b : Fin (2 ^ x)) (r : Fraction) :
    entryVal (pauliStep^[x] (r, (z.val, w.val), a.val, b.val)).1 =
      ((pauliBasis x).U (z, w) : Matrix _ _ ℂ) a b * entryVal r := by
  induction x generalizing r with
  | zero =>
    change entryVal r = (1 : Matrix (Fin 1) (Fin 1) ℂ) a b * entryVal r
    rw [Matrix.one_apply, if_pos (@Subsingleton.elim (Fin 1) _ a b), one_mul]
  | succ x ih =>
    let s : Fin (2 ^ (x + 1)) ≃ Fin (2 ^ x) × Bool :=
      (finCongr (pow_succ 2 x)).trans
        (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv))
    let t := (((s z).2, (s w).2), (s a).2, (s b).2)
    rw [Function.iterate_succ_apply]
    change entryVal (pauliStep^[x] (Fraction.times (pauliDigit t) r,
        ((s z).1.val, (s w).1.val), (s a).1.val, (s b).1.val)).1 =
      ((pauliBasis x).U ((pauliBasis x).index ((s z).1, (s w).1)) : Matrix _ _ ℂ)
          (s a).1 (s b).1 *
        (if t.2.1 = Bool.xor t.1.1 t.2.2 then
          (if t.1.2 && t.2.2 then -1 else 1) else 0) * entryVal r
    rw [ih, entryVal_times, pauliDigit_val, pauli_index, mul_assoc]

theorem pauliEntry_val (x : ℕ) (z w a b : Fin (2 ^ x)) :
    entryVal (pauliEntry x z.val w.val a.val b.val) =
      ((pauliBasis x).U (z, w) : Matrix _ _ ℂ) a b := by
  unfold pauliEntry
  rw [pauli_accumulator, entryVal_one, mul_one]

end Noncomputability.Advances.Strong
end

/- Advances.Strong.Code -/
section
/-! # An exact real rational Choi description of the extension

Blocks with distinct control labels vanish. A diagonal block is a Pauli
conjugate of the old matrix unit output. The two sums stop at the old
output dimension because the rest of the padded matrix is zero.
-/

namespace Noncomputability.Advances.Strong

def conjugateEntry (x z w i j a b : ℕ) (c : MatrixCode) : Fraction :=
  Fraction.sum c.2.1 fun l =>
    Fraction.times (Fraction.sum c.2.1 fun k =>
      Fraction.times (pauliEntry x z w a k) (c.entry i k j l)) (pauliEntry x z w b l)

def labelledEntry (x d : ℕ) (c : MatrixCode) (i a j b : ℕ) : Fraction :=
  if i / d = j / d then
    conjugateEntry x (i / d / 2 ^ x) (i / d % 2 ^ x) (i % d) (j % d) a b c
  else entryZero

def code (c : MatrixCode) : MatrixCode :=
  let x := Nat.clog 2 c.2.1
  MatrixCode.pack ((2 ^ x * 2 ^ x) * c.1) (2 ^ x) (labelledEntry x c.1 c)

open Primrec
variable {α : Type} [Primcodable α]

theorem qubitDim_rec {x : α → ℕ} (hx : Primrec x) : Primrec fun z => 2 ^ (x z) := by
  have power : Primrec₂ (fun d n : ℕ => d ^ n) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact power.comp (const 2) hx

theorem conjugateEntry_rec {x z w i j a b : α → ℕ} {c : α → MatrixCode}
    (hx : Primrec x) (hz : Primrec z) (hw : Primrec w) (hi : Primrec i) (hj : Primrec j)
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun u => conjugateEntry (x u) (z u) (w u) (i u) (j u) (a u) (b u) (c u) := by
  have hd := fst.comp (snd.comp hc)
  unfold conjugateEntry
  refine Fraction.sum_rec hd (Primrec₂.mk ?_)
  refine Fraction.times_rec.comp ?_ (pauliEntry_rec (hx.comp fst) (hz.comp fst)
    (hw.comp fst) (hb.comp fst) snd)
  refine Fraction.sum_rec (hd.comp fst) (Primrec₂.mk ?_)
  have hu : Primrec (fun p : (α × ℕ) × ℕ => p.1.1) := fst.comp fst
  exact Fraction.times_rec.comp
    (pauliEntry_rec (hx.comp hu) (hz.comp hu) (hw.comp hu) (ha.comp hu) snd)
    (MatrixCode.entry_rec (hc.comp hu) (hi.comp hu) snd (hj.comp hu) (snd.comp fst))

theorem code_rec : Primrec code := by
  have hx : Primrec (fun c : MatrixCode => Nat.clog 2 c.2.1) :=
    Sampling.clog_two_rec.comp (fst.comp snd)
  have he := qubitDim_rec hx
  unfold code
  refine MatrixCode.pack_rec (nat_mul.comp (nat_mul.comp he he) fst) he ?_
  let P := (((MatrixCode × ℕ) × ℕ) × ℕ) × ℕ
  have hc : Primrec (fun p : P => p.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun p : P => p.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have hj : Primrec (fun p : P => p.1.2) := snd.comp fst
  have hd := fst.comp hc
  have hzi := nat_div.comp hi hd
  exact Primrec.ite (Primrec.eq.comp hzi (nat_div.comp hj hd))
    (conjugateEntry_rec (hx.comp hc) (nat_div.comp hzi (he.comp hc))
      (nat_mod.comp hzi (he.comp hc)) (nat_mod.comp hi hd)
      (nat_mod.comp hj hd) (snd.comp (fst.comp fst)) snd hc) (const entryZero)

end Noncomputability.Advances.Strong
end

/- Advances.Strong.Control -/
section
/-!
# Measured controls in parallel

Group the control labels of all uses into a single string. Measuring this
string selects the tensor product of the corresponding branch channels,
even for inputs entangled across the uses.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.RegularizedHolevo

namespace Noncomputability.Advances.Strong

/-- Separate the two coordinates of each pair in a chain of `j + 1` pairs. -/
def zipSplit (α β : Type) : (j : ℕ) →
    PositiveTensorIndex (α × β) j ≃ PositiveTensorIndex α j × PositiveTensorIndex β j
  | 0 => Equiv.refl _
  | j + 1 => ((zipSplit α β j).prodCongr (Equiv.refl (α × β))).trans
      (Equiv.prodProdProdComm (PositiveTensorIndex α j) (PositiveTensorIndex β j) α β)

variable {ζ ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]

/-- Tensor the channels selected by a fixed string of branch labels. -/
noncomputable def branchPower (T : ζ → KrausChannel ι ο κ) : (j : ℕ) →
    PositiveTensorIndex ζ j →
      KrausChannel (PositiveTensorIndex ι j) (PositiveTensorIndex ο j) (PositiveTensorIndex κ j)
  | 0 => T
  | j + 1 => fun z => (branchPower T j z.1).tensor (T z.2)

variable [Fintype ζ] [DecidableEq ζ]

private theorem controlled_entry (T : ζ → KrausChannel ι ο κ) (z w : ζ) (k : κ) (a : ο) (i : ι) :
    (controlled T).kraus (z, k) a (w, i) = if w = z then (T z).kraus k a i else 0 := by
  by_cases h : w = z <;> simp [controlled, Matrix.mul_apply, selector, h, mul_ite]

variable [DecidableEq ο]

private theorem control_power_entry (T : ζ → KrausChannel ι ο κ) (j : ℕ)
    (z w : PositiveTensorIndex ζ j) (k : PositiveTensorIndex κ j)
    (a : PositiveTensorIndex ο j) (i : PositiveTensorIndex ι j) :
    (positiveTensorPower (controlled T) j).kraus ((zipSplit ζ κ j).symm (z, k)) a
      ((zipSplit ζ ι j).symm (w, i)) =
        if w = z then (branchPower T j z).kraus k a i else 0 := by
  induction j with
  | zero => exact controlled_entry T z w k a i
  | succ j ih =>
    change (positiveTensorPower (controlled T) j).kraus ((zipSplit ζ κ j).symm (z.1, k.1))
      a.1 ((zipSplit ζ ι j).symm (w.1, i.1)) *
        (controlled T).kraus (z.2, k.2) a.2 (w.2, i.2) = _
    rw [ih, controlled_entry]
    by_cases h : w.1 = z.1
    · by_cases h' : w.2 = z.2
      · have he : w = z := Prod.ext h h'
        rw [if_pos h, if_pos h', if_pos he]
        rfl
      · have he : w ≠ z := fun e => h' (congrArg Prod.snd e)
        rw [if_neg h', mul_zero, if_neg he]
    · have he : w ≠ z := fun e => h (congrArg Prod.fst e)
      rw [if_neg h, zero_mul, if_neg he]

/-- Regrouping input and Kraus labels makes the two channels equal on the nose. -/
theorem control_power_split (T : ζ → KrausChannel ι ο κ) (j : ℕ) :
    (((positiveTensorPower (controlled T) j).reindex (zipSplit ζ ι j) (Equiv.refl _)).reindexKraus
      (zipSplit ζ κ j)) = controlled (branchPower T j) := by
  apply KrausChannel.ext
  apply funext
  rintro ⟨z, k⟩
  apply Matrix.ext
  rintro a ⟨w, i⟩
  exact (control_power_entry T j z w k a i).trans
    (controlled_entry (branchPower T j) z w k a i).symm

/-- Changes to the input and environment coordinates leave the whole output set fixed. -/
theorem outputs_input_reindex {μ η : Type} [Fintype μ] [DecidableEq μ] [Fintype η]
    (T : KrausChannel ι ο κ) (ei : ι ≃ μ) (ek : κ ≃ η) :
    ((T.reindex ei (Equiv.refl ο)).reindexKraus ek).outputs = T.outputs := by
  ext σ
  constructor
  · rintro ⟨ρ, rfl⟩
    refine ⟨ρ.reindex ei.symm, ?_⟩
    apply DensityMatrix.ext
    rw [output_matrix, output_matrix, reindexKraus_map]
    have h := T.reindex_map ei (Equiv.refl ο) (ρ.reindex ei.symm).matrix
    simpa [DensityMatrix.reindex, Matrix.reindex_apply] using h.symm
  · rintro ⟨ρ, rfl⟩
    refine ⟨ρ.reindex ei, ?_⟩
    apply DensityMatrix.ext
    rw [output_matrix, reindexKraus_map]
    exact T.reindex_map ei (Equiv.refl ο) ρ.matrix

end Noncomputability.Advances.Strong
end


