-- Prove2me | Definitions.hex_05.hex_e2.Def_QPCSigned
-- name    : QPCSigned
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:44:05.803609+00:00
-- url     : https://prove2.me/theorems/05e23d73-0875-5371-bdf0-eae0390eed0d
-- title:
--   Realizing the signed comparison by physical channels
-- statement:
--   A pair of channels with classical input realizes the signed expression through orthogonal flags. A positive comparison witness forces positivity at a spectral parameter, and a positive integral supplies a violation.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.SignedRelabel, Positivity.PencilFlag, Positivity.SignedForm, Positivity.SignedTest.

import Definitions.hex_5c.hex_4a.Def_QPCFlags
import Definitions.hex_ac.hex_8e.Def_QPCEncode
import Definitions.hex_12.hex_66.Def_QPCCurvature
import Definitions.hex_42.hex_9c.Def_QPCMemory
import Mathlib.LinearAlgebra.Matrix.Reindex

/- Positivity.SignedRelabel -/
section
/-!
# Memory dimensions for a signed comparison

Relabel the arbitrary finite memory of a witness by its cardinal. The
input index of each flagged physical channel is unchanged, so both sides
use the same relabeled ensemble.
-/

noncomputable section
namespace CapacityPositivity.Signed

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels Telescoping

private def changeKeep {L B : Type} [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B]
    (e : L ≃ B) : Relabel (keep L) (keep B) where
  input := e
  output := e
  env := Equiv.refl _
  eq k b i := by
    change (1 : Matrix L L ℂ) b i = (1 : Matrix B B ℂ) (e b) (e i)
    simp only [Matrix.one_apply,e.injective.eq_iff]

variable {d o f : ℕ} (hd : 0 < d) (ho : 0 < o)

private theorem forward {L : Type} [Fintype L] [DecidableEq L] {n : ℕ}
    (p : FlagLaw (Fin f)) (T : Fin f → Fin d → DensityMatrix (Fin o))
    (e : L ≃ Fin n) (s : Signals (Fin d × L)) :
    info ((FlagCode.physical hd ho p T).kraus.tensor (keep L)) s =
    info ((FlagCode.branches p T).tensor (keep (Fin n))) (move ((Equiv.refl _).prodCongr e) s) :=
  info_relabel ((FlagCode.labels hd ho p T).tensor (changeKeep e)) s

private theorem backward {n : ℕ} (p : FlagLaw (Fin f)) (T : Fin f → Fin d → DensityMatrix (Fin o))
    (s : Signals (Fin d × Fin n)) :
    info ((FlagCode.branches p T).tensor (keep (Fin n))) s =
    info ((FlagCode.physical hd ho p T).kraus.tensor (keep (Fin n)))
      (move ((Equiv.refl _).prodCongr (Equiv.refl _)) s) :=
  info_relabel ((FlagCode.labels hd ho p T).symm.tensor (changeKeep (Equiv.refl _))) s

private theorem advantage_eq (p : Pair) {L : Type} [Fintype L] [DecidableEq L]
    (s : Signals (Fin p.input × L)) :
    p.advantage s = info (p.left.tensor (keep L)) s - info (p.right.tensor (keep L)) s := rfl

variable (b : Batch) (S : Family b d o)

def flaggedMemory (z : Bool) (n : ℕ) :=
  (FlagCode.branches (law z b) (states ho b S)).tensor (keep (Fin n))

theorem witness_iff (k : ℕ) :
    (pair hd ho b S).Witness k ↔ ∃ n ≤ k, ∃ s : Signals (Fin d × Fin n),
      info (flaggedMemory ho b S false n) s < info (flaggedMemory ho b S true n) s := by
  constructor
  · rintro ⟨L,hl,dl,hk,s,hs⟩
    let e := Fintype.equivFin L
    have h (z : Bool) := forward hd ho (law z b) (states ho b S) e s
    rw [advantage_eq] at hs
    refine ⟨Fintype.card L,hk,move ((Equiv.refl _).prodCongr e) s,?_⟩
    exact (h false).symm.trans_lt ((sub_pos.mp hs).trans_eq (h true))
  · rintro ⟨n,hn,s,hs⟩
    have h (z : Bool) := backward hd ho (law z b) (states ho b S) s
    refine ⟨Fin n,inferInstance,inferInstance,by simpa using hn,
      move ((Equiv.refl _).prodCongr (Equiv.refl _)) s,?_⟩
    rw [advantage_eq]
    exact sub_pos.mpr ((h false).symm.trans_lt (hs.trans_eq (h true)))

end CapacityPositivity.Signed
end
end

/- Positivity.PencilFlag -/
section
/-!
# The matrix pencil under public flags

Solutions of the Sylvester equation transform by the same reindexing
as the input matrices. Scaling both endpoints leaves the solution
unchanged. A block diagonal family therefore contributes the weighted
sum of the branch forms, also when the receiver keeps a memory.
-/

noncomputable section
namespace CapacityPositivity.PencilFlag

open Nonadditivity Entropy Channels
open Noncomputability.Sharing
open Telescoping
open scoped Matrix ComplexOrder

variable {I J F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype F] [DecidableEq F]

def q (A B : Matrix I I ℂ) (ha : A.PosDef) (hb : B.PosDef) (s : ℝ) : ℝ :=
  LogIntegral.form ha.1.eigenvalues hb.1.eigenvalues (LogDifference.overlap ha.1 hb.1) s

theorem q_congr {A B C D : Matrix I I ℂ} {ha : A.PosDef} {hb : B.PosDef}
    {hc : C.PosDef} {hd : D.PosDef} (e : A = C) (f : B = D) (s : ℝ) :
    q A B ha hb s = q C D hc hd s := by
  subst C
  subst D
  rfl

theorem q_reindex (e : I ≃ J) (A B : Matrix I I ℂ) (ha : A.PosDef) (hb : B.PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    q (Matrix.reindex e e A) (Matrix.reindex e e B) (ha.submatrix e.symm.injective)
      (hb.submatrix e.symm.injective) s = q A B ha hb s := by
  let R := Matrix.reindexAlgEquiv ℝ ℂ e
  obtain ⟨X,hX,_⟩ := Pencil.existsUnique A B ha hb s hs (A - B)
  have hr : (1-s) • (R A * R X) + s • (R X * R B) = R A - R B := by
    rw [← map_mul, ← map_mul, ← map_smul, ← map_smul, ← map_add, hX, map_sub]
  refine (Pencil.pencil (R A) (R B) (ha.submatrix e.symm.injective)
    (hb.submatrix e.symm.injective) s hs (R X) hr).symm.trans ?_
  refine Eq.trans ?_ (Pencil.pencil A B ha hb s hs X hX)
  rw [← map_sub, ← map_mul]
  exact congrArg Complex.re (Equiv.sum_comp e.symm (fun i => ((A - B) * X) i i))

theorem q_smul (c : ℝ) (hc : 0 < c) (A B : Matrix I I ℂ) (ha : A.PosDef)
    (hb : B.PosDef) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    q (c • A) (c • B) (ha.smul hc) (hb.smul hc) s = c * q A B ha hb s := by
  obtain ⟨X,hX,_⟩ := Pencil.existsUnique A B ha hb s hs (A - B)
  have hr : (1-s) • ((c • A) * X) + s • (X * (c • B)) = c • A - c • B := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm (1-s) c, smul_comm s c,
      ← smul_add, hX, smul_sub]
  refine (Pencil.pencil _ _ (ha.smul hc) (hb.smul hc) s hs X hr).symm.trans ?_
  rw [← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  exact congrArg (c * ·) (Pencil.pencil A B ha hb s hs X hX)

omit [DecidableEq I] in
theorem direct_pd (X : F → Matrix I I ℂ) (hx : ∀ f, (X f).PosDef) :
    (Matrix.blockDiagonal X).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun f => (hx f).1.eq)
  · intro v hv
    let u (f : F) (i : I) := v (i,f)
    have he : star v ⬝ᵥ (Matrix.blockDiagonal X *ᵥ v) =
        ∑ f, star (u f) ⬝ᵥ (X f *ᵥ u f) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.blockDiagonal_apply',
        ite_mul, u]
      rw [Finset.sum_comm]
    rw [he]
    have hn : ∃ f, u f ≠ 0 := by
      by_contra! h
      exact hv (funext fun p => congrFun (h p.2) p.1)
    obtain ⟨f,hf⟩ := hn
    exact Finset.sum_pos' (fun g _ => (hx g).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨f, Finset.mem_univ _, (hx f).dotProduct_mulVec_pos hf⟩

theorem q_direct (X Y : F → Matrix I I ℂ) (hx : ∀ f, (X f).PosDef)
    (hy : ∀ f, (Y f).PosDef) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    q (Matrix.blockDiagonal X) (Matrix.blockDiagonal Y) (direct_pd X hx) (direct_pd Y hy) s =
      ∑ f, q (X f) (Y f) (hx f) (hy f) s := by
  choose Z hz using fun f =>
    (Pencil.existsUnique (X f) (Y f) (hx f) (hy f) s hs (X f - Y f)).exists
  have he : (1-s) • (Matrix.blockDiagonal X * Matrix.blockDiagonal Z) +
      s • (Matrix.blockDiagonal Z * Matrix.blockDiagonal Y) =
      Matrix.blockDiagonal X - Matrix.blockDiagonal Y := by
    simp only [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_smul,
      ← Matrix.blockDiagonal_add, ← Matrix.blockDiagonal_sub]
    exact congrArg Matrix.blockDiagonal (funext hz)
  refine (Pencil.pencil _ _ (direct_pd X hx) (direct_pd Y hy) s hs _ he).symm.trans ?_
  rw [← Matrix.blockDiagonal_sub, ← Matrix.blockDiagonal_mul,
    Matrix.trace_blockDiagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun f _ => Pencil.pencil _ _ (hx f) (hy f) s hs (Z f) (hz f)

/-- The last index stores the public flag. -/
def blockDiagonal (w : F → ℝ) (X : F → Matrix I I ℂ) : Matrix (I × F) (I × F) ℂ :=
  Matrix.blockDiagonal (fun f => w f • X f)

omit [DecidableEq I] in
theorem blockDiagonal_pd (w : F → ℝ) (X : F → Matrix I I ℂ) (hw : ∀ f, 0 < w f)
    (hx : ∀ f, (X f).PosDef) : (blockDiagonal w X).PosDef :=
  direct_pd _ fun f => (hx f).smul (hw f)

theorem q_blockDiagonal (w : F → ℝ) (X Y : F → Matrix I I ℂ) (hw : ∀ f, 0 < w f)
    (hx : ∀ f, (X f).PosDef) (hy : ∀ f, (Y f).PosDef) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    q (blockDiagonal w X) (blockDiagonal w Y) (blockDiagonal_pd w X hw hx)
        (blockDiagonal_pd w Y hw hy) s =
      ∑ f, w f * q (X f) (Y f) (hx f) (hy f) s := by
  refine (q_direct (fun f => w f • X f) (fun f => w f • Y f)
    (fun f => (hx f).smul (hw f)) (fun f => (hy f).smul (hw f)) s hs).trans ?_
  exact Finset.sum_congr rfl fun f _ => q_smul _ (hw f) _ _ (hx f) (hy f) s hs

section Flags

variable {O K L : Type} [Fintype O] [DecidableEq O] [Fintype K] [Fintype L] [DecidableEq L]

def moveFlag (F O L : Type) : (O × L) × F ≃ (F × O) × L where
  toFun p := ((p.2,p.1.1),p.1.2)
  invFun p := ((p.1.2,p.2),p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem flagged_output (p : FlagLaw F) (T : F → KrausChannel I O K) (ρ : DensityMatrix (I × L)) :
    (((flagged p T).tensor (keep L)).output ρ).matrix =
      Matrix.reindex (moveFlag F O L) (moveFlag F O L)
        (blockDiagonal p.weight (fun f => (((T f).tensor (keep L)).output ρ).matrix)) := by
  ext ⟨⟨f,b⟩,l⟩ ⟨⟨g,c⟩,u⟩ : 1
  change ((flagged p T).tensor (keep L)).map ρ.matrix ((f,b),l) ((g,c),u) =
    (blockDiagonal p.weight (fun t => ((T t).tensor (keep L)).map ρ.matrix)) ((b,l),f) ((c,u),g)
  rw [Split.map_entry, flagged_entry, blockDiagonal, Matrix.blockDiagonal_apply',
    Matrix.smul_apply, Complex.real_smul, Split.map_entry]

theorem flagged_pd (p : FlagLaw F) (T : F → KrausChannel I O K) (hp : ∀ f, 0 < p.weight f)
    (ρ : DensityMatrix (I × L)) (hρ : ∀ f, (((T f).tensor (keep L)).output ρ).matrix.PosDef) :
    (((flagged p T).tensor (keep L)).output ρ).matrix.PosDef := by
  rw [flagged_output]
  exact (blockDiagonal_pd _ _ hp hρ).submatrix (moveFlag F O L).symm.injective

/-- The public flag averages the pencil pointwise for arbitrary memory states. -/
theorem q_flagged (p : FlagLaw F) (T : F → KrausChannel I O K) (hp : ∀ f, 0 < p.weight f)
    (ρ σ : DensityMatrix (I × L))
    (hρ : ∀ f, (((T f).tensor (keep L)).output ρ).matrix.PosDef)
    (hσ : ∀ f, (((T f).tensor (keep L)).output σ).matrix.PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    q _ _ (flagged_pd p T hp ρ hρ) (flagged_pd p T hp σ hσ) s =
      ∑ f, p.weight f * q _ _ (hρ f) (hσ f) s := by
  have h := q_reindex (moveFlag F O L) _ _ (blockDiagonal_pd _ _ hp hρ)
    (blockDiagonal_pd _ _ hp hσ) s hs
  refine Eq.trans ?_ (h.trans (q_blockDiagonal _ _ _ hp hρ hσ s hs))
  exact q_congr (flagged_output p T ρ) (flagged_output p T σ) s

end Flags
end CapacityPositivity.PencilFlag
end
end

/- Positivity.SignedForm -/
section
/-!
# The signed pencil of a finite batch

Only one memory block of each endpoint must be positive definite. Every
branch then has full-rank outputs, so the same flag decomposition applies
even at a singular input.
-/

noncomputable section
namespace CapacityPositivity.Signed

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels Telescoping
open scoped ComplexOrder

variable {d o n : ℕ}

variable (ho : 0 < o) (b : Batch) (S : Family b d o)

private theorem all_outputs (hS : Positive b S) (ρ : DensityMatrix (Fin d × Fin n))
    (hρ : ∃ i, (Preparation.block ρ i).PosDef) :
    ∀ u, (((Preparation.channel (states ho b S u)).tensor (keep (Fin n))).output ρ).matrix.PosDef := by
  obtain ⟨i,hi⟩ := hρ
  exact fun u => Preparation.output_pd _ ρ i (states_pd ho b S hS u i) hi

theorem output_pd (hS : Positive b S) (z : Bool) (ρ : DensityMatrix (Fin d × Fin n))
    (hρ : ∃ i, (Preparation.block ρ i).PosDef) :
    ((flaggedMemory ho b S z n).output ρ).matrix.PosDef :=
  PencilFlag.flagged_pd (law z b) (fun u => Preparation.channel (states ho b S u))
    (law_pos z b) ρ (all_outputs ho b S hS ρ hρ)

theorem faithful (hd : 0 < d) (hS : Positive b S) (z : Bool) (n : ℕ) :
    SlopeTest.Faithful (flaggedMemory ho b S z n) :=
  fun ρ hρ => output_pd ho b S hS z ρ ⟨⟨0,hd⟩, Preparation.block_pd ρ hρ _⟩

theorem branch_sum (hS : Positive b S) (z : Bool) (ρ σ : DensityMatrix (Fin d × Fin n))
    (hρ : ∃ i, (Preparation.block ρ i).PosDef) (hσ : ∃ i, (Preparation.block σ i).PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    PencilIntegral.Q ((flaggedMemory ho b S z n).output ρ) ((flaggedMemory ho b S z n).output σ) s =
      ∑ u, (law z b).weight u * component (states ho b S u) ρ σ s :=
  PencilFlag.q_flagged (law z b) (fun u => Preparation.channel (states ho b S u))
    (law_pos z b) ρ σ (all_outputs ho b S hS ρ hρ) (all_outputs ho b S hS σ hσ) s hs

theorem value_eq (hS : Positive b S) (ρ σ : DensityMatrix (Fin d × Fin n))
    (hρ : ∃ i, (Preparation.block ρ i).PosDef) (hσ : ∃ i, (Preparation.block σ i).PosDef)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    PencilIntegral.Q ((flaggedMemory ho b S true n).output ρ)
      ((flaggedMemory ho b S true n).output σ) s -
    PencilIntegral.Q ((flaggedMemory ho b S false n).output ρ)
      ((flaggedMemory ho b S false n).output σ) s = value ho b S ρ σ s / (total b).val := by
  rw [branch_sum ho b S hS true ρ σ hρ hσ s hs, branch_sum ho b S hS false ρ σ hρ hσ s hs,
    signed_sum]
  rfl

end CapacityPositivity.Signed
end
end

/- Positivity.SignedTest -/
section
/-!
# Signed batches and memory-bounded information witnesses

The channel pair preserves the dimension bound in both directions.
A violating ensemble gives a positive value at an interior parameter.
Conversely a positive integral lower bound suffices, including for
endpoints which have only one full-rank memory block each.
-/

noncomputable section
namespace CapacityPositivity.Signed

open Nonadditivity Entropy
open scoped ComplexOrder

variable {d o : ℕ} (hd : 0 < d) (ho : 0 < o) (b : Batch) (S : Family b d o)
    (hS : Positive b S)

include hS

theorem point_of_witness {k : ℕ} (h : (pair hd ho b S).Witness k) :
    ∃ n ≤ k, ∃ ρ σ : DensityMatrix (Fin d × Fin n), ρ.matrix.PosDef ∧ σ.matrix.PosDef ∧
      ∃ s ∈ Set.Ioo (0:ℝ) 1, 0 < value ho b S ρ σ s := by
  obtain ⟨n,hn,e,he⟩ := (witness_iff hd ho b S k).mp h
  obtain ⟨ρ,σ,s,hρ,hσ,hs,hpos⟩ := PencilIntegral.positive_point _ _
    (faithful ho b S hd hS true n) (faithful ho b S hd hS false n) e he
  refine ⟨n,hn,ρ,σ,hρ,hσ,s,hs,?_⟩
  have hp := sub_pos.mpr hpos
  rw [value_eq ho b S hS ρ σ ⟨⟨0,hd⟩,Preparation.block_pd ρ hρ _⟩
    ⟨⟨0,hd⟩,Preparation.block_pd σ hσ _⟩ s ⟨hs.1.le,hs.2.le⟩,
    lt_div_iff₀ (total_pos b),zero_mul] at hp
  exact hp

variable {n : ℕ} (ρ σ : DensityMatrix (Fin d × Fin n))
    (hρ : ∃ i, (Preparation.block ρ i).PosDef) (hσ : ∃ i, (Preparation.block σ i).PosDef)
    (g : ℝ → ℝ) (hc : ContinuousOn g (Set.Icc 0 1)) (hg : 0 < ∫ s in (0:ℝ)..1, g s)
    (h : ∀ s ∈ Set.Ioo (0:ℝ) 1, g s ≤ value ho b S ρ σ s)

include hρ hσ hc hg h

theorem witness_of_lower : (pair hd ho b S).Witness n := by
  refine (witness_iff hd ho b S n).mpr ⟨n,le_rfl,?_⟩
  refine PencilIntegral.witness_of_lower _ _ ρ σ
    (output_pd ho b S hS true ρ hρ) (output_pd ho b S hS true σ hσ)
    (output_pd ho b S hS false ρ hρ) (output_pd ho b S hS false σ hσ)
    (fun s => g s / (total b).val) (hc.div_const _) ?_ ?_
  · rw [intervalIntegral.integral_div]
    exact div_pos hg (total_pos b)
  · intro s hs
    rw [value_eq ho b S hS ρ σ hρ hσ s ⟨hs.1.le,hs.2.le⟩]
    exact div_le_div_of_nonneg_right (h s hs) (total_pos b).le

theorem violated_of_lower : (pair hd ho b S).Violated :=
  ⟨n,witness_of_lower hd ho b S hS ρ σ hρ hσ g hc hg h⟩

end CapacityPositivity.Signed
end
end


