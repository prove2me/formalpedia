-- Prove2me | Definitions.hex_4a.hex_93.Def_NCEntropy14
-- name    : NCEntropy14
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:37:12.795387+00:00
-- url     : https://prove2.me/theorems/4a93a4d7-97f5-5366-a63d-28682a881752
-- title:
--   Simultaneous smoothing of three marginals
-- statement:
--   Projecting many copies of a tripartite pure vector onto typical spectral subspaces controls the ranks and operator norms of its marginals. A bound on the joint success probability keeps the normalized vector close to the original. The construction returns to the original tensor coordinates before applying the product channels.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.BasisCut, Noncomputability.ReducedLink, Noncomputability.ControlFrame, Noncomputability.PhaseRows.

import Definitions.hex_b7.hex_0e.Def_NCEntropy13
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/- Noncomputability.BasisCut -/
section
/-!
# Passing from an input basis to every output branch

Only the retained Pauli labels have to be checked. The dimension of
the proposed factor ensures that they exhaust its matrix algebra.
-/
namespace Noncomputability.Control
open Nonadditivity Channels FlagEntropy Entropy Sharing RealPauli Survival Finset
open scoped Matrix

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

theorem rotated_mass {r n : ℕ} {D E : Type} [Fintype D] [Fintype E]
    (ψ : D × E → Past r n → ℂ) (unit : ∑ f, ∑ t, Complex.normSq (ψ f t) = 1)
    (a : Fin n → Bool) : ∑ t, weight (rotated ψ a) t = 1 := by
  have h : ∑ t, law (weight (rotated ψ a)) Prod.snd t = 1 := by
    rw [rotated_law, born_total, unit]
  unfold law at h
  rw [sum_comm] at h
  simpa using h

theorem basis_realized {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1)
    (U V : Mask.Dual d → unitary (Register b 1))
    (hU : Mask.ActsBySigns d e U) (hV : Mask.ActsBySigns d e V)
    (v : Mask.PairRows b 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1)
    {T I J : Type} [Fintype T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : Word b → T → ℂ) (unit : ∑ t, weight x t = 1) (s : T ≃ I × J)
    (basis : BasisCut d e v x s) :
    Realized d e U V (toState (pureState v hv)) x s := by
  obtain ⟨S,size,p,M,hM,inside,link⟩ := basis
  have hu : ∑ z : (I × J) × Word b, Complex.normSq (x z.2 (s.symm z.1)) = 1 := by
    rw [Fintype.sum_prod_type]
    exact (s.symm.sum_comp (weight x)).trans unit
  apply test_realized d e U V hU hV
  exact ⟨S,size,p,M,hM,hu,factor_span d e S M hM size inside,input_factor v hv x s hu M hM link⟩

end Noncomputability.Control
end

/- Noncomputability.ReducedLink -/
section
/-! # Transporting the input marginal through the amplitude map -/

namespace Noncomputability.Control
open Nonadditivity Channels FlagEntropy Sharing RealPauli Survival
open scoped Matrix

/-- The Gram matrix of the transformed amplitudes is the conjugated marginal.
This identity uses only the amplitude formula, with no isometry condition on M. -/
theorem reduced_link {b : ℕ} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq I] [DecidableEq J]
    (v : Mask.PairRows b 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1)
    (x : Word b → T → ℂ) (unit : ∑ t, weight x t = 1) (s : T ≃ I × J)
    (M : Matrix (I × J) (Rows b 1) ℂ)
    (link : ∀ (y : I × J) (z : Word b),
      x z (s.symm y) = ∑ a, M y a * v (a, (rowWord b).symm z)) :
    (reduced x unit s).matrix = M * (toState (pureState v hv)).marginalA.matrix * Mᴴ := by
  let V : Matrix (Rows b 1) (Word b) ℂ := fun a z => v (a, (rowWord b).symm z)
  let X : Matrix (I × J) (Word b) ℂ := fun y z => x z (s.symm y)
  have hX : X = M * V := Matrix.ext link
  have marginal : (toState (pureState v hv)).marginalA.matrix = V * Vᴴ := by
    ext a c : 1
    exact ((rowWord b).symm.sum_comp (fun z => v (a,z) * star (v (c,z)))).symm
  change X * Xᴴ = _
  rw [hX, marginal, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

end Noncomputability.Control
end

/- Noncomputability.ControlFrame -/
section
/-! # The measured law in the coordinates of the control twirl -/
namespace Noncomputability.Control
open Nonadditivity Channels FlagEntropy Graph Sharing RealPauli Finset
open scoped Matrix

set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {b n : ℕ} (s : Fin 3 → Bool)
local notation "M" => controlFrame b n s
local notation "R" => PortRest b n
local notation "T" => Past (b+b) n

theorem control_columns : (M)ᴴ * M = 1 :=
  reorder_isometry _ (frame_columns _) (Equiv.prodComm R T)

theorem control_rows : M * (M)ᴴ = 1 := by
  let p := (Equiv.prodComm R T).symm
  have eq : M * (M)ᴴ =
      (portFrame b (fun _ : Fin n => s) * (portFrame b (fun _ : Fin n => s))ᴴ).submatrix p p := rfl
  rw [eq, frame_rows, Matrix.submatrix_one_equiv]

theorem control_width (b n : ℕ) :
    Fintype.card (Past (b+b) n) =
      2^Mask.width (Mask.portWidths (widths b) n) (controlsSites n univ) := by
  rw [controlsSites_width, card_univ, Fintype.card_fin]
  have words : Fintype.card (BlockWord (b+b) n) = 2^((b+b)*n) := by
    simp only [BlockWord,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_mul]
  have card := Fintype.card_congr (xyzSplit (b+b) n)
  rw [Fintype.card_prod, Fintype.card_prod, words, ← pow_add, ← pow_add,
    show (b+b)*n + ((b+b)*n + (b+b)*n) = (b+b)*n*3 by omega] at card
  exact card

theorem control_paulis (L : Fin 5 → RandomPair.Change (Graph.V b))
    (w : Fin 56 → RandomPair.Change (Graph.V b)) :
    PauliFactor (Mask.portWidths (widths b) n) (Mask.flatEquiv (widths b) (physical L w) n)
      (controlsSites n univ) M := by
  apply factor_span _ _ _ M (control_columns s) (control_width b n)
  intro l inside
  let c : Fin n → Ctrl b := fun j k => l (j,.inl (.inl k))
  let a := fun _ : Fin n => s
  obtain ⟨move,phase,rule⟩ := all_move a c
  obtain ⟨α,action⟩ := frame_action L w l c 0 (controlsSites_shear L w _ l inside) a
  refine row_operator (portFrame b a) (frame_rows _) (Equiv.prodComm R T)
    (portPauli L w l) move (fun i => α * sign (phase i)) ?_
  intro t u
  have hit := action t _ (rule t).1 u
  rw [(rule t).2] at hit
  exact hit

theorem control_probability (v : Mask.PairRows (Graph.total b*n) 1 → ℂ)
    (hv : ∑ y, Complex.normSq (v y) = 1) (i : T) :
    let ρ := toState (pureState v hv)
    QIT.partialTraceB (M * ρ.marginalA.matrix * (M)ᴴ) i i =
      (born (portInput (fun _ => s 0) (fun _ => s 2) v) (fun _ => s 1) i : ℂ) := by
  intro ρ
  let x := fun _ : Fin n => s 0
  let a := fun _ : Fin n => s 1
  let z := fun _ : Fin n => s 2
  have hs : settings x z a = fun _ => s := by
    funext j k
    fin_cases k <;> rfl
  let q := rotated (portInput x z v) a
  have unit := rotated_mass _ (portInput_unit x z v hv) a
  have link (y : T × R) (u : Word (Graph.total b*n)) :
      q u (y.2,y.1) = ∑ t, M y t * v (t,(rowWord _).symm u) := by
    have h := portInput_link x z v a (y.2,y.1) u
    rw [hs] at h
    exact h
  have mat := reduced_link v hv q unit (Equiv.prodComm R T) M link
  change QIT.partialTraceB (M * (toState (pureState v hv)).marginalA.matrix * (M)ᴴ) i i = _
  rw [← mat, QIT.partialTraceB]
  simp only [reduced_matrix, Equiv.prodComm_symm, Equiv.prodComm_apply, Complex.star_def,
    Complex.mul_conj, ← Complex.ofReal_sum]
  rw [sum_comm, born, Fintype.sum_prod_type]
  rfl

end Noncomputability.Control
end

/- Noncomputability.PhaseRows -/
section
/-! # The diagonal control Paulis distinguish the measured rows -/

namespace Noncomputability.Control
open Graph RealPauli Survival Finset
open scoped Matrix
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {b n : ℕ}

/-- The physical action is diagonal in the specified bases. Its scalar
depends on the three readouts alone, independently of the helper and payload. -/
theorem phase_rows (L : Fin 5 → RandomPair.Change (V b))
    (w : Fin 56 → RandomPair.Change (V b)) (s : Fin 3 → Bool) (z : Fin n → Fin 3 → V b) :
    ∃ α : ℂ, ∀ (i : Past (b+b) n) (j : PortRest b n) (y : PortWord b n),
      (controlFrame b n s * portPauli L w (phases s z)) (i,j) y =
        α * sign (phaseAt z i) * controlFrame b n s (i,j) y := by
  have inside : Mask.support (Mask.portWidths (widths b) n) (phases s z) ⊆
      controlsSites n univ := by
    rintro ⟨t,(k|u)⟩ hk
    · rcases k with k|v
      · simp [controlsSites]
      · exact ((mem_filter.mp hk).2 rfl).elim
    · exact ((mem_filter.mp hk).2 rfl).elim
  let c : Fin n → Ctrl b := fun j k => if s k then (0,z j k) else (z j k,0)
  obtain ⟨α, action⟩ := frame_action L w (phases s z) c 0
    (controlsSites_shear L w univ _ inside) (fun _ => s)
  refine ⟨α, ?_⟩
  intro i j y
  have fixed : Sends (fun _ => s) c 0 (j,i) (j,i) := by
    refine ⟨?_, ?_, rfl⟩
    · intro t k
      cases h : s k <;> simp [c, h]
    · intro t
      change j.1 t = j.1 t + 0
      rw [add_zero]
  have phase : exponent (fun _ => s) c 0 (j,i) = phaseAt z i := by
    have zero (x : V b) : dot 0 x = 0 := by simp [dot]
    simp only [exponent, phaseAt, Pi.zero_apply, Prod.snd_zero, zero, sum_const_zero, add_zero]
    refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_
    have test : (if s k then (c t k).2 else (c t k).1) = z t k := by
      by_cases h : s k = true <;> simp [c, h]
    rw [test]
    rfl
  have hit := action (j,i) (j,i) fixed y
  rw [phase] at hit
  exact hit

/-- Probe each control word separately. Nondegeneracy of the binary dot
product recovers all three words, hence the whole record. -/
theorem phase_separates (i l : Past (b+b) n) (h : i ≠ l) :
    ∃ z : Fin n → Fin 3 → V b, phaseAt z i ≠ phaseAt z l := by
  by_contra! same
  apply h
  suffices (0,i) = ((0 : PortRest b n),l) from (Prod.mk.inj this).2
  apply (fields b n).injective
  refine Prod.ext rfl ?_
  funext ⟨j,k⟩
  apply Graph.dot_ext
  intro v
  let z : Fin n → Fin 3 → V b := fun t u => if t = j then if u = k then v else 0 else 0
  have probe (x : Past (b+b) n) :
      phaseAt z x = dot ((fields b n (0,x)).2 (j,k)) v := by
    rw [phaseAt, sum_eq_single_of_mem j (mem_univ _)]
    · rw [sum_eq_single_of_mem k (mem_univ _)]
      · simp only [z, if_true]
        exact dot_symm _ _
      · intro u _ hu
        simp [z,hu,dot]
    · intro t _ ht
      simp [z,ht,dot]
  exact (probe i).symm.trans ((same z).trans (probe l))

end Noncomputability.Control
end

/- Noncomputability.PhaseEntry -/
section
/-! # Conjugating by a common phase and a sign on each block -/
namespace Noncomputability.Control
open RealPauli
open scoped Matrix

theorem phase_entry {A I J : Type} [Fintype A] [DecidableEq A] [DecidableEq I] [DecidableEq J]
    (M : Matrix (I × J) A ℂ) (hM : M * Mᴴ = 1) (P : Matrix A A ℂ) (unit : P * Pᴴ = 1)
    (α : ℂ) (f : I → ZMod 2)
    (act : ∀ i j y, (M * P) (i,j) y = α * sign (f i) * M (i,j) y)
    (X : Matrix A A ℂ) (i l : I) (j k : J) :
    (M * (P * X * Pᴴ) * Mᴴ) (i,j) (l,k) =
      (if f i = f l then 1 else -1) * (M * X * Mᴴ) (i,j) (l,k) := by
  have entry (Y : Matrix A A ℂ) (u : I) (v : J) :
      (M * (P * Y * Pᴴ) * Mᴴ) (i,j) (u,v) =
        (α * star α) * (sign (f i) * sign (f u)) * (M * Y * Mᴴ) (i,j) (u,v) := by
    have regroup : M * (P * Y * Pᴴ) * Mᴴ = (M * P) * Y * (M * P)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [regroup, Matrix.mul_apply, Matrix.mul_apply (M := M * Y)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply (M := M), Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, act, star_mul, star_mul, sign_star,
      Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [act]
    ac_rfl
  have phase : α * star α = 1 := by
    have h := entry 1 i j
    simpa only [Matrix.mul_one, unit, hM, Matrix.one_apply_eq, sign_mul_self, mul_one] using h.symm
  have signs (s t : ZMod 2) : sign s * sign t = if s = t then 1 else -1 := by
    have cases₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases₂ s with rfl | rfl <;> rcases cases₂ t with rfl | rfl <;> simp
  rw [entry, phase, one_mul, signs]

end Noncomputability.Control
end

/- Noncomputability.MoveAction -/
section
/-! # Displacements specified by the commutation characters of Pauli labels -/

namespace Noncomputability.Mask
open RealPauli Survival
open scoped Matrix

/-- Commuting a Pauli past a second Pauli produces the product of their
two multiplication signs. Conjugation cancels the remaining unitary. -/
private theorem pauli_conjugate {b m : ℕ} (x y : Survival.Label b m) :
    W x * W y * (W x)ᴴ = sign (cross y x + cross x y) • W y := by
  have commute : W x * W y = sign (cross y x + cross x y) • (W y * W x) := by
    rw [W_mul, W_mul, add_comm y x, smul_smul, sign_add,
      mul_comm (sign (cross y x)) (sign (cross x y)), mul_assoc, sign_mul_self, mul_one]
  have unit : W x * (W x)ᴴ = 1 := (W_unitary x).2
  rw [commute, Matrix.smul_mul, Matrix.mul_assoc, unit, Matrix.mul_one]

/-- The two conjugations agree on the Pauli basis, hence on arbitrary
matrices including the off-diagonal blocks of a joint state. -/
theorem move_action {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b m) (U : Dual d → unitary (Register b m))
    (hU : ActsBySigns d e U) (x : Mask.Label d) (X : Register b m) :
    (U (character d e x)).val * X * (U (character d e x)).valᴴ =
      W (e x) * X * (W (e x))ᴴ := by
  have span : X ∈ Submodule.span ℂ (Set.range (fun y => W (e y))) := by
    rw [(pauli_basis d e).span]
    exact Submodule.mem_top
  induction span using Submodule.span_induction with
  | mem X h =>
    obtain ⟨y, rfl⟩ := h
    rw [forward_sign d e U hU, pauli_conjugate]
    rfl
  | zero => simp
  | add X Y _ _ hX hY => simp only [Matrix.mul_add, Matrix.add_mul, hX, hY]
  | smul c X _ hX => simp only [Matrix.mul_smul, Matrix.smul_mul, hX]

end Noncomputability.Mask
end

/- Noncomputability.Dephase -/
section
/-! # Dephasing by a subgroup of a projective unitary action -/
namespace Noncomputability.Masks
open Nonadditivity Entropy EntropyTwirl Channels Collision Finset
open scoped Classical Matrix

/-- The diagonal blocks are fixed pointwise. For each off-diagonal block,
translating the uniform average by its sign-reversing element negates it. -/
theorem dephase {G A I J : Type} [AddCommGroup G] [Fintype G] [Fintype A]
    [DecidableEq A] [DecidableEq I] (U : G → unitary (Matrix A A ℂ))
    (mul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y).val * (U z).val = c • (U (y+z)).val)
    (H : AddSubgroup G) (ρ : DensityMatrix A) (M : Matrix (I × J) A ℂ)
    (fixed : ∀ g ∈ H, ∀ i j k, (M * ((U g).val * ρ.matrix * (U g).valᴴ) * Mᴴ) (i,j) (i,k) =
      (M * ρ.matrix * Mᴴ) (i,j) (i,k))
    (kill : ∀ i l, i ≠ l → ∃ g ∈ H, ∀ (X : Matrix A A ℂ) (j k : J),
      (M * ((U g).val * X * (U g).valᴴ) * Mᴴ) (i,j) (l,k) = -(M * X * Mᴴ) (i,j) (l,k))
    (i l : I) (j k : J) :
    (M * (twirl (fun g : H => U g) ρ).matrix * Mᴴ) (i,j) (l,k) =
      if i = l then (M * ρ.matrix * Mᴴ) (i,j) (l,k) else 0 := by
  have avg : (twirl (fun g : H => U g) ρ).matrix =
      (Fintype.card H : ℂ)⁻¹ • ∑ g : H, translate U g.val ρ.matrix := by
    change (KrausChannel.uniformUnitary (fun g : H => U g)).map ρ.matrix = _
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, translate, smul_sum]
  let f (g : H) := (M * translate U g.val ρ.matrix * Mᴴ) (i,j) (l,k)
  rw [avg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  change (Fintype.card H : ℂ)⁻¹ * (∑ g : H, f g) = _
  by_cases h : i = l
  · subst l
    have same (g : H) : f g = (M * ρ.matrix * Mᴴ) (i,j) (i,k) :=
      fixed g.val g.property i j k
    have pos : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [same, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ pos, if_true]
  · obtain ⟨g, hg, neg⟩ := kill i l h
    let a : H := ⟨g,hg⟩
    have flip (z : H) : f (a+z) = -f z := by
      change (M * translate U (g + z.val) ρ.matrix * Mᴴ) (i,j) (l,k) = _
      rw [← translate_add U mul]
      exact neg (translate U z.val ρ.matrix) j k
    have hs : (∑ z : H, f (a+z)) = ∑ z : H, f z := Equiv.sum_comp (Equiv.addLeft a) f
    simp only [flip, sum_neg_distrib] at hs
    rw [add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp hs), mul_zero, if_neg h]

end Noncomputability.Masks
end

/- Noncomputability.TotalGain -/
section
/-! # Entropy gain of the full displacement average

Averaging all characters keeps only the identity Pauli coefficient.
The resulting state is maximally mixed, so its entropy in bits is the
number of qubits in the register.
-/

namespace Noncomputability.Mask
open Nonadditivity Entropy EntropyTwirl FlagEntropy ReferencePurity RealPauli Survival Masks
open Purity Channels Finset
open scoped Matrix Classical

set_option synthInstance.maxSize 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ}

omit [DecidableEq Ω] in
private theorem empty_support {x : Mask.Label d} (h : support d x ⊆ ∅) : x = 0 := by
  funext i
  by_contra hi
  exact notMem_empty i (h (mem_filter.mpr ⟨mem_univ i, hi⟩))

omit [DecidableEq Ω] in
private theorem empty_forget : forget d ∅ = ⊤ := by
  apply eq_top_iff.mpr
  intro φ _ x hx
  rw [empty_support d hx, map_zero]

/-- The state output of the subgroup twirl is the projection on the retained labels. -/
theorem twirl_projection (e : Mask.Label d ≃+ Survival.Label b m)
    (U : Dual d → unitary (Register b m)) (_hU : ActsBySigns d e U)
    (ρ : QIT.State (Rows b m)) (S : Finset Ω) :
    (twirl (fun g : forget d S => U g) (density ρ)).matrix = projection d S U ρ.matrix := by
  change (KrausChannel.uniformUnitary (fun g : forget d S => U g)).map ρ.matrix = _
  rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.smul_sum]
  unfold projection
  let avg (F : Fintype (forget d S)) : Register b m :=
    letI := F
    (Fintype.card (forget d S) : ℂ)⁻¹ •
      ∑ g : forget d S, (U g.val).val * ρ.matrix * (U g.val).valᴴ
  apply congrArg avg
  exact Subsingleton.elim _ _

variable (e : Mask.Label d ≃+ Survival.Label b m)
    (U : Dual d → unitary (Register b m)) (hU : ActsBySigns d e U)
include hU

private theorem empty_projection (X : Register b m) :
    projection d ∅ U X = X.trace • (maximallyMixed (Rows b m)).matrix := by
  have hx : X ∈ Submodule.span ℂ (Set.range (fun x => W (e x))) := by
    rw [(pauli_basis d e).span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem X h =>
    obtain ⟨x,rfl⟩ := h
    change projection d ∅ U (W (e x)) = (W (e x)).trace • _
    rw [project_label d e ∅ U hU]
    split
    · rename_i hs
      rw [empty_support d hs, map_zero, W_zero, Matrix.trace_one]
      have ne : (Fintype.card (Rows b m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [maximallyMixed, one_div, Complex.ofReal_inv, Complex.ofReal_natCast,
        smul_smul, mul_inv_cancel₀ ne, one_smul]
    · rename_i hs
      have ne : e x ≠ 0 := by
        intro h
        have z : x = 0 := e.injective (h.trans (map_zero e).symm)
        exact hs (by simp [z, support])
      rw [W_trace_zero _ ne, zero_smul]
  | zero => simp [projection]
  | add X Y _ _ hX hY => rw [projection_add, hX, hY, Matrix.trace_add, add_smul]
  | smul c X _ hX => rw [projection_smul, hX, Matrix.trace_smul, smul_assoc]

theorem total_gain (ρ : QIT.State (Rows b m)) :
    gain U (density ρ) ⊤ = ((b*m : ℕ) : ℝ) - ρ.vonNeumann := by
  have mixed : twirl (fun g : forget d ∅ => U g) (density ρ) = maximallyMixed (Rows b m) := by
    apply DensityMatrix.ext
    rw [twirl_projection d e U hU, empty_projection d e U hU, ρ.trace_eq_one, one_smul]
  have dim : (Fintype.card (Rows b m) : ℝ) = (2 : ℝ)^(b*m) := by
    simp [Rows, Sharing.Word, ZMod.card, pow_mul]
  have entropy : ρ.vonNeumann * Real.log 2 = (density ρ).vonNeumann :=
    toState_entropy (density ρ)
  rw [← empty_forget d, gain, mixed, maximallyMixed_entropy, dim, Real.log_pow,
    ← entropy, ← sub_mul, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

end Noncomputability.Mask
end

/- Noncomputability.ControlPin -/
section
/-! # The combined control and spectator average in the measurement basis

Each diagonal control Pauli fixes the equal-outcome blocks. For every
unequal pair of outcomes a single Pauli reverses the sign. The first
average has already removed the spectator by the factor projection.
-/
namespace Noncomputability.Control
open Nonadditivity Channels Entropy EntropyTwirl FlagEntropy Graph RealPauli Survival Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {b n : ℕ} (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b))
local notation "dₙ" => Mask.portWidths (widths b) n
local notation "eₙ" => Mask.flatEquiv (widths b) (physical L w) n
local notation "T" => Past (b+b) n
local notation "R" => PortRest b n
variable (U : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (Graph.total b*n) 1))
    (hU : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical L w) n) U) (s : Fin 3 → Bool)
local notation "M" => controlFrame b n s
local notation "D" => phaseMoves eₙ s
local notation "C'" => Mask.forget dₙ (controlsSites n univ)
include hU

private theorem phase_change (z : Fin n → Fin 3 → V b)
    (X : Register (Graph.total b*n) 1) (i l : T) (j k : R) :
    let g := Mask.character dₙ eₙ (phases s z)
    (M * ((U g).val * X * (U g).valᴴ) * (M)ᴴ) (i,j) (l,k) =
      (if phaseAt z i = phaseAt z l then 1 else -1) * (M * X * (M)ᴴ) (i,j) (l,k) := by
  dsimp only
  rw [Mask.move_action dₙ eₙ U hU]
  obtain ⟨α,act⟩ := phase_rows L w s z
  exact phase_entry M (control_rows s) (portPauli L w (phases s z))
    (W_unitary _).2 α (phaseAt z) act X i l j k

private theorem control_pin (ρ : DensityMatrix (PortWord b n)) (i l : T) (j k : R) :
    (M * (twirl (fun g : D => U g) ρ).matrix * (M)ᴴ) (i,j) (l,k) =
      if i = l then (M * ρ.matrix * (M)ᴴ) (i,j) (l,k) else 0 := by
  refine Masks.dephase (I := T) (J := R) U (Mask.signs_projective dₙ eₙ U hU) D ρ M ?_ ?_ i l j k
  · rintro _ ⟨z,rfl⟩ t p q
    simpa only [if_true, one_mul] using! phase_change L w U hU s z ρ.matrix t t p q
  · intro t u h
    obtain ⟨z,hz⟩ := phase_separates (b := b) t u h
    refine ⟨Mask.character dₙ eₙ (phases s z),⟨z,rfl⟩,fun X p q => ?_⟩
    simpa only [if_neg hz, neg_one_mul] using! phase_change L w U hU s z X t u p q

theorem control_average (v : Mask.PairRows (Graph.total b*n) 1 → ℂ)
    (hv : ∑ y, Complex.normSq (v y) = 1) :
    let ρ := toState (pureState v hv)
    let q := born (portInput (fun _ => s 0) (fun _ => s 2) v) (fun _ => s 1)
    let ω := twirl (fun g : ↥(D ⊔ C') => U g) (Purity.density ρ.marginalA)
    M * ω.matrix * (M)ᴴ =
      Matrix.diagonal (fun t => (q t : ℂ)) ⊗ₖ (QIT.State.maximallyMixed R).matrix := by
  intro ρ q ω
  dsimp only [ω]
  rw [← Masks.compose U (Mask.signs_projective dₙ eₙ U hU)]
  ext ⟨i,j⟩ ⟨l,k⟩ : 1
  rw [control_pin L w U hU s, Mask.twirl_projection dₙ eₙ U hU,
    factor_projection dₙ eₙ _ U hU M (control_paulis s L w),
    Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  split
  · subst l
    rw [show QIT.partialTraceB (M * ρ.marginalA.matrix * (M)ᴴ) i i = (q i : ℂ) from
      control_probability s v hv i]
  · rw [zero_mul]

end Noncomputability.Control
end

/- Noncomputability.PinchedEntropy -/
section
/-! # Entropy of a diagonal register with a maximally mixed spectator -/

namespace Noncomputability.Control
open scoped Matrix Kronecker ComplexOrder

/-- Tracing the spectator identifies the diagonal law directly from the output. -/
theorem pinched_entropy {A I J : Type} [Fintype A] [DecidableEq A] [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (p : A ≃ I × J) (M : Matrix (I × J) A ℂ) (hM : Mᴴ * M = 1)
    (ω : QIT.State A) (q : I → ℝ)
    (out : M * ω.matrix * Mᴴ = Matrix.diagonal (fun i => (q i : ℂ)) ⊗ₖ
      (QIT.State.maximallyMixed J).matrix) :
    ω.vonNeumann = bits q + QIT.log2 (Fintype.card J) := by
  let τ : QIT.State (I × J) :=
    ⟨M * ω.matrix * Mᴴ, ω.pos.mul_mul_conjTranspose_same M, by
      rw [Matrix.trace_mul_cycle, hM, Matrix.one_mul, ω.trace_eq_one]⟩
  have same : τ.vonNeumann = ω.vonNeumann := by
    rw [← QIT.State.vonNeumann_reindex τ p.symm]
    apply Sharing.entropy_conjugation _ _ (M.submatrix p id)
    · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hM]
    · rw [QIT.State.reindex_matrix, Matrix.conjTranspose_submatrix]
      rfl
  have diag : τ.marginalA.matrix = Matrix.diagonal (fun i => (q i : ℂ)) := by
    change QIT.partialTraceB (M * ω.matrix * Mᴴ) = _
    rw [out]
    exact (QIT.partialTraceB_kronecker (Matrix.diagonal fun i => (q i : ℂ))
      (QIT.State.maximallyMixed J).matrix).trans (by
        rw [QIT.State.trace_eq_one, QIT.matrixScale_one])
  have split : WithSpectator τ τ.marginalA J := by
    refine ⟨inferInstance, Equiv.refl _, 1, by simp, ?_⟩
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    change M * ω.matrix * Mᴴ = τ.marginalA.matrix ⊗ₖ (QIT.State.maximallyMixed J).matrix
    rw [diag, out]
  rw [← same, spectator_entropy τ τ.marginalA J split,
    QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ q diag]
  rfl

end Noncomputability.Control
end

/- Noncomputability.MeasuredGain -/
section
/-! # The missing entropy after the control twirl is the measured deficit -/
namespace Noncomputability.Control
open Nonadditivity Channels Entropy EntropyTwirl FlagEntropy Graph RealPauli Survival Finset
open scoped Matrix Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {b n : ℕ} (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b))
local notation "dₙ" => Mask.portWidths (widths b) n
local notation "eₙ" => Mask.flatEquiv (widths b) (physical L w) n
local notation "T" => Past (b+b) n
local notation "R" => PortRest b n

private theorem rest_dimension (b n : ℕ) :
    ((Graph.total b*n : ℕ) : ℝ) =
      3 * ((b+b : ℕ) : ℝ) * n + QIT.log2 (Fintype.card (PortRest b n)) := by
  let p := (encodePorts b n).symm.trans (Equiv.prodComm _ _)
  have card := Fintype.card_congr p
  have h : Fintype.card (PortWord b n) = 2^(Graph.total b*n) := by
    simp [PortWord, Rows, Sharing.Word, ZMod.card]
  rw [h, Fintype.card_prod, control_width, controlsSites_width, card_univ, Fintype.card_fin] at card
  have cv := congrArg (fun a : ℕ => QIT.log2 (a : ℝ)) card
  dsimp only [QIT.log2] at cv
  push_cast at cv
  rw [Real.log_mul (by positivity) (by positivity), add_div, Real.log_pow,
    Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] at cv
  refine cv.trans ?_
  push_cast
  unfold QIT.log2
  ring

theorem measured_gain (U : Mask.Dual dₙ → unitary (Register (Graph.total b*n) 1))
    (hU : Mask.ActsBySigns dₙ eₙ U) (s : Fin 3 → Bool)
    (v : Mask.PairRows (Graph.total b*n) 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1) :
    let ρ := toState (pureState v hv)
    let f := Masks.gain U (Purity.density ρ.marginalA)
    f ⊤ - f (phaseMoves eₙ s ⊔ Mask.forget dₙ (controlsSites n univ)) =
      3 * ((b+b : ℕ) : ℝ) * n -
        bits (born (portInput (fun _ => s 0) (fun _ => s 2) v) (fun _ => s 1)) := by
  intro ρ f
  let K := phaseMoves eₙ s ⊔ Mask.forget dₙ (controlsSites n univ)
  let ω := twirl (fun g : K => U g) (Purity.density ρ.marginalA)
  let q := born (portInput (fun _ => s 0) (fun _ => s 2) v) (fun _ => s 1)
  have hw := pinched_entropy ((encodePorts b n).symm.trans (Equiv.prodComm R T))
    (controlFrame b n s) (control_columns s) (toState ω) q (control_average L w U hU s v hv)
  have cost : f K = (toState ω).vonNeumann - ρ.marginalA.vonNeumann := by
    have cv : ρ.marginalA.vonNeumann * Real.log 2 = (Purity.density ρ.marginalA).vonNeumann :=
      toState_entropy (Purity.density ρ.marginalA)
    change (ω.vonNeumann - (Purity.density ρ.marginalA).vonNeumann) / Real.log 2 = _
    rw [← cv, ← toState_entropy, ← sub_mul, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have full : f ⊤ = ((Graph.total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann := by
    simpa only [Nat.mul_one] using Mask.total_gain dₙ eₙ U hU ρ.marginalA
  rw [full, cost, hw, rest_dimension]
  change _ = _ - bits q
  ring

end Noncomputability.Control
end

/- Noncomputability.FactorGain -/
section
/-!
# The cost of twirling a factor and its commutant

It suffices to check one marginal of each average. Subadditivity and
the dimension bound on the other marginal give the required direction.
-/

noncomputable section
namespace Noncomputability.Control
open Nonadditivity Entropy EntropyTwirl FlagEntropy Channels Purity RealPauli Survival Masks Mask Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

section CoordinateChange
variable {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
    (p : A ≃ T) (M : Matrix T A ℂ) (hM : Mᴴ * M = 1)

private def rotatedState (ρ : QIT.State A) (M : Matrix T A ℂ) (hM : Mᴴ * M = 1) :
    QIT.State T where
  matrix := M * ρ.matrix * Mᴴ
  pos := ρ.pos.mul_mul_conjTranspose_same M
  trace_eq_one := by rw [Matrix.trace_mul_cycle, hM, Matrix.one_mul, ρ.trace_eq_one]

include p hM
private theorem row_identity : M * Mᴴ = 1 := by
  let V := M.submatrix p id
  have cols : Vᴴ * V = 1 := by
    rw [show V = M.submatrix p id from rfl, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hM]
  have rows := mul_eq_one_comm.mp cols
  apply Matrix.ext
  intro i j
  obtain ⟨a,rfl⟩ := p.surjective i
  obtain ⟨b,rfl⟩ := p.surjective j
  have eq : (M * Mᴴ) (p a) (p b) = (V * Vᴴ) a b := rfl
  simp only [eq, rows, Matrix.one_apply, p.injective.eq_iff]

private theorem rotate_entropy (ρ : QIT.State A) (σ : QIT.State T)
    (out : σ.matrix = M * ρ.matrix * Mᴴ) : σ.vonNeumann = ρ.vonNeumann := by
  rw [← QIT.State.vonNeumann_reindex σ p.symm]
  apply Sharing.entropy_conjugation _ _ (M.submatrix p id)
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hM]
  · rw [QIT.State.reindex_matrix, out, Matrix.conjTranspose_submatrix]
    rfl
end CoordinateChange

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
    (U : Dual d → unitary (Register b m)) (hU : ActsBySigns d e U)
    (ρ : QIT.State (Rows b m))
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : Rows b m ≃ I × J) (M : Matrix (I × J) (Rows b m) ℂ) (hM : Mᴴ * M = 1)
    (factor : PauliFactor d e S M)
include p hM hU factor

private theorem one_move (g : moves d e S) :
    QIT.partialTraceA (M * ((U g).val * ρ.matrix * (U g).valᴴ) * Mᴴ) =
      QIT.partialTraceA (M * ρ.matrix * Mᴴ) := by
  obtain ⟨_,x,hx,rfl⟩ := g
  rw [move_action d e U hU x]
  let P := M * W (e x) * Mᴴ
  have localP := factor x
  rw [if_pos (show Mask.support d x ⊆ S from hx)] at localP
  have unit : Pᴴ * P = 1 := by
    have pair : (W (e x))ᴴ * W (e x) = 1 := (W_unitary _).1
    dsimp only [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = M * (W (e x))ᴴ * (Mᴴ * M) * W (e x) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM, Matrix.mul_one, Matrix.mul_assoc M, pair, Matrix.mul_one, row_identity p M hM]
  refine Eq.trans (congrArg QIT.partialTraceA ?_) (local_trace _ P unit localP)
  dsimp only [P]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M, hM, Matrix.one_mul]

private theorem average_moves :
    let ω := twirl (fun g : moves d e S => U g) (density ρ)
    QIT.partialTraceA (M * ω.matrix * Mᴴ) = QIT.partialTraceA (M * ρ.matrix * Mᴴ) := by
  change QIT.partialTraceA (M * ((KrausChannel.uniformUnitary
    (fun g : moves d e S => U g)).map ρ.matrix) * Mᴴ) = _
  rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext j k : 1
  simp only [QIT.partialTraceA, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have test (g : moves d e S) := congrArg (fun X => X j k) (one_move d e S U hU ρ p M hM factor g)
  simp only [QIT.partialTraceA] at test
  simp only [test, sum_const, card_univ, nsmul_eq_mul, one_div, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

set_option maxHeartbeats 1600000 in
theorem gain_cut (σ : QIT.State (I × J)) (out : σ.matrix = M * ρ.matrix * Mᴴ) :
    gain U (density ρ) (moves d e S) + gain U (density ρ) (forget d S) -
      gain U (density ρ) ⊤ ≤ QIT.mutualInformation σ := by
  haveI : Nonempty I := ⟨(p 0).1⟩
  haveI : Nonempty J := ⟨(p 0).2⟩
  let state (K : AddSubgroup (Dual d)) := toState (twirl (fun g : K => U g) (density ρ))
  let view (K : AddSubgroup (Dual d)) := rotatedState (state K) M hM
  have cost (K) : gain U (density ρ) K = (view K).vonNeumann - σ.vonNeumann := by
    rw [rotate_entropy p M hM (state K) (view K) rfl, rotate_entropy p M hM ρ σ out]
    have cv : ρ.vonNeumann * Real.log 2 = (density ρ).vonNeumann := toState_entropy (density ρ)
    rw [gain, ← cv, ← toState_entropy, ← sub_mul, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have unchanged : (view (moves d e S)).marginalB = σ.marginalB := by
    apply QIT.State.ext
    rw [QIT.State.marginalB_matrix, QIT.State.marginalB_matrix, out]
    exact average_moves d e S U hU ρ p M hM factor
  have retained : (view (forget d S)).marginalA = σ.marginalA := by
    apply QIT.State.ext
    change QIT.partialTraceB (M * (twirl (fun g : forget d S => U g) (density ρ)).matrix * Mᴴ) = _
    rw [twirl_projection d e U hU, factor_projection d e S U hU M factor, ← out]
    exact QIT.State.partialTraceB_prod σ.marginalA (QIT.State.maximallyMixed J)
  have dim : QIT.log2 (Fintype.card I) + QIT.log2 (Fintype.card J) = ((b*m : ℕ) : ℝ) := by
    have h : (Fintype.card I : ℝ) * Fintype.card J = (2 : ℝ)^(b*m) := by
      rw [← Nat.cast_mul, ← Fintype.card_prod, ← Fintype.card_congr p]
      simp [Rows, Sharing.Word, ZMod.card, pow_mul]
    rw [QIT.log2, QIT.log2, ← add_div, ← Real.log_mul (by positivity) (by positivity), h,
      Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have left := (view (moves d e S)).mutualInformation_nonneg
  have right := (view (forget d S)).mutualInformation_nonneg
  rw [QIT.mutualInformation, unchanged] at left
  rw [QIT.mutualInformation, retained] at right
  rw [cost, cost, total_gain d e U hU, ← rotate_entropy p M hM ρ σ out, QIT.mutualInformation]
  linarith only [left, right, dim, (view (moves d e S)).marginalA.vonNeumann_le_log_card,
    (view (forget d S)).marginalB.vonNeumann_le_log_card]

end Noncomputability.Control
end
end

/- Noncomputability.SplitUnit -/
section
/-! # Normalization after splitting the first register -/
namespace Noncomputability.Control
open Sharing Survival
open scoped Matrix

/-- Regard the untouched register as the column index. Applying the
isometry preserves the entire Gram matrix of these columns. -/
theorem split_unit {b : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (v : Mask.PairRows b 1 → ℂ) (hv : ∑ y, Complex.normSq (v y) = 1)
    (M : Matrix (I × J) (Rows b 1) ℂ) (hM : Mᴴ * M = 1) :
    ∑ t, weight (fun (z : Word b) (y : I × J) =>
      ∑ a, M y a * v (a, (rowWord b).symm z)) t = 1 := by
  let X : Matrix (Rows b 1) (Word b) ℂ := fun a z => v (a, (rowWord b).symm z)
  have gram : (M * X)ᴴ * (M * X) = Xᴴ * X := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul]
  have mass {A : Type} [Fintype A] (Y : Matrix A (Word b) ℂ) :
      (Yᴴ * Y).trace = ((∑ a, ∑ z, Complex.normSq (Y a z) : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm]
    simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj]
  have h := congrArg Matrix.trace gram
  rw [mass, mass] at h
  refine (Complex.ofReal_injective h).trans ?_
  rw [Fintype.sum_prod_type] at hv
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hv
  exact (rowWord b).symm.sum_comp (fun z => Complex.normSq (v (a,z)))

end Noncomputability.Control
end

/- Noncomputability.TensorModel -/
section
/-! # Tensor powers of tripartite pure vectors -/
noncomputable section
namespace Noncomputability.Smoothing

/-- Take n copies and group all copies of each register together. -/
def tensorKet {I J B : Type} (ψ : I × J → EuclideanSpace ℂ B) (n : ℕ) :
    (Fin n → I) × (Fin n → J) → EuclideanSpace ℂ (Fin n → B) :=
  fun z => WithLp.toLp 2 fun b => ∏ a, ψ (z.1 a, z.2 a) (b a)

end Noncomputability.Smoothing
end
end

/- Noncomputability.PowerBasis -/
section
/-! # Diagonalizing a product marginal in product coordinates -/
noncomputable section
namespace Noncomputability.Smoothing
open Nonadditivity Purity
open scoped Matrix Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

def basisPower (U : Matrix I I ℂ) (n : ℕ) := Moment.blockTensor fun _ : Fin n => U

theorem unitary_power (U : Matrix I I ℂ) (h : Uᴴ * U = 1) (n : ℕ) :
    (basisPower U n)ᴴ * basisPower U n = 1 := by
  rw [basisPower, block_adjoint, block_mul]
  ext x y : 1
  simp [Moment.blockTensor, h, Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]

theorem diagonal_power (U A : Matrix I I ℂ) (p : I → ℝ)
    (h : U * A * Uᴴ = Matrix.diagonal fun i => (p i : ℂ)) (n : ℕ)
    (M : Matrix (Fin n → I) (Fin n → I) ℂ) (hm : ∀ x y, M x y = ∏ k, A (x k) (y k)) :
    basisPower U n * M * (basisPower U n)ᴴ =
      Matrix.diagonal fun x => ((∏ k, p (x k) : ℝ) : ℂ) := by
  have hM : M = basisPower A n := Matrix.ext hm
  rw [hM, basisPower, basisPower, block_adjoint, block_mul, block_mul]
  ext x y : 1
  simp [Moment.blockTensor, h, Matrix.diagonal_apply, Fintype.prod_ite_zero, funext_iff]

theorem conjugate_bound (U A : Matrix I I ℂ) (h : Uᴴ * U = 1) :
    ‖U * A * Uᴴ‖ ≤ ‖A‖ := by
  have u : ‖U‖ ≤ 1 := by
    have hh := Matrix.l2_opNorm_conjTranspose_mul_self U
    rw [h] at hh
    have hi : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      simp
    nlinarith
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) u).trans
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) u))

end Noncomputability.Smoothing
end
end

/- Noncomputability.MarginalSpectrum -/
section
/-! # Spectral distributions of the three pure-state marginals

The three matrices of the overlap estimate are Gram matrices of the
same coefficients in different orders. Their common trace is the squared
norm of the original vector. The spectral weights use the ordering of
the entropy library.
-/
noncomputable section
namespace Noncomputability.Smoothing

open Nonadditivity.Entropy Overlap Finset
open scoped Matrix ComplexOrder InnerProductSpace

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  (ψ : I × J → EuclideanSpace ℂ B)

omit [Fintype I] in
/-- Flatten the joint vector with its first register indexing the rows. -/
theorem leftMarginal_gram :
    let X : Matrix I (J × B) ℂ := Matrix.of fun i z => ψ (i,z.1) z.2
    leftMarginal ψ = X * Xᴴ := by
  intro X
  ext i k : 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

theorem leftMarginal_pos : (leftMarginal ψ).PosSemidef := by
  rw [leftMarginal_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem rightMarginal_pos : (rightMarginal ψ).PosSemidef :=
  leftMarginal_pos (ψ ∘ Prod.swap)

theorem restMarginal_pos : (restMarginal ψ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose (columns ψ)

theorem leftMarginal_trace : (leftMarginal ψ).trace = (mass ψ : ℂ) := by
  simp [Matrix.trace, leftMarginal, inner_self_eq_norm_sq_to_K, mass, Fintype.sum_prod_type]

theorem rightMarginal_trace : (rightMarginal ψ).trace = (mass ψ : ℂ) := by
  refine (leftMarginal_trace (ψ ∘ Prod.swap)).trans ?_
  exact congrArg Complex.ofReal ((Equiv.prodComm J I).sum_comp (fun z => ‖ψ z‖ ^ 2))

theorem restMarginal_trace : (restMarginal ψ).trace = (mass ψ : ℂ) := by
  simp [restMarginal, Matrix.trace, Matrix.mul_apply, columns, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, mass, PiLp.norm_sq_eq_of_L2]
  rw [sum_comm]

variable (hψ : mass ψ = 1)

/-- The spectral weights of this state give the left distribution. -/
def leftState [DecidableEq I] : DensityMatrix I where
  matrix := leftMarginal ψ
  positive := leftMarginal_pos ψ
  normalized := by rw [leftMarginal_trace, hψ, Complex.ofReal_one]

def rightState [DecidableEq J] : DensityMatrix J where
  matrix := rightMarginal ψ
  positive := rightMarginal_pos ψ
  normalized := by rw [rightMarginal_trace, hψ, Complex.ofReal_one]

def restState [DecidableEq B] : DensityMatrix B where
  matrix := restMarginal ψ
  positive := restMarginal_pos ψ
  normalized := by rw [restMarginal_trace, hψ, Complex.ofReal_one]

/-- Diagonalize in the same order as the eigenvalues used in von Neumann
entropy, with the rows of U giving the new coordinates. -/
theorem diagonalize {X : Type} [Fintype X] [DecidableEq X] (ρ : DensityMatrix X) :
    ∃ U : Matrix X X ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      U * ρ.matrix * Uᴴ = Matrix.diagonal (fun i => (ρ.weights i : ℂ)) := by
  let U := star ρ.positive.isHermitian.eigenvectorUnitary
  refine ⟨U.val, U.property.1, U.property.2, ?_⟩
  exact ρ.positive.isHermitian.conjStarAlgAut_star_eigenvectorUnitary

end Noncomputability.Smoothing
end
end

/- Noncomputability.LocalRotation -/
section
/-!
# Local changes of basis for a tripartite vector

For each marginal, flatten the other two indices into a single column.
The two changes of basis on that column cancel in the Gram matrix.
-/
noncomputable section
namespace Noncomputability.Smoothing
open Finset Overlap
open scoped Matrix Kronecker InnerProductSpace

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]

/-- Apply one matrix to each of the three registers. -/
def rotate (U : Matrix I I ℂ) (V : Matrix J J ℂ) (W : Matrix B B ℂ)
    (ψ : I × J → EuclideanSpace ℂ B) (z : I × J) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun b => ∑ i, ∑ j, ∑ a, U z.1 i * V z.2 j * W b a * ψ (i,j) a

section Matrices

variable (U : Matrix I I ℂ) (V : Matrix J J ℂ) (W : Matrix B B ℂ)
  (ψ : I × J → EuclideanSpace ℂ B)

theorem rotate_sub (φ : I × J → EuclideanSpace ℂ B) :
    rotate U V W (ψ - φ) = rotate U V W ψ - rotate U V W φ := by
  ext z b
  simp [rotate, mul_sub, sum_sub_distrib]

private def leftTable : Matrix I (J × B) ℂ := fun i z => ψ (i,z.1) z.2

private def rightTable : Matrix J (I × B) ℂ := fun j z => ψ (z.1,j) z.2

omit [Fintype I] in
private theorem left_gram : leftTable ψ * (leftTable ψ)ᴴ = leftMarginal ψ := by
  ext i k
  simp [leftTable, leftMarginal, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fintype.sum_prod_type]

omit [Fintype J] in
private theorem right_gram : rightTable ψ * (rightTable ψ)ᴴ = rightMarginal ψ := by
  ext j k
  simp [rightTable, rightMarginal, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fintype.sum_prod_type]

private theorem rotate_left_table :
    leftTable (rotate U V W ψ) = U * leftTable ψ * (V ⊗ₖ W)ᵀ := by
  rw [Matrix.mul_assoc]
  ext i ⟨j,b⟩ : 1
  simp only [leftTable, rotate, WithLp.ofLp_toLp, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  ring

private theorem rotate_right_table :
    rightTable (rotate U V W ψ) = V * rightTable ψ * (U ⊗ₖ W)ᵀ := by
  rw [Matrix.mul_assoc]
  ext j ⟨i,b⟩ : 1
  simp only [rightTable, rotate, WithLp.ofLp_toLp, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  ring

theorem rotate_columns :
    columns (rotate U V W ψ) = W * columns ψ * (U ⊗ₖ V)ᵀ := by
  ext b ⟨i,j⟩ : 1
  simp only [columns, Matrix.of_apply, rotate, WithLp.ofLp_toLp, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  ring

end Matrices

variable [DecidableEq I] [DecidableEq J] [DecidableEq B]

private theorem tensor_iso (U : Matrix I I ℂ) (V : Matrix J J ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    hU, hV, Matrix.one_kronecker_one]

omit [DecidableEq I] in
private theorem gram_cancel (U : Matrix I I ℂ) (X : Matrix I J ℂ) (K : Matrix J J ℂ)
    (hK : Kᴴ * K = 1) :
    (U * X * Kᵀ) * (U * X * Kᵀ)ᴴ = U * (X * Xᴴ) * Uᴴ := by
  have hk : Kᵀ * (Kᵀ)ᴴ = 1 := by
    have e := congrArg Matrix.transpose hK
    rw [Matrix.transpose_mul, Matrix.transpose_one] at e
    exact e
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Kᵀ,
    hk, Matrix.mul_one, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable (U : Matrix I I ℂ) (V : Matrix J J ℂ) (W : Matrix B B ℂ)
  (ψ : I × J → EuclideanSpace ℂ B) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)

include hU hV hW

/-- All three marginals of the same rotated pure vector. -/
theorem rotate_marginals :
    leftMarginal (rotate U V W ψ) = U * leftMarginal ψ * Uᴴ ∧
    rightMarginal (rotate U V W ψ) = V * rightMarginal ψ * Vᴴ ∧
    restMarginal (rotate U V W ψ) = W * restMarginal ψ * Wᴴ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← left_gram, rotate_left_table, gram_cancel _ _ _ (tensor_iso V W hV hW), left_gram]
  · rw [← right_gram, rotate_right_table, gram_cancel _ _ _ (tensor_iso U W hU hW), right_gram]
  · rw [restMarginal, rotate_columns, gram_cancel _ _ _ (tensor_iso U V hU hV)]
    rfl

theorem rotate_left :
    leftMarginal (rotate U V W ψ) = U * leftMarginal ψ * Uᴴ :=
  (rotate_marginals U V W ψ hU hV hW).1

theorem rotate_right :
    rightMarginal (rotate U V W ψ) = V * rightMarginal ψ * Vᴴ :=
  (rotate_marginals U V W ψ hU hV hW).2.1

theorem rotate_rest :
    restMarginal (rotate U V W ψ) = W * restMarginal ψ * Wᴴ :=
  (rotate_marginals U V W ψ hU hV hW).2.2

/-- The inverse local changes of basis act by the three adjoint matrices. -/
theorem rotate_inverse :
    rotate Uᴴ Vᴴ Wᴴ (rotate U V W ψ) = ψ := by
  have e : columns (rotate Uᴴ Vᴴ Wᴴ (rotate U V W ψ)) = columns ψ := by
    rw [rotate_columns, rotate_columns, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.mul_kronecker_mul,
      hU, hV, Matrix.one_kronecker_one, Matrix.transpose_one, Matrix.mul_one]
  ext z b
  exact congrArg (fun X : Matrix B (I × J) ℂ => X b z) e

omit hU hV hW [DecidableEq I] [DecidableEq J] [DecidableEq B] in
private theorem mass_trace : (mass ψ : ℂ) = (leftMarginal ψ).trace := by
  simp [mass, leftMarginal, Matrix.trace, Fintype.sum_prod_type,
    inner_self_eq_norm_sq_to_K]

theorem rotate_mass : mass (rotate U V W ψ) = mass ψ := by
  apply Complex.ofReal_injective
  rw [mass_trace, mass_trace, rotate_left U V W ψ hU hV hW,
    Matrix.trace_mul_cycle, hU, Matrix.one_mul]

end Noncomputability.Smoothing
end
end

/- Noncomputability.TruncateMass -/
section
/-! # Joint success probability and distance after normalization -/
noncomputable section
namespace Noncomputability.Smoothing

open Overlap Finset
open scoped InnerProductSpace Matrix

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]
  (ψ : I × J → EuclideanSpace ℂ B) (s : Finset I) (t : Finset J) (w : Finset B)

omit [DecidableEq J] [DecidableEq B] [Fintype I] in
theorem left_probability (p : I → ℝ) (hp : leftMarginal ψ = Matrix.diagonal (fun i => (p i : ℂ)))
    (i : I) : p i = ∑ j, ∑ b, ‖ψ (i,j) b‖ ^ 2 := by
  have eq : p i = ∑ j, ‖ψ (i,j)‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h := congrArg (fun A : Matrix I I ℂ => A i i) hp.symm
    simpa [leftMarginal, inner_self_eq_norm_sq_to_K] using h
  simpa only [PiLp.norm_sq_eq_of_L2] using eq

omit [DecidableEq I] [DecidableEq J] [Fintype B] in
theorem rest_probability (r : B → ℝ) (hr : restMarginal ψ = Matrix.diagonal (fun b => (r b : ℂ)))
    (b : B) : r b = ∑ z, ‖ψ z b‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h := congrArg (fun A : Matrix B B ℂ => A b b) hr.symm
  simpa [restMarginal, columns, Matrix.mul_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] using h

private theorem selected {K : Type} [Fintype K] [DecidableEq K] (u : Finset K) (f : K → ℝ) :
    ∑ k ∈ u, f k = ∑ k, if k ∈ u then f k else 0 := by
  rw [← sum_filter]
  simp

private theorem sum_selected_le (p : I → ℝ) (q : J → ℝ) (r : B → ℝ)
    (hp : leftMarginal ψ = Matrix.diagonal (fun i => (p i : ℂ)))
    (hq : rightMarginal ψ = Matrix.diagonal (fun j => (q j : ℂ)))
    (hr : restMarginal ψ = Matrix.diagonal (fun b => (r b : ℂ))) :
    (∑ i ∈ s, p i) + (∑ j ∈ t, q j) + (∑ b ∈ w, r b) ≤
      2 * mass ψ + success ψ s t w := by
  have l : ∑ i ∈ s, p i = ∑ z : I × J, ∑ b, if z.1 ∈ s then ‖ψ z b‖ ^ 2 else 0 := by
    rw [selected, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ s <;> simp [h, left_probability ψ p hp]
  have m : ∑ j ∈ t, q j = ∑ z : I × J, ∑ b, if z.2 ∈ t then ‖ψ z b‖ ^ 2 else 0 := by
    rw [selected, Fintype.sum_prod_type]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases h : j ∈ t <;> simp [h, left_probability (ψ ∘ Prod.swap) q hq]
  have n : ∑ b ∈ w, r b = ∑ z, ∑ b, if b ∈ w then ‖ψ z b‖ ^ 2 else 0 := by
    rw [selected]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro b _
    by_cases h : b ∈ w <;> simp [h, rest_probability ψ r hr]
  rw [l,m,n,success,mass,mass]
  simp only [PiLp.norm_sq_eq_of_L2, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => sum_le_sum fun b _ => ?_
  by_cases hs : z.1 ∈ s <;> by_cases ht : z.2 ∈ t <;> by_cases hw : b ∈ w <;>
    simp [truncate, hs, ht, hw] <;> linarith [sq_nonneg ‖ψ z b‖]

/-- The three commuting projections need no independence assumption. -/
theorem success_lower (p : I → ℝ) (q : J → ℝ) (r : B → ℝ) {δ : ℝ}
    (hp : leftMarginal ψ = Matrix.diagonal (fun i => (p i : ℂ)))
    (hq : rightMarginal ψ = Matrix.diagonal (fun j => (q j : ℂ)))
    (hr : restMarginal ψ = Matrix.diagonal (fun b => (r b : ℂ)))
    (hψ : mass ψ = 1) (hs : 1 - δ ≤ ∑ i ∈ s, p i) (ht : 1 - δ ≤ ∑ j ∈ t, q j)
    (hw : 1 - δ ≤ ∑ b ∈ w, r b) : 1 - 3 * δ ≤ success ψ s t w := by
  linarith only [sum_selected_le ψ s t w p q r hp hq hr, hψ, hs, ht, hw]

theorem success_nonneg : 0 ≤ success ψ s t w := sum_nonneg fun _ _ => sq_nonneg _

theorem success_le : success ψ s t w ≤ mass ψ := by
  simp only [success, mass, PiLp.norm_sq_eq_of_L2]
  refine sum_le_sum fun z _ => sum_le_sum fun b _ => ?_
  by_cases h : z.1 ∈ s ∧ z.2 ∈ t ∧ b ∈ w
  · simp [truncate, h]
  · simp [truncate, h]

theorem normalized_mass (ha : 0 < success ψ s t w) : mass (normalized ψ s t w) = 1 := by
  rw [mass]
  simp only [normalized, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← mul_sum, inv_pow, Real.sq_sqrt ha.le]
  exact inv_mul_cancel₀ ha.ne'

private theorem coordinate_distance (z : I × J) (b : B) :
    ‖ψ z b - normalized ψ s t w z b‖ ^ 2 =
      ‖ψ z b‖ ^ 2 + ((1 - (Real.sqrt (success ψ s t w))⁻¹)^2 - 1) *
        ‖truncate ψ s t w z b‖ ^ 2 := by
  change ‖ψ z b - (Real.sqrt (success ψ s t w) : ℂ)⁻¹ * truncate ψ s t w z b‖ ^ 2 = _
  rw [← Complex.ofReal_inv]
  by_cases h : z.1 ∈ s ∧ z.2 ∈ t ∧ b ∈ w
  · have keep : truncate ψ s t w z b = ψ z b := if_pos h
    rw [keep, ← one_sub_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  · have drop : truncate ψ s t w z b = 0 := if_neg h
    simp [drop]

/-- Exact pure-vector distance to its normalized coordinate projection. -/
theorem distance_eq (hψ : mass ψ = 1) (ha : 0 < success ψ s t w) :
    (∑ z, ‖ψ z - normalized ψ s t w z‖ ^ 2) = 2 - 2 * Real.sqrt (success ψ s t w) := by
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, coordinate_distance, sum_add_distrib,
    ← mul_sum]
  have eq (X : I × J → EuclideanSpace ℂ B) : (∑ z, ∑ b, ‖X z b‖ ^ 2) = mass X := by
    simp only [mass, PiLp.norm_sq_eq_of_L2]
  rw [eq, eq]
  change mass ψ + ((1 - (Real.sqrt (success ψ s t w))⁻¹)^2 - 1) * success ψ s t w = _
  rw [hψ]
  have pos := Real.sqrt_pos.mpr ha
  generalize he : Real.sqrt (success ψ s t w) = a at *
  have eq : a ^ 2 = success ψ s t w := by rw [← he, Real.sq_sqrt ha.le]
  rw [← eq]
  field_simp
  ring

theorem close {δ : ℝ} (hψ : mass ψ = 1) (ha : 0 < success ψ s t w)
    (hl : 1 - 3 * δ ≤ success ψ s t w) :
    (∑ z, ‖ψ z - normalized ψ s t w z‖ ^ 2) ≤ 6 * δ := by
  rw [distance_eq ψ s t w hψ ha]
  have up : success ψ s t w ≤ 1 := (success_le ψ s t w).trans_eq hψ
  have h : success ψ s t w ≤ Real.sqrt (success ψ s t w) :=
    (Real.le_sqrt ha.le ha.le).mpr (by rw [sq]; exact mul_le_of_le_one_right ha.le up)
  linarith

end Noncomputability.Smoothing
end
end

/- Noncomputability.TensorMarginals -/
section
/-! # Marginals of repeated copies of a tripartite vector

The product formulas hold in every fixed choice of register bases.
When all three marginals are diagonal, their product laws give exactly
the hypotheses needed for simultaneous spectral projection.
-/
noncomputable section
namespace Noncomputability.Smoothing

open Overlap Finset
open scoped Matrix InnerProductSpace

section Products

variable {I J B : Type} (ψ : I × J → EuclideanSpace ℂ B) (n : ℕ)

theorem tensor_left [Fintype J] [Fintype B] (x y : Fin n → I) :
    leftMarginal (tensorKet ψ n) x y = ∏ k, leftMarginal ψ (x k) (y k) := by
  simp only [leftMarginal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.of_apply,
    Pi.star_apply, tensorKet, star_prod, ← prod_mul_distrib, Fintype.prod_sum]

theorem tensor_right [Fintype I] [Fintype B] (x y : Fin n → J) :
    rightMarginal (tensorKet ψ n) x y = ∏ k, rightMarginal ψ (x k) (y k) := by
  simp only [rightMarginal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.of_apply,
    Pi.star_apply, tensorKet, star_prod, ← prod_mul_distrib, Fintype.prod_sum]

theorem tensor_rest [Fintype I] [Fintype J] (x y : Fin n → B) :
    restMarginal (tensorKet ψ n) x y = ∏ k, restMarginal ψ (x k) (y k) := by
  simp only [restMarginal, columns, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    tensorKet, star_prod, ← prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_sum]

theorem tensor_mass [Fintype I] [Fintype J] [Fintype B] :
    mass (tensorKet ψ n) = mass ψ ^ n := by
  calc
    _ = ∏ _ : Fin n, mass ψ := by
      simp only [mass, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2, tensorKet,
        norm_prod, ← prod_pow, Fintype.prod_sum]
    _ = _ := by simp

end Products

private theorem product_diagonal {K : Type} [DecidableEq K] (u : K → ℝ) (n : ℕ) (x y : Fin n → K) :
    (∏ k, (Matrix.diagonal fun i => (u i : ℂ)) (x k) (y k)) =
      (Matrix.diagonal fun z : Fin n → K => ((∏ j, u (z j) : ℝ) : ℂ)) x y := by
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨k,hk⟩ := not_forall.mp (show ¬∀ k, x k = y k from fun e => h (funext e))
    conv_rhs => rw [Matrix.diagonal_apply, if_neg h]
    exact prod_eq_zero (mem_univ k) (by simp [hk])

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]
  (ψ : I × J → EuclideanSpace ℂ B) (p : I → ℝ) (q : J → ℝ) (r : B → ℝ)
  (hψ : mass ψ = 1)
  (hp : leftMarginal ψ = Matrix.diagonal (fun i => (p i : ℂ)))
  (hq : rightMarginal ψ = Matrix.diagonal (fun j => (q j : ℂ)))
  (hr : restMarginal ψ = Matrix.diagonal (fun b => (r b : ℂ)))

include hψ hp hq hr

/-- The one-copy spectra are probability laws. -/
theorem spectrum_laws :
    (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧ (∀ b, 0 ≤ r b) ∧
      (∑ i, p i = 1) ∧ (∑ j, q j = 1) ∧ (∑ b, r b = 1) := by
  have P := left_probability ψ p hp
  have Q := left_probability (ψ ∘ Prod.swap) q hq
  have R := rest_probability ψ r hr
  refine ⟨fun i => ?_, fun j => ?_, fun b => ?_, ?_, ?_, ?_⟩
  · rw [P]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · rw [Q]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · rw [R]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · simp only [P, ← hψ, mass, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2]
  · simp only [Q, ← hψ, mass, Fintype.sum_prod_type, PiLp.norm_sq_eq_of_L2,
      Function.comp_apply, Prod.swap_prod_mk]
    rw [sum_comm]
  · simp only [R, ← hψ, mass, PiLp.norm_sq_eq_of_L2]
    rw [sum_comm]

/-- Repeating a pure vector in its three marginal eigenbases meets the
product-spectrum hypotheses of the typical projection bound. -/
theorem tensor_marginals (n : ℕ) :
    mass (tensorKet ψ n) = 1 ∧
    leftMarginal (tensorKet ψ n) = Matrix.diagonal (fun x => ((∏ j, p (x j) : ℝ) : ℂ)) ∧
    rightMarginal (tensorKet ψ n) = Matrix.diagonal (fun y => ((∏ j, q (y j) : ℝ) : ℂ)) ∧
    restMarginal (tensorKet ψ n) = Matrix.diagonal (fun z => ((∏ j, r (z j) : ℝ) : ℂ)) := by
  refine ⟨by rw [tensor_mass, hψ, one_pow], ?_, ?_, ?_⟩
  · ext x y
    rw [tensor_left, hp, product_diagonal]
  · ext x y
    rw [tensor_right, hq, product_diagonal]
  · ext x y
    rw [tensor_rest, hr, product_diagonal]

end Noncomputability.Smoothing
end
end

/- Noncomputability.Truncate -/
section
/-! # Spectral and rank bounds after simultaneous typical projection

A flattening writes the first marginal as a Gram matrix. The projections
on the other two systems multiply this flattening on the right by a
contraction. Swapping the first two systems gives the second estimate.
-/
noncomputable section
namespace Noncomputability.Smoothing

open Overlap Finset
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]

private def project (s : Finset I) : Matrix I I ℂ := Matrix.diagonal fun i => if i ∈ s then 1 else 0

private theorem project_norm (s : Finset I) : ‖project s‖ ≤ 1 := by
  rw [project, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

omit [Fintype I] in
private theorem project_adjoint (s : Finset I) : (project s)ᴴ = project s := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp [project, hi]
  · simp [project, h, Ne.symm h]

private theorem project_rank (s : Finset I) : (project s).rank = s.card := by
  classical
  rw [project, Matrix.rank_diagonal]
  simp

private theorem gram_norm (A : Matrix I J ℂ) : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  exact h.trans (sq _).symm

variable (ψ : I × J → EuclideanSpace ℂ B) (s : Finset I) (t : Finset J) (w : Finset B)

private def table : Matrix I (J × B) ℂ := Matrix.of fun i z => ψ (i,z.1) z.2

omit [DecidableEq I] [DecidableEq J] [DecidableEq B] [Fintype I] in
private theorem table_gram : table ψ * (table ψ)ᴴ = leftMarginal ψ := by
  ext i k
  simp [table, leftMarginal, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fintype.sum_prod_type]

private theorem table_normalized :
    table (normalized ψ s t w) = (Real.sqrt (success ψ s t w) : ℂ)⁻¹ •
      (project s * table ψ * project (t ×ˢ w)) := by
  ext i z
  by_cases h : i ∈ s ∧ z.1 ∈ t ∧ z.2 ∈ w
  · simp [table, normalized, truncate, project, h.1, h.2.1, h.2.2]
  · by_cases hi : i ∈ s
    · have h' : ¬(z.1 ∈ t ∧ z.2 ∈ w) := fun h' => h ⟨hi, h'⟩
      simp [table, normalized, truncate, project, hi, h']
    · simp [table, normalized, truncate, project, hi]

private theorem projected_le (p : I → ℝ) {M : ℝ}
    (hp : leftMarginal ψ = Matrix.diagonal (fun i => (p i : ℂ)))
    (hM : 0 ≤ M) (hsM : ∀ i ∈ s, p i ≤ M) :
    ‖project s * table ψ‖ ^ 2 ≤ M := by
  rw [← gram_norm, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (project s) (table ψ), table_gram, hp, project_adjoint,
    project, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro i
  by_cases hi : i ∈ s
  · have hn : 0 ≤ p i := by
      rw [left_probability ψ p hp]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    simpa [hi, abs_of_nonneg hn] using hsM i hi
  · simp [hi, hM]

/-- Selection on the other two registers cannot increase the first
unnormalized marginal's operator norm. -/
theorem left_bound (p : I → ℝ) {M : ℝ}
    (hp : leftMarginal ψ = Matrix.diagonal (fun i => (p i : ℂ)))
    (hM : 0 ≤ M) (hsM : ∀ i ∈ s, p i ≤ M) :
    ‖leftMarginal (normalized ψ s t w)‖ ≤ M / success ψ s t w := by
  have bound : ‖project s * table ψ * project (t ×ˢ w)‖ ≤ ‖project s * table ψ‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (project_norm _))
  rw [← table_gram, gram_norm, table_normalized, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (success_nonneg ψ s t w), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (success_nonneg ψ s t w))
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans (projected_le ψ s p hp hM hsM)

omit [Fintype I] [Fintype J] [Fintype B] in
private theorem swapped :
    truncate (ψ ∘ Prod.swap) t s w = truncate ψ s t w ∘ Prod.swap := by
  ext z b
  simp [truncate, and_left_comm]

theorem right_bound (q : J → ℝ) {N : ℝ}
    (hq : rightMarginal ψ = Matrix.diagonal (fun j => (q j : ℂ)))
    (hN : 0 ≤ N) (htN : ∀ j ∈ t, q j ≤ N) :
    ‖rightMarginal (normalized ψ s t w)‖ ≤ N / success ψ s t w := by
  have hs : success (ψ ∘ Prod.swap) t s w = success ψ s t w := by
    rw [success, swapped]
    exact Equiv.sum_comp (Equiv.prodComm J I) (fun z => ‖truncate ψ s t w z‖ ^ 2)
  have hn : normalized (ψ ∘ Prod.swap) t s w = normalized ψ s t w ∘ Prod.swap := by
    funext z
    rw [normalized, hs, swapped]
    rfl
  have h := left_bound (ψ ∘ Prod.swap) t s w q hq hN htN
  rw [hn, hs] at h
  exact h

/-- The rank bound only uses the support of the third register. -/
theorem rank_bound : (restMarginal (normalized ψ s t w)).rank ≤ w.card := by
  have h : columns (normalized ψ s t w) = project w * columns (normalized ψ s t w) := by
    ext b z
    by_cases hb : b ∈ w
    · simp [project, hb]
    · simp [project, hb, columns, normalized, truncate]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [h, ← project_rank w]
  exact Matrix.rank_mul_le_left _ _

/-- The finite simultaneous typical projection estimate. -/
theorem typical_projection {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (ψ : I × J → EuclideanSpace ℂ B) (s : Finset I) (t : Finset J) (w : Finset B)
    (p : I → ℝ) (q : J → ℝ) (r : B → ℝ) {δ M N : ℝ}
    (hp : leftMarginal ψ = Matrix.diagonal (fun i => (p i : ℂ)))
    (hq : rightMarginal ψ = Matrix.diagonal (fun j => (q j : ℂ)))
    (hr : restMarginal ψ = Matrix.diagonal (fun b => (r b : ℂ)))
    (hψ : mass ψ = 1) (hδ : 3 * δ < 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hs : 1 - δ ≤ ∑ i ∈ s, p i) (ht : 1 - δ ≤ ∑ j ∈ t, q j)
    (hw : 1 - δ ≤ ∑ b ∈ w, r b)
    (hsM : ∀ i ∈ s, p i ≤ M) (htN : ∀ j ∈ t, q j ≤ N) :
    let χ := normalized ψ s t w
    let a := success ψ s t w
    1 - 3 * δ ≤ a ∧ mass χ = 1 ∧ (∑ z, ‖ψ z - χ z‖ ^ 2) ≤ 6 * δ ∧
      ‖leftMarginal χ‖ ≤ M / a ∧ ‖rightMarginal χ‖ ≤ N / a ∧
      (restMarginal χ).rank ≤ w.card := by
  have lower := success_lower ψ s t w p q r hp hq hr hψ hs ht hw
  have positive : 0 < success ψ s t w := (sub_pos.mpr hδ).trans_le lower
  exact ⟨lower, normalized_mass ψ s t w positive, close ψ s t w hψ positive lower,
    left_bound ψ s t w p hp hM hsM, right_bound ψ s t w q hq hN htN,
    rank_bound ψ s t w⟩

end Noncomputability.Smoothing
end
end

/- Noncomputability.ProductProjection -/
section
/-!
# Joint spectral projection at the mutual-information rate

The truncation error and the exponent loss can both be arbitrarily small.
It suffices that the three spectra have product form in the chosen bases.
The vector itself need not factor in those bases.
-/
namespace Noncomputability.Smoothing
open Filter Overlap Nonadditivity.Entropy
open scoped Matrix.Norms.L2Operator

private theorem typical {I : Type} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → I),
      1 - δ ≤ ∑ x ∈ s, ∏ j, p (x j) ∧
      (s.card : ℝ) ≤ Real.exp (n * (shannon p + ε)) ∧
      ∀ x ∈ s, (∏ j, p (x j)) ≤ Real.exp (-(n : ℝ) * (shannon p - ε)) := by
  have hx : shannon p = ∑ i, p i * (-Real.log (p i)) := by
    simp [shannon,Finset.sum_neg_distrib]
  filter_upwards [Typical.spectral_set p hp p1 _ hx ε δ hε hδ] with n h
  obtain ⟨s,pr,sz,both⟩ := h
  exact ⟨s,pr,sz,fun x h => (both x h).2⟩

private theorem gain (A B C X Y Z a δ ε n : ℝ)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hd : δ ≤ 1/12) (ha : 1 - 3*δ ≤ a)
    (hn : Real.log 4 ≤ n * (ε/4))
    (x : X ≤ Real.exp (-n * (A-ε/4)) / a)
    (y : Y ≤ Real.exp (-n * (B-ε/4)) / a)
    (z : Z ≤ Real.exp (n * (C+ε/4))) :
    X * Y * Z ≤ Real.exp (-n * (A+B-C-ε)) := by
  have half : 1/2 ≤ a := by linarith
  have pos : 0 < a := by linarith
  have div (x : ℝ) : Real.exp x / a ≤ 2 * Real.exp x := by
    rw [div_le_iff₀ pos]
    nlinarith [Real.exp_pos x]
  have four : (4 : ℝ) ≤ Real.exp (n * (ε/4)) := (Real.log_le_iff_le_exp (by norm_num)).mp hn
  calc
    _ ≤ (2 * Real.exp (-n * (A-ε/4))) * (2 * Real.exp (-n * (B-ε/4))) *
        Real.exp (n * (C+ε/4)) :=
      mul_le_mul (mul_le_mul (x.trans (div _)) (y.trans (div _)) hY (by positivity))
        z hZ (by positivity)
    _ = 4 * (Real.exp (-n * (A-ε/4)) * Real.exp (-n * (B-ε/4)) * Real.exp (n * (C+ε/4))) := by ring
    _ ≤ Real.exp (n * (ε/4)) * (Real.exp (-n * (A-ε/4)) * Real.exp (-n * (B-ε/4)) *
        Real.exp (n * (C+ε/4))) := mul_le_mul_of_nonneg_right four (by positivity)
    _ = _ := by
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 1
      ring

set_option maxHeartbeats 600000 in
theorem product_projection {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (p : I → ℝ) (q : J → ℝ) (r : B → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hr : ∀ k, 0 ≤ r k)
    (p1 : ∑ i, p i = 1) (q1 : ∑ j, q j = 1) (r1 : ∑ k, r k = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ψ : (Fin n → I) × (Fin n → J) → EuclideanSpace ℂ (Fin n → B),
      mass ψ = 1 →
      leftMarginal ψ = Matrix.diagonal (fun x => ((∏ j, p (x j) : ℝ) : ℂ)) →
      rightMarginal ψ = Matrix.diagonal (fun y => ((∏ j, q (y j) : ℝ) : ℂ)) →
      restMarginal ψ = Matrix.diagonal (fun z => ((∏ j, r (z j) : ℝ) : ℂ)) →
      ∃ χ : (Fin n → I) × (Fin n → J) → EuclideanSpace ℂ (Fin n → B),
        mass χ = 1 ∧ (∑ z, ‖ψ z - χ z‖ ^ 2) ≤ ε^2 ∧
        ‖leftMarginal χ‖ * ‖rightMarginal χ‖ * ((restMarginal χ).rank : ℝ)
          ≤ Real.exp (-(n : ℝ)*(shannon p + shannon q - shannon r - ε)) := by
  let δ := min (ε^2/6) (1/12)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hs : δ ≤ 1/12 := min_le_right _ _
  have hc : 6*δ ≤ ε^2 := by linarith [show δ ≤ ε^2/6 from min_le_left _ _]
  have he : 0 < ε/4 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log 4 / (ε/4))
  filter_upwards [typical p hp p1 _ _ he hδ, typical q hq q1 _ _ he hδ,
    typical r hr r1 _ _ he hδ,eventually_ge_atTop N] with n sp sq sr hn
  intro ψ hψ hm hl hb
  obtain ⟨s,ms,_,xs⟩ := sp
  obtain ⟨t,mt,_,xt⟩ := sq
  obtain ⟨w,mw,card,_⟩ := sr
  obtain ⟨ha,hχ,close,h₁,h₂,h₃⟩ :=
    typical_projection ψ s t w _ _ _ hm hl hb hψ
      (show 3 * δ < 1 by linarith) (Real.exp_pos _).le (Real.exp_pos _).le ms mt mw xs xt
  refine ⟨_,hχ,close.trans hc,?_⟩
  have hn' : Real.log 4 ≤ (n : ℝ) * (ε/4) :=
    (div_le_iff₀ he).mp (hN.le.trans (by exact_mod_cast hn))
  exact gain _ _ _ _ _ _ _ _ _ _ (norm_nonneg _) (Nat.cast_nonneg _)
    hs ha hn' h₁ h₂ ((Nat.cast_le.mpr h₃).trans card)

end Noncomputability.Smoothing
end

/- Noncomputability.ArbitraryProjection -/
section
/-!
# Simultaneous smoothing in the original channel coordinates

The three diagonalizations are independent. Rotating the truncated vector
back preserves the distance, and can only decrease the two operator norms
and the rank. No covariance of the subsequent channel is needed.
-/
namespace Noncomputability.Smoothing
open Filter Overlap Nonadditivity.Entropy
open scoped Matrix Matrix.Norms.L2Operator

private theorem reverse_basis {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (U : Matrix I I ℂ) (V : Matrix J J ℂ) (W : Matrix B B ℂ)
    (ψ χ : I × J → EuclideanSpace ℂ B)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    {M ε : ℝ} (one : mass χ = 1)
    (close : (∑ z, ‖rotate U V W ψ z - χ z‖ ^ 2) ≤ ε^2)
    (good : ‖leftMarginal χ‖ * ‖rightMarginal χ‖ * ((restMarginal χ).rank : ℝ) ≤ M) :
    ∃ φ : I × J → EuclideanSpace ℂ B, mass φ = 1 ∧ (∑ z, ‖ψ z - φ z‖ ^ 2) ≤ ε^2 ∧
      ‖leftMarginal φ‖ * ‖rightMarginal φ‖ * ((restMarginal φ).rank : ℝ) ≤ M := by
  have u : Uᴴᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]
  have v : Vᴴᴴ * Vᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,mul_eq_one_comm.mp hv]
  have w : Wᴴᴴ * Wᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,mul_eq_one_comm.mp hw]
  refine ⟨rotate Uᴴ Vᴴ Wᴴ χ, (rotate_mass _ _ _ _ u v w).trans one, ?_, ?_⟩
  · have eq := rotate_mass Uᴴ Vᴴ Wᴴ (rotate U V W ψ - χ) u v w
    rw [rotate_sub, rotate_inverse _ _ _ _ hu hv hw] at eq
    exact eq.le.trans close
  · obtain ⟨a,b,c⟩ := rotate_marginals Uᴴ Vᴴ Wᴴ χ u v w
    rw [a,b,c]
    refine le_trans ?_ good
    exact mul_le_mul (mul_le_mul (conjugate_bound _ _ u) (conjugate_bound _ _ v)
      (norm_nonneg _) (norm_nonneg _))
      (Nat.cast_le.mpr ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
      (Nat.cast_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

set_option maxHeartbeats 900000 in
theorem smooth_power {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]
    (ψ : I × J → EuclideanSpace ℂ B) (hψ : mass ψ = 1)
    (ρ : DensityMatrix I) (σ : DensityMatrix J) (τ : DensityMatrix B)
    (hρ : ρ.matrix = leftMarginal ψ) (hσ : σ.matrix = rightMarginal ψ)
    (hτ : τ.matrix = restMarginal ψ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ χ : (Fin n → I) × (Fin n → J) → EuclideanSpace ℂ (Fin n → B),
      mass χ = 1 ∧ (∑ z, ‖tensorKet ψ n z - χ z‖ ^ 2) ≤ ε^2 ∧
      ‖leftMarginal χ‖ * ‖rightMarginal χ‖ * ((restMarginal χ).rank : ℝ)
        ≤ Real.exp (-(n : ℝ)*(ρ.vonNeumann + σ.vonNeumann - τ.vonNeumann - ε)) := by
  obtain ⟨U,hu,_,p⟩ := diagonalize ρ
  obtain ⟨V,hv,_,q⟩ := diagonalize σ
  obtain ⟨W,hw,_,r⟩ := diagonalize τ
  rw [hρ] at p
  rw [hσ] at q
  rw [hτ] at r
  filter_upwards [product_projection ρ.weights σ.weights τ.weights
    ρ.weights_nonneg σ.weights_nonneg τ.weights_nonneg
    ρ.weights_sum σ.weights_sum τ.weights_sum ε hε] with n project
  have u := unitary_power U hu n
  have v := unitary_power V hv n
  have w := unitary_power W hw n
  obtain ⟨l,m,k⟩ := rotate_marginals _ _ _ (tensorKet ψ n) u v w
  have ht : mass (tensorKet ψ n) = 1 := by rw [tensor_mass,hψ,one_pow]
  obtain ⟨χ,hχ,close,good⟩ := project _ ((rotate_mass _ _ _ _ u v w).trans ht)
    (l.trans (diagonal_power _ _ _ p n _ (tensor_left ψ n)))
    (m.trans (diagonal_power _ _ _ q n _ (tensor_right ψ n)))
    (k.trans (diagonal_power _ _ _ r n _ (tensor_rest ψ n)))
  exact reverse_basis _ _ _ _ χ u v w hχ close good

end Noncomputability.Smoothing
end

/- Noncomputability.ProductChannel -/
section
/-!
# Products of the conditional channels

The registers of the input are grouped by subsystem, while the channels
and their Kraus indices are indexed by copy. The output identity allows
a different channel at each copy, as required after conditioning on flags.
-/

noncomputable section
namespace Noncomputability.Smoothing
open Nonadditivity.Channels Finset
open scoped Matrix

variable {n : ℕ} {I J B O K : Type}

/-- Reorder the three input registers by copy. -/
def byCopy (I J B : Type) (n : ℕ) :
    ((Fin n → I) × (Fin n → J)) × (Fin n → B) ≃ (Fin n → (I × J) × B) where
  toFun x j := ((x.1.1 j, x.1.2 j), x.2 j)
  invFun x := ((fun j => (x j).1.1, fun j => (x j).1.2), fun j => (x j).2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem contract {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ (Fin n → Y))
    (f g : Fin n → Y → ℂ) :
    (∑ x, (∏ j, f j (e x j)) * (∏ j, g j (e x j))) =
      ∏ j, ∑ y, f j y * g j y := by
  simp only [← prod_mul_distrib]
  exact (Equiv.sum_comp e (fun w => ∏ j, f j (w j) * g j (w j))).trans
    (Fintype.prod_sum (fun j y => f j y * g j y)).symm

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype B] [DecidableEq B] [Fintype O] [Fintype K]
  (N : Fin n → KrausChannel ((I × J) × B) O K)

private def productKraus (k : Fin n → K) :
    Matrix (Fin n → O) (((Fin n → I) × (Fin n → J)) × (Fin n → B)) ℂ :=
  fun y x => ∏ j, (N j).kraus (k j) (y j) (byCopy I J B n x j)

private theorem product_complete :
    ∑ k, (productKraus N k)ᴴ * productKraus N k = 1 := by
  ext x y : 1
  let e := byCopy I J B n
  have term (k : Fin n → K) :
      ((productKraus N k)ᴴ * productKraus N k) x y =
      ∏ j, (((N j).kraus (k j))ᴴ * (N j).kraus (k j)) (e x j) (e y j) := by
    simp only [Matrix.mul_apply, productKraus, Matrix.conjTranspose_apply, star_prod]
    exact contract (Equiv.refl (Fin n → O))
      (fun j z => star ((N j).kraus (k j) z (e x j)))
      (fun j z => (N j).kraus (k j) z (e y j))
  have single (j : Fin n) :
      (∑ k, (((N j).kraus k)ᴴ * (N j).kraus k) (e x j) (e y j)) =
      if e x j = e y j then 1 else 0 := by
    rw [← Matrix.sum_apply, (N j).complete, Matrix.one_apply]
  rw [Matrix.sum_apply]
  simp_rw [term]
  rw [← Fintype.prod_sum (fun j k =>
    (((N j).kraus k)ᴴ * (N j).kraus k) (e x j) (e y j))]
  simp only [single, Fintype.prod_ite_zero, prod_const_one, ← funext_iff, e.injective.eq_iff,
    Matrix.one_apply]

/-- Tensor product for three grouped input registers. -/
def branchPower :
    KrausChannel (((Fin n → I) × (Fin n → J)) × (Fin n → B)) (Fin n → O) (Fin n → K) where
  kraus := productKraus N
  complete := product_complete N

theorem branchPower_kraus (k : Fin n → K) (y : Fin n → O)
    (x : ((Fin n → I) × (Fin n → J)) × (Fin n → B)) :
    (branchPower N).kraus k y x = ∏ j, (N j).kraus (k j) (y j) ((x.1.1 j,x.1.2 j),x.2 j) := rfl

/-- The map on any product of input matrices, with no normalization requirement. -/
theorem branchPower_map (X : Fin n → Matrix ((I × J) × B) ((I × J) × B) ℂ)
    (Y : Matrix (((Fin n → I) × (Fin n → J)) × (Fin n → B))
      (((Fin n → I) × (Fin n → J)) × (Fin n → B)) ℂ)
    (hY : ∀ x y, Y x y = ∏ j, X j ((x.1.1 j,x.1.2 j),x.2 j) ((y.1.1 j,y.1.2 j),y.2 j))
    (x y : Fin n → O) :
    ((branchPower N).map Y) x y = ∏ j, ((N j).map (X j)) (x j) (y j) := by
  let e := byCopy I J B n
  simp only [KrausChannel.map, Matrix.sum_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun k _ => ?_
  have first (v) :
      ((branchPower N).kraus k * Y) x v =
      ∏ j, ((N j).kraus (k j) * X j) (x j) (e v j) := by
    simp only [Matrix.mul_apply, branchPower_kraus, hY]
    exact contract e (fun j z => (N j).kraus (k j) (x j) z)
      (fun j z => X j z (e v j))
  rw [Matrix.mul_apply]
  simp_rw [first]
  simp only [Matrix.conjTranspose_apply, branchPower_kraus, star_prod]
  exact contract e (fun j z => ((N j).kraus (k j) * X j) (x j) z)
    (fun j z => star ((N j).kraus (k j) (y j) z))

/-- The pure input has one copy at each branch in the flag sequence. -/
theorem branchPower_output [DecidableEq O] (u : (I × J) × B → ℂ)
    (v : ((Fin n → I) × (Fin n → J)) × (Fin n → B) → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) (hv : ∑ i, Complex.normSq (v i) = 1)
    (hv' : ∀ x, v x = ∏ j, u ((x.1.1 j, x.1.2 j), x.2 j))
    (x y : Fin n → O) :
    ((branchPower N).output (pureState v hv)).matrix x y =
      ∏ j, ((N j).output (pureState u hu)).matrix (x j) (y j) := by
  refine branchPower_map N (fun _ => (pureState u hu).matrix) (pureState v hv).matrix ?_ x y
  intro a b
  simp only [pureState, Matrix.vecMulVec_apply, Pi.star_apply, hv', star_prod, prod_mul_distrib]

end Noncomputability.Smoothing
end
end


