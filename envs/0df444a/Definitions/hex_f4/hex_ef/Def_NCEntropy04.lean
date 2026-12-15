-- Prove2me | Definitions.hex_f4.hex_ef.Def_NCEntropy04
-- name    : NCEntropy04
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:23:53.431432+00:00
-- url     : https://prove2.me/theorems/f4efb2b9-928a-5ec8-8122-43f4dd2aebeb
-- title:
--   Control measurements and the entropy of fresh words
-- statement:
--   Computational and Walsh basis measurements give the conditional operators of the reported outcomes even when the input is entangled with an arbitrary side system. The same formalism describes the query measurement and the entropy contributed by independent uniform strings on rejected sites.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.BellIndependent, Noncomputability.BellSupport, Noncomputability.ActivatedSupport, Noncomputability.OutcomeMaps.

import Definitions.hex_d4.hex_39.Def_NCEntropy03

/- Noncomputability.BellIndependent -/
section
/-! # The corrected state of a switched Bell pair -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli Finset
open scoped Matrix Kronecker Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')

section
include actU actV

/-- The second-port mask is arbitrary. If the first mask omits the payload,
even the unnormalized corrected joint state is the same at every outcome. -/
theorem bell_independent (S : Finset Site) (K : AddSubgroup (Mask.Dual (widths b)))
    (omitted : .inr () ∉ S) (y : Word b) :
    let ρ := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S) K
    let M := ((V' (flipCharacter y)).val * payloadProjector L w y) ⊗ₖ
      (1 : Register (total b) 1)
    let P := payloadProjector L w 0 ⊗ₖ (1 : Register (total b) 1)
    M * ρ.matrix * Mᴴ = P * ρ.matrix * P := by
  dsimp only
  rw [Mask.masked_bell (widths b) (physical L w) U V' actU actV]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  apply congrArg (_ • ·)
  refine sum_congr rfl fun x hx => ?_
  have old : x (.inr ()) = 0 := by
    have kept := (mem_filter.mp hx).2.1
    have supported := (Mask.forget_iff (widths b) S x).mpr fun φ => by
      rw [kept φ.val φ.property,RealPauli.sign_zero]
    by_contra h
    exact omitted (supported (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul,payload_projector_adjoint]
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [Matrix.mul_assoc _ _ (W (physical L w x)),← Matrix.mul_assoc _ _ (V' (flipCharacter y)).valᴴ,
    Matrix.mul_assoc _ _ (payloadProjector L w y),bell_correction L w V' actV y x old]

/-- Every payload symbol has probability 1/2^b when its first counterpart
was omitted. This identifies the normalization in the previous equality. -/
theorem bell_independent_trace (S : Finset Site) (K : AddSubgroup (Mask.Dual (widths b)))
    (omitted : .inr () ∉ S) (y : Word b) :
    let ρ := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S) K
    let M := ((V' (flipCharacter y)).val * payloadProjector L w y) ⊗ₖ
      (1 : Register (total b) 1)
    (M * ρ.matrix * Mᴴ).trace = (Fintype.card (Word b) : ℂ)⁻¹ := by
  let ρ := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S) K
  let M (z : Word b) := ((V' (flipCharacter z)).val * payloadProjector L w z) ⊗ₖ
    (1 : Register (total b) 1)
  have effects (z) : (M z)ᴴ * M z = payloadProjector L w z ⊗ₖ (1 : Register (total b) 1) := by
    have unit : (V' (flipCharacter z)).valᴴ * (V' (flipCharacter z)).val = 1 :=
      (V' (flipCharacter z)).property.1
    dsimp only [M]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul,← Matrix.mul_kronecker_mul, Matrix.one_mul,
      payload_projector_adjoint,Matrix.mul_assoc,← Matrix.mul_assoc _ (V' (flipCharacter z)).val,
      unit,Matrix.one_mul,payload_projector_mul,if_pos rfl]
  have complete : (∑ z, (M z)ᴴ * M z) = 1 := by
    simp_rw [effects]
    have eq : (∑ z, payloadProjector L w z ⊗ₖ (1 : Register (total b) 1)) =
        (∑ z, payloadProjector L w z) ⊗ₖ (1 : Register (total b) 1) := by
      ext i j : 1
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, sum_mul]
    rw [eq,payload_projector_sum, Matrix.one_kronecker_one]
  have same (z) : M z * ρ.matrix * (M z)ᴴ = M y * ρ.matrix * (M y)ᴴ :=
    (bell_independent L w U V' actU actV S K omitted z).trans
      (bell_independent L w U V' actU actV S K omitted y).symm
  have mass : (∑ z, (M z * ρ.matrix * (M z)ᴴ).trace) = 1 := by
    have tr (z) : (M z * ρ.matrix * (M z)ᴴ).trace = ((M z)ᴴ * M z * ρ.matrix).trace := by
      rw [Matrix.trace_mul_cycle]
    simp only [tr,← Matrix.trace_sum,← Matrix.sum_mul,complete,Matrix.one_mul,ρ.trace_eq_one]
  simp only [same,sum_const,card_univ,nsmul_eq_mul] at mass
  have nz : (Fintype.card (Word b) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (mul_left_cancel₀ nz) ?_
  rw [mul_inv_cancel₀ nz]
  exact mass

/-- If both masks retain the payload shifts, projection on distinct
payload symbols gives the zero operator, even before taking the trace. -/
theorem bell_consistent (H K : AddSubgroup (Mask.Dual (widths b)))
    (kept : ∀ v : Word b, payload (v,0) ∈ Mask.common (widths b) H K)
    (y z : Word b) (ne : y ≠ z) :
    (payloadProjector L w y ⊗ₖ payloadProjector L w z) *
      (Mask.maskedBell (widths b) U V' H K).matrix = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ z i := not_forall.mp fun h => ne (funext h)
  let v : Word b := fun j => if j = i then 1 else 0
  let X := W (physical L w (payload (v,0)))
  let ρ := Mask.maskedBell (widths b) U V' H K
  have fixed : (X ⊗ₖ X) * ρ.matrix = ρ.matrix := by
    unfold ρ X
    rw [Mask.masked_bell (widths b) (physical L w) U V' actU actV,Matrix.mul_smul,
      Mask.common_fixed (widths b) (physical L w) H K _ (kept v)]
  have eig (u : Word b) : payloadProjector L w u * X = sign (u i) • payloadProjector L w u := by
    have hx := (switch_common (payload (v,0))).mpr ⟨v,rfl⟩ (0 : Fin 3)
    unfold X
    rw [← switch_projector L w 0 _ hx,payload_eigenvalue,show dot u v = u i by simp [dot,v]]
  have opposite : sign (y i) * sign (z i) = -1 := by
    rw [← sign_add,sign,if_neg]
    intro h
    exact hi (add_right_cancel (h.trans ((by decide : ∀ a : ZMod 2, a+a = 0) _).symm))
  let P := payloadProjector L w y ⊗ₖ payloadProjector L w z
  have neg : P * (X ⊗ₖ X) = -P := by
    unfold P
    rw [← Matrix.mul_kronecker_mul,eig,eig,Matrix.smul_kronecker,
      Matrix.kronecker_smul,smul_smul,opposite,neg_one_smul]
  have vanish : P * ρ.matrix = -(P * ρ.matrix) := by
    conv_lhs => rw [← fixed,← Matrix.mul_assoc,neg,neg_mul]
  ext r s : 1
  have entry : (P * ρ.matrix) r s = -(P * ρ.matrix) r s := congrArg (fun A => A r s) vanish
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp entry)

end

/-- A fair mask retaining the payload and any of the three switched
masks meet the hypothesis of the consistency lemma. -/
theorem kept_payload (S : Finset Site) (keep : .inr () ∈ S)
    (t : Fin 3) (R : Mask.Flag (widths b)) (hR : ∀ i, Mask.retained (R i) = switch b t i)
    (v : Word b) : payload (v,0) ∈
      Mask.common (widths b) (Mask.forget (widths b) S) (Mask.erase (widths b) R) := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro φ hφ
    apply hφ
    intro i hi
    rcases i with ((i|j)|⟨⟩)
    · exact ((mem_filter.mp hi).2 rfl).elim
    · exact ((mem_filter.mp hi).2 rfl).elim
    · exact keep
  · intro φ hφ
    apply hφ
    rw [Mask.keep,decide_eq_true_eq]
    intro i
    rw [← Mask.mem_retained,hR]
    exact (switch_common _).mpr ⟨v,rfl⟩ t i

end Noncomputability.Graph
end

/- Noncomputability.BellSupport -/
section
/-! # The retained first system determines the recorded second symbol -/

namespace Noncomputability.Graph
open Sharing RandomPair RealPauli Finset
open scoped Matrix Kronecker
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 32768

/-- Correcting the second system leaves the first system supported in
the eigenspace of the original, uncorrected symbol. -/
theorem bell_first_support {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
    (H K : AddSubgroup (Mask.Dual (widths b)))
    (kept : ∀ v : Word b, payload (v,0) ∈ Mask.common (widths b) H K)
    (y : Word b) :
    let ρ := Mask.maskedBell (widths b) U V' H K
    let M := bellBranch L w V' y
    ((1 : Register (total b) 1) ⊗ₖ payloadProjector L w y) *
      (M * ρ.matrix * Mᴴ) = M * ρ.matrix * Mᴴ := by
  intro ρ M
  let P (z : Word b) := (1 : Register (total b) 1) ⊗ₖ payloadProjector L w z
  have complete : ∑ z, P z = 1 := by
    have eq : ∑ z, P z = (1 : Register (total b) 1) ⊗ₖ (∑ z, payloadProjector L w z) := by
      ext i j : 1
      simp only [P, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_sum]
    rw [eq,payload_projector_sum,Matrix.one_kronecker_one]
  have vanish (z : Word b) (ne : z ≠ y) : P z * (M * ρ.matrix * Mᴴ) = 0 := by
    have factor : P z * M =
        ((V' (flipCharacter y)).val ⊗ₖ (1 : Register (total b) 1)) *
          (payloadProjector L w y ⊗ₖ payloadProjector L w z) := by
      simp only [P,M,bellBranch,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    have zero : (payloadProjector L w y ⊗ₖ payloadProjector L w z) * ρ.matrix = 0 :=
      bell_consistent L w U V' actU actV H K kept y z ne.symm
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,factor,Matrix.mul_assoc _ _ ρ.matrix,
      zero,Matrix.mul_zero,Matrix.zero_mul]
  calc
    _ = ∑ z, P z * (M * ρ.matrix * Mᴴ) :=
      (sum_eq_single_of_mem y (mem_univ _) fun z _ ne => vanish z ne).symm
    _ = _ := by rw [← Matrix.sum_mul,complete,Matrix.one_mul]

end Noncomputability.Graph
end

/- Noncomputability.ActivatedSupport -/
section
/-! # Simultaneous payload readouts on a Bell pair -/

noncomputable section
namespace Noncomputability.Graph
open Sharing RandomPair RealPauli Finset
open scoped Matrix Kronecker ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V : Mask.Dual (widths b) → unitary (Register (total b) 1))

theorem sector_complete :
    (∑ y, (sectorOperator L w V y)ᴴ * sectorOperator L w V y) = 1 := by
  have effect (y) : (sectorOperator L w V y)ᴴ * sectorOperator L w V y =
      payloadProjector L w y := by
    have unit : (V (flipCharacter y)).valᴴ * (V (flipCharacter y)).val = 1 :=
      (V (flipCharacter y)).property.1
    rw [sectorOperator, Matrix.conjTranspose_mul, payload_projector_adjoint, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (V (flipCharacter y)).val, unit, Matrix.one_mul,
      payload_projector_mul, if_pos rfl]
  simp_rw [effect]
  exact payload_projector_sum L w

theorem payload_complete :
    (∑ x, (payloadProjector L w x)ᴴ * payloadProjector L w x) = 1 := by
  simp only [payload_projector_adjoint, payload_projector_mul, if_true]
  exact payload_projector_sum L w

/-- The joint measurement vanishes for unequal symbols. When the symbols
agree, reading the first symbol does not further change the branch. -/
theorem activated_support
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V)
    (H K : AddSubgroup (Mask.Dual (widths b)))
    (kept : ∀ v : Word b, payload (v,0) ∈ Mask.common (widths b) H K)
    (y x : Word b) :
    let ρ := Mask.maskedBell (widths b) U V H K
    let M := sectorOperator L w V y ⊗ₖ payloadProjector L w x
    M * ρ.matrix * Mᴴ = if x = y then
      bellBranch L w V y * ρ.matrix * (bellBranch L w V y)ᴴ else 0 := by
  intro ρ M
  let B := bellBranch L w V y
  let A := B * ρ.matrix * Bᴴ
  let P (z : Word b) := (1 : Register (total b) 1) ⊗ₖ payloadProjector L w z
  have factor : M = P x * B := by
    simp only [M,P,B,bellBranch,sectorOperator,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul]
  have support : P y * A = A := bell_first_support L w U V actU actV H K kept y
  have form : M * ρ.matrix * Mᴴ = P x * A * (P x)ᴴ := by
    rw [factor,Matrix.conjTranspose_mul]
    simp only [A,Matrix.mul_assoc]
  rw [form]
  by_cases eq : x = y
  · rw [if_pos eq,eq,support]
    have adj := congrArg Matrix.conjTranspose support
    have herm : Aᴴ = A := (ρ.pos.mul_mul_conjTranspose_same B).isHermitian
    rw [Matrix.conjTranspose_mul,herm] at adj
    exact adj
  · have orth : P x * P y = 0 := by
      unfold P
      rw [← Matrix.mul_kronecker_mul, payload_projector_mul, if_neg eq, Matrix.kronecker_zero]
    rw [if_neg eq,← support,← Matrix.mul_assoc,orth,Matrix.zero_mul,Matrix.zero_mul]

end Noncomputability.Graph
end
end

/- Noncomputability.OutcomeMaps -/
section
/-! # Recording a measurement and reporting a function of its outcome -/

namespace Noncomputability.Sampling
open ReferencePurity Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768

variable {A B X Y Z : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]


theorem record_exists (M : Y → QIT.CMatrix A) (complete : ∑ y, (M y)ᴴ * M y = 1) :
    ∃ Φ : QIT.Channel A (Y × A), StoresOutcome M Φ := by
  let K (y : Y) : Matrix (Y × A) A ℂ := Matrix.of fun i j => if i.1 = y then M y i.2 j else 0
  have adj (y : Y) : (K y)ᴴ * K y = (M y)ᴴ * M y := by
    ext i j : 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem y (mem_univ _)]
    · simp [K, Matrix.mul_apply]
    · intro z _ ne
      simp [K, ne]
  let Φ : QIT.Channel A (Y × A) :=
    ⟨QIT.MatrixMap.ofKraus K, QIT.MatrixMap.ofKraus_isCompletelyPositive K,
      QIT.MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one K
        (by simp only [QIT.MatrixMap.krausAdjoint, Matrix.mul_one, adj, complete]),
      QIT.MatrixMap.ofKraus_mapsPositive K⟩
  refine ⟨Φ, ?_⟩
  intro T y z
  ext i j : 1
  change (∑ x, K x * T * (K x)ᴴ) (y,i) (z,j) = _
  rw [Matrix.sum_apply, sum_eq_single_of_mem y (mem_univ _)]
  · by_cases h : z = y
    · subst z
      simp [K, Matrix.mul_apply]
    · simp [K, Matrix.mul_apply, h, Ne.symm h]
  · intro x _ ne
    simp [K, Matrix.mul_apply, Ne.symm ne]

theorem report_exists (P : X → QIT.CMatrix B) (complete : ∑ x, (P x)ᴴ * P x = 1)
    (g : X → Z) : ∃ Ψ : QIT.Channel B Z, ReportsLabel P g Ψ := by
  let E (z : Z) := ∑ x, if g x = z then (P x)ᴴ * P x else 0
  have pos (z : Z) : (E z).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun x _ => ?_
    split
    · exact Matrix.posSemidef_conjTranspose_mul_self _
    · exact Matrix.PosSemidef.zero
  have norm : ∑ z, E z = 1 := by
    unfold E
    rw [sum_comm]
    simpa using complete
  let D : QIT.POVM Z B := ⟨E, pos, norm⟩
  refine ⟨QIT.Channel.measure D, ?_⟩
  intro T z w
  have diag : (QIT.Channel.measure D).map T =
      Matrix.diagonal (fun z => (T * E z).trace) := by
    rw [QIT.Channel.measure_map]
    simpa [D] using (Matrix.sum_single_eq_diagonal fun z => (T * E z).trace)
  rw [diag, Matrix.diagonal_apply]
  congr 1
  unfold E
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (T * _), Matrix.mul_assoc]
  · simp

end Noncomputability.Sampling
end

/- Noncomputability.Walsh -/
section
/-! # The Walsh basis and the two control distributions

Translating a word by a single bit pairs the values of every nontrivial
binary character with their negatives. This gives orthogonality in all
dimensions, including the one-dimensional register of empty words.
-/
namespace Noncomputability.Control
open Sharing Survival RealPauli Finset
open scoped Matrix ComplexOrder

private theorem character_zero {r : ℕ} (z : Word r) (hz : z ≠ 0) :
    (∑ x : Word r, sign (dot x z)) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := not_forall.mp fun h => hz (funext h)
  let e : Word r := fun j => if j = i then 1 else 0
  have he : dot e z = z i := by simp [dot, e]
  have hs : (∑ x : Word r, sign (dot (x+e) z)) = ∑ x, sign (dot x z) :=
    Equiv.sum_comp (Equiv.addRight e) (fun x => sign (dot x z))
  simp only [dot_add_left, he, sign_add, show sign (z i) = -1 by simp [sign, hi],
    mul_neg_one, sum_neg_distrib] at hs
  exact add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp hs)

private theorem walsh_pair {r : ℕ} (x i j : Word r) :
    star (walsh r x i) * walsh r x j =
      Complex.ofReal ((Fintype.card (Word r) : ℝ)⁻¹) * sign (dot x (i+j)) := by
  let a := Real.sqrt ((Fintype.card (Word r) : ℝ)⁻¹)
  have sq : a * a = (Fintype.card (Word r) : ℝ)⁻¹ := Real.mul_self_sqrt (by positivity)
  unfold walsh
  rw [star_mul, sign_star, Complex.star_def, Complex.conj_ofReal, dot_add, sign_add]
  conv_rhs => rw [← sq, Complex.ofReal_mul]
  unfold a
  ac_rfl

/-- Walsh columns form an orthonormal basis. -/
theorem walsh_unitary (r : ℕ) : (walsh r)ᴴ * walsh r = 1 := by
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, walsh_pair,
    ← mul_sum, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [word_add_self]
    simp [dot]
  · have ne : i + j ≠ 0 := fun e => h (add_right_cancel (e.trans (word_add_self j).symm))
    rw [character_zero _ ne, mul_zero, if_neg h]

/-- The computational and Walsh measurements are mutually unbiased. -/
theorem walsh_flat (r : ℕ) (i j : Word r) :
    Complex.normSq (walsh r i j) = (Fintype.card (Word r) : ℝ)⁻¹ := by
  have h := walsh_pair i j j
  rw [word_add_self, show dot i 0 = 0 by simp [dot], sign_zero, mul_one] at h
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, ← Complex.star_def, mul_comm]
  exact h

variable {D : Type} [Fintype D] [DecidableEq D]

theorem diag_prob (ρ : QIT.State D) :
    (∀ i, 0 ≤ (ρ.matrix i i).re) ∧ (∑ i, (ρ.matrix i i).re) = 1 := by
  refine ⟨fun i => (Complex.nonneg_iff.mp (ρ.pos.diag_nonneg (i := i))).1, ?_⟩
  rw [← Complex.re_sum]
  change ρ.matrix.trace.re = 1
  rw [ρ.trace_eq_one, Complex.one_re]

theorem other_prob (ρ : QIT.State D) (U : Matrix D D ℂ) (hU : Uᴴ * U = 1) :
    (∀ i, 0 ≤ ((U * ρ.matrix * Uᴴ) i i).re) ∧ (∑ i, ((U * ρ.matrix * Uᴴ) i i).re) = 1 := by
  have tr : (U * ρ.matrix * Uᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, ρ.trace_eq_one]
  exact diag_prob ⟨_, ρ.pos.mul_mul_conjTranspose_same U, tr⟩

end Noncomputability.Control
end

/- Noncomputability.GatePauli -/
section
/-! # Pauli shifts and phases in each control basis -/

namespace Noncomputability.Control
open RealPauli Survival Sharing
open scoped Matrix

variable {r : ℕ}

theorem gate_unitary (r : ℕ) (a : Bool) : (basisGate r a)ᴴ * basisGate r a = 1 := by
  cases a <;> simp [basisGate, walsh_unitary]

theorem gate_columns (a : Bool) (i j : Word r) :
    ∑ t, star (basisGate r a t i) * basisGate r a t j = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrArg (fun M : Matrix (Word r) (Word r) ℂ => M i j) (gate_unitary r a)

theorem gate_rows (a : Bool) (t u : Word r) :
    ∑ i, basisGate r a t i * star (basisGate r a u i) = if t = u then 1 else 0 := by
  have h : basisGate r a * (basisGate r a)ᴴ = 1 := mul_eq_one_comm.mp (gate_unitary r a)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrArg (fun M : Matrix (Word r) (Word r) ℂ => M t u) h

/-- The computational basis evaluates the phase at the unshifted input.
In the Walsh basis the shift and phase exchange roles. -/
theorem gate_intertwine (a : Bool) (p q t z : Word r) :
    basisGate r a t (z+p) * sign (dot q z) =
      sign (dot (if a then q else p) t + (if a then dot q p else 0)) *
        basisGate r a (t + (if a then p else q)) z := by
  cases a
  · change walsh r t (z+p) * sign (dot q z) =
      sign (dot p t + 0) * walsh r (t+q) z
    simp only [walsh, dot_add, dot_add_left, Graph.dot_symm t p, add_zero, sign_add]
    ac_rfl
  · change (1 : Matrix (Word r) (Word r) ℂ) t (z+p) * sign (dot q z) =
      sign (dot q t + dot q p) * (1 : Matrix (Word r) (Word r) ℂ) (t+p) z
    have eq : t+p = z ↔ t = z+p := by
      constructor <;> intro h
      · rw [← h, add_assoc, word_add_self, add_zero]
      · rw [h, add_assoc, word_add_self, add_zero]
    rw [Matrix.one_apply, Matrix.one_apply, ← dot_add]
    by_cases h : t = z+p
    · rw [if_pos h, if_pos (eq.mpr h), eq.mpr h, one_mul, mul_one]
    · rw [if_neg h, if_neg (mt eq.mp h), zero_mul, mul_zero]

end Noncomputability.Control
end

/- Noncomputability.GateArray -/
section
/-! # Orthogonality and Pauli action for arrays with independent basis choices -/

namespace Noncomputability.Control
open RealPauli Survival Sharing Finset
open scoped Matrix

variable {K : Type} [Fintype K] {r : ℕ}

theorem array_sign (f : K → ZMod 2) : sign (∑ k, f k) = ∏ k, sign (f k) := by
  classical
  induction (univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, sign_add, ih]

theorem array_intertwine (a : K → Bool) (p q t z : K → Word r) :
    gateArray r a t (z+p) * sign (∑ i, dot (q i) (z i)) =
      sign (∑ i, (dot (if a i then q i else p i) (t i) + (if a i then dot (q i) (p i) else 0))) *
        gateArray r a (t + fun i => if a i then p i else q i) z := by
  rw [array_sign, array_sign, gateArray, gateArray, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => gate_intertwine (a i) (p i) (q i) (t i) (z i)

variable [DecidableEq K]

theorem array_columns (a : K → Bool) (x y : K → Word r) :
    ∑ t, star (gateArray r a t x) * gateArray r a t y = if x = y then 1 else 0 := by
  simp only [gateArray, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : K) (t : Word r) =>
    star (basisGate r (a i) t (x i)) * basisGate r (a i) t (y i))]
  simp only [gate_columns]
  simp [Fintype.prod_ite_zero, funext_iff]

theorem array_rows (a : K → Bool) (t u : K → Word r) :
    ∑ z, gateArray r a t z * star (gateArray r a u z) = if t = u then 1 else 0 := by
  simp only [gateArray, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : K) (z : Word r) =>
    basisGate r (a i) (t i) z * star (basisGate r (a i) (u i) z))]
  simp only [gate_rows]
  simp [Fintype.prod_ite_zero, funext_iff]

theorem array_unitary (r : ℕ) (a : K → Bool) : (gateArray r a)ᴴ * gateArray r a = 1 := by
  ext x y : 1
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact array_columns a x y

end Noncomputability.Control
end

/- Noncomputability.ArrayFactors -/
section
/-! # Factorization of the array measurement over ports -/

namespace Noncomputability.Layout.Ports
open Graph RealPauli ReferencePurity Control Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

theorem array_factors {b n : ℕ} (C : Ports b) (y : Survival.Rows b n)
    (u v : Survival.Rows (Graph.total b) n) :
    C.arrayProjector y (Mask.flatRows (Graph.total b) n u) (Mask.flatRows (Graph.total b) n v) =
      ∏ i, Graph.payloadProjector C.control C.helper (y i) (fun _ => u i) (fun _ => v i) := by
  have factor (x : Survival.Rows b n) :
      W (Control.payloadMap C.control C.helper n (x,0))
        (Mask.flatRows (Graph.total b) n u) (Mask.flatRows (Graph.total b) n v) =
      ∏ i, W (Graph.physical C.control C.helper (Graph.payload (x i,0)))
        (fun _ => u i) (fun _ => v i) := by
    change W (Mask.flatEquiv (widths b) (physical C.control C.helper) n
      (Control.payloadArray b n (x,0))) _ _ = _
    rw [Mask.flat_W, Mask.port_w]
    refine prod_congr rfl fun j _ => ?_
    have labels : (fun i => Control.payloadArray b n (x,0) (j,i)) =
        Graph.payload (x j,0) := by
      funext i
      rcases i with ((i|i)|⟨⟩)
      · rfl
      · rfl
      · exact (Graph.join b).symm_apply_apply (x j,0) |>.symm
    rw [labels]
    rfl
  have weight : (Fintype.card (Survival.Rows b n) : ℂ)⁻¹ =
      ∏ _ : Fin n, (Fintype.card (Sharing.Word b) : ℂ)⁻¹ := by
    simp only [Survival.Rows, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
  simp only [arrayProjector, Graph.payloadProjector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [prod_mul_distrib, Fintype.prod_sum, weight]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [factor, Survival.parity, Control.array_sign, prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => congrArg RealPauli.sign (Graph.dot_symm _ _)

end Noncomputability.Layout.Ports
end

/- Noncomputability.PortOutcome -/
section
/-! # Single-port factors of the joint measurement and its readout -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity
open scoped Matrix Kronecker

variable {m k b n : ℕ}

theorem atom_factors (C : Ports b) (z : Arrays b n) (u v : PortWord b n × PortWord b n) :
    jointEffect C z u v =
      ∏ i, atomEffect C (symbols b n z i) (atoms b n u i) (atoms b n v i) := by
  have part (y : Rows b n) (a d : PortWord b n) :
      C.arrayProjector y a d =
        ∏ i, payloadProjector C.control C.helper (y i)
          (portRows b n a i) (portRows b n d i) := by
    let e := Mask.flatRows (Graph.total b) n
    have h := C.array_factors y (e.symm a) (e.symm d)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    exact h
  simp only [jointEffect, atomEffect, Matrix.kroneckerMap_apply, part, prod_mul_distrib]
  rfl

theorem report_readout (z : Arrays b n) (w : Tape m k b n) :
    ((w,(reportOn w.1 w.2.1 z).1),(reportOn w.1 w.2.1 z).2) = readout (pack (z,w)) := by
  have mem (s : Seeds b n) (i : Fin n) :
      i ∈ held s ↔ (s i).1 = .inr () := by
    rw [held, mem_filter, and_iff_right (mem_univ _)]
  have table (s : Seed b n) : (seedMark s).1.2 = s.2.1 := by
    rcases h : s.1 with (_ | (_ | _)) | ⟨⟩ <;> simp [seedMark, h]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_ <;> funext i <;>
    simp only [reportOn, reportAt, letter, symbols, pairRows, Equiv.coe_fn_mk,
      Equiv.refl_apply, readout, pack, rawPair, message, markPlan, marks, clear, retain,
      mem, table]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ReadMoments -/
section
/-! # Operator-valued moments of the first payload measurement -/

namespace Noncomputability.Layout.Ports
open Graph RealPauli ReferencePurity Control Survival Finset
open scoped Matrix Kronecker

private theorem rotated_entry {A B D : Type} [Fintype B] [DecidableEq B] [Fintype D]
    (P : D ≃ A) (U : Matrix D D ℂ) (ρ : Matrix (A × B) (A × B) ℂ)
    (i j : B) (a c : D) :
    let L := U ⊗ₖ (1 : Matrix B B ℂ)
    let R := P.prodCongr (Equiv.refl B)
    let X := ρ.submatrix (fun x => (x,i)) (fun x => (x,j))
    block (L * ρ.submatrix R R * Lᴴ) a c i j = (U * X.submatrix P P * Uᴴ) a c := by
  intro L R X
  unfold L
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp [block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, R, X]

private theorem sector_trace {A I J : Type} [Fintype A] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (P : I × J ≃ A) (U : unitary (Matrix (I × J) (I × J) ℂ))
    (X O : Matrix A A ℂ) (f : I → ℂ)
    (diag : U.val * O.submatrix P P * U.valᴴ = Matrix.diagonal f ⊗ₖ (1 : Matrix J J ℂ)) :
    (X * O).trace = ∑ x, f x * ∑ j : J, (U.val * X.submatrix P P * U.valᴴ) (x,j) (x,j) := by
  have unit : U.valᴴ * U.val = 1 := U.property.1
  have rotate : (X * O).trace = ((U.val * X.submatrix P P * U.valᴴ) *
      (Matrix.diagonal f ⊗ₖ (1 : Matrix J J ℂ))).trace := by
    rw [← diag]
    have prod : U.val * X.submatrix P P * U.valᴴ * (U.val * O.submatrix P P * U.valᴴ) =
        U.val * (X.submatrix P P * (U.valᴴ * U.val) * O.submatrix P P) * U.valᴴ := by
      simp only [Matrix.mul_assoc]
    rw [prod, unit, Matrix.mul_one, Matrix.trace_mul_cycle, unit, Matrix.one_mul,
      Matrix.submatrix_mul_equiv]
    exact (P.sum_comp fun z => (X * O) z z).symm
  rw [rotate, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_diagonal,
    mul_one, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- Each Fourier coefficient of the weighted conditional matrices is
the corresponding payload observable evaluated against the joint state.
The identity holds entrywise, including off-diagonal reference entries. -/
theorem read_moments {b n : ℕ} (C : Ports b) (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Rows b n) (PortWord b n)) (read : C.Reads ρ E) (v : Rows b n) :
    coeff (ρ.reindex (Equiv.prodComm _ _)).matrix (W (payloadMap C.control C.helper n (v,0))) =
      ∑ x, sign (parity (v,x)) • ((E.probs x : ℝ) • (E.states x).matrix) := by
  obtain ⟨J, fJ, dJ, _, P, U, basis, blocks⟩ := read.2.2
  dsimp only at blocks
  ext i j : 1
  let X := ρ.matrix.submatrix (fun x => (x,i)) (fun x => (x,j))
  refine (sector_trace P U X _ _ (basis v)).trans ?_
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [blocks, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  exact congrArg (sign (parity (v,x)) * ·) (sum_congr rfl fun a _ =>
    (rotated_entry P U.val ρ.matrix i j (x,a) (x,a)).symm)

end Noncomputability.Layout.Ports
end

/- Noncomputability.GroupCharacters -/
section
/-! # Grouping matrix-valued character sums by a reported label -/

namespace Noncomputability.Control
open Survival RealPauli Finset

variable {b k : ℕ} {I X M Q : Type} [Fintype I] [Fintype X] [DecidableEq M]

/-- Orthogonality of binary characters on a full tuple of words. -/
theorem character_orthogonal (y z : Rows b k) :
    (∑ v : Rows b k, sign (parity (v,y)) * sign (parity (v,z))) =
      if z = y then (Fintype.card (Rows b k) : ℂ) else 0 := by
  by_cases h : z = y
  · subst z
    simp
  have ne : (0, y + z) ≠ (0 : Label b k) := by
    intro e
    have yz : y + z = 0 := congrArg Prod.snd e
    have yy : y + y = 0 := funext fun _ => Sharing.word_add_self _
    exact h (add_left_cancel (yz.trans yy.symm))
  have add (v : Rows b k) : parity (y+z,v) = parity (v,y) + parity (v,z) := by
    simp [parity, dot, mul_add, sum_add_distrib, mul_comm]
  rw [if_neg h]
  simpa only [Matrix.trace, Matrix.diag_apply, W_apply, add_zero, if_true, add, sign_add]
    using W_trace_zero (0, y + z) ne

/-- Fourier inversion of matrix-valued weights, allowing repeated labels. -/
theorem character_fiber (l : I → Rows b k) (A : I → Matrix Q Q ℂ) (y : Rows b k) :
    (∑ v, sign (parity (v,y)) • (∑ i, sign (parity (v,l i)) • A i)) =
      (Fintype.card (Rows b k) : ℂ) • (∑ i, if l i = y then A i else 0) := by
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_smul, character_orthogonal]
  by_cases h : l i = y <;> simp [h]

private theorem regroup (l : I → Rows b k) (A : I → Matrix Q Q ℂ)
    (h : Rows b k → M) (m : M) :
    (∑ i, if h (l i) = m then A i else 0) =
      ∑ y, if h y = m then (∑ i, if l i = y then A i else 0) else 0 := by
  simp only [ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (l i)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- Matching all characters determines the sum in each common reported
class, even if the two descriptions have different multiplicities. -/
theorem group_characters (l : I → Rows b k) (r : X → Rows b k)
    (A : I → Matrix Q Q ℂ) (B : X → Matrix Q Q ℂ)
    (agree : ∀ v : Rows b k,
      (∑ i, sign (parity (v,l i)) • A i) = ∑ x, sign (parity (v,r x)) • B x)
    (f : I → M) (g : X → M) (compat : ∀ i x, l i = r x → f i = g x)
    (hl : Function.Surjective l) (hr : Function.Surjective r) (m : M) :
    (∑ i, if f i = m then A i else 0) = ∑ x, if g x = m then B x else 0 := by
  choose a ha using hl
  let h (y : Rows b k) := f (a y)
  have hg (x : X) : g x = h (r x) := (compat _ x (ha _)).symm
  have hf (i : I) : f i = h (l i) := by
    obtain ⟨x,hx⟩ := hr (l i)
    exact (compat i x hx.symm).trans ((hg x).trans (congrArg h hx))
  simp only [hf, hg]
  rw [regroup l A h m, regroup r B h m]
  refine sum_congr rfl fun y _ => ?_
  have same := character_fiber l A y
  simp only [agree] at same
  rw [character_fiber] at same
  have nz : (Fintype.card (Rows b k) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eq := congrArg (fun Z : Matrix Q Q ℂ => (Fintype.card (Rows b k) : ℂ)⁻¹ • Z) same
  simp only [inv_smul_smul₀ nz] at eq
  rw [eq]

end Noncomputability.Control
end

/- Noncomputability.ArrayProjector -/
section
/-! # Born probabilities and conditional operators for arbitrary inputs -/

namespace Noncomputability.Layout.Ports
open Graph RealPauli ReferencePurity Control Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ} (C : Ports b)

theorem outcome_trace (ρ : QIT.State (PortWord b n)) (y : Survival.Rows b n) :
    C.outcomes ρ y = (ρ.matrix * C.arrayProjector y).trace.re := by
  simp only [outcomes, moment, arrayProjector, Matrix.mul_smul, Matrix.mul_sum,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, div_eq_inv_mul]

variable (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))

theorem read_effect (read : C.Reads ρ E) (x : Survival.Rows b n) :
    coeff (ρ.reindex (Equiv.prodComm _ _)).matrix (C.arrayProjector x) =
      (E.probs x : ℝ) • (E.states x).matrix := by
  let M := (ρ.reindex (Equiv.prodComm _ _)).matrix
  have dist : coeff M (C.arrayProjector x) =
      (Fintype.card (Survival.Rows b n) : ℂ)⁻¹ •
        ∑ v, sign (Survival.parity (v,x)) •
          coeff M (W (Control.payloadMap C.control C.helper n (v,0))) := by
    ext i j : 1
    simp only [coeff, arrayProjector, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.trace_smul, Matrix.sum_apply, Matrix.smul_apply]
  have inv := character_fiber (fun z : Survival.Rows b n => z)
    (fun z => (E.probs z : ℝ) • (E.states z).matrix) x
  have nz : (Fintype.card (Survival.Rows b n) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [dist]
  simp only [M, C.read_moments ρ E read, inv, Fintype.sum_ite_eq', inv_smul_smul₀ nz]

private theorem trace_product {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (σ : QIT.State (A × B))
    (P : Matrix A A ℂ) (Q : Matrix B B ℂ) :
    (σ.matrix * (P ⊗ₖ Q)).trace =
      (coeff (σ.reindex (Equiv.prodComm _ _)).matrix P * Q).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, coeff, block, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

theorem joint_trace (read : C.Reads ρ E) (x y : Survival.Rows b n) :
    C.arrayLaw E x y = (ρ.matrix * (C.arrayProjector x ⊗ₖ C.arrayProjector y)).trace.re := by
  rw [trace_product, C.read_effect ρ E read, arrayLaw, C.outcome_trace,
    Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

end Noncomputability.Layout.Ports
end

/- Noncomputability.SiteQuery -/
section
/-! # The query law on arbitrary states of the entire input block -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Layout Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {m k b n : ℕ}

open scoped Matrix Kronecker

private theorem read_pair (C : Ports b) :
    ∃ Λ : QIT.Channel (Pair b) (Symbols b), ∀ i j z,
      Λ.map (Matrix.single i j 1) z z = atomEffect C z j i := by
  let P := Graph.payloadProjector C.control C.helper
  obtain ⟨Ψ, report⟩ := report_exists P (Graph.payload_complete C.control C.helper) id
  have unit (i j : Atom b) (x : Word b) :
      Ψ.map (Matrix.single i j 1) x x = P x j i := by
    have sq : (P x)ᴴ * P x = P x := by
      simp only [P, Graph.payload_projector_adjoint, Graph.payload_projector_mul, if_true]
    rw [report, if_pos rfl]
    simp only [id, Fintype.sum_ite_eq']
    rw [Matrix.trace_mul_cycle, sq, Matrix.trace_mul_comm, Matrix.trace_single_mul, one_smul]
  refine ⟨Ψ.prod Ψ, ?_⟩
  rintro ⟨i,i'⟩ ⟨j,j'⟩ ⟨x,y⟩
  rw [QIT.single_prod_eq_kronecker_single, QIT.Channel.prod_map_kronecker]
  exact congrArg₂ (· * ·) (unit i j x) (unit i' j' y)

private theorem diagonal_fibres {I A Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype Z]
    (a : I ≃ A) (M : QIT.Channel A Y) (P : Z → QIT.CMatrix I) (f : Z → Y)
    (ρ : QIT.State I) (y : Y)
    (units : ∀ i j, M.map (Matrix.single (a i) (a j) 1) y y =
      ∑ z, if f z = y then P z j i else 0) :
    ((M.applyState (ρ.reindex a)).matrix y y).re =
      law (fun z => (ρ.matrix * P z).trace.re) f y := by
  have entry : (M.applyState (ρ.reindex a)).matrix y y =
      ∑ i, ∑ j, ρ.matrix i j * ∑ z, if f z = y then P z j i else 0 := by
    change M.map (ρ.reindex a).matrix y y = _
    rw [QIT.MatrixMap.map_eq_sum_single]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    symm
    refine Fintype.sum_equiv a _ _ fun i => Fintype.sum_equiv a _ _ fun j => ?_
    rw [units]
    simp
  rw [entry, law]
  simp only [mul_sum, Complex.re_sum]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : f z = y <;>
    simp [hz, Matrix.trace, Matrix.mul_apply, Complex.re_sum]

theorem query_rule_exists (C : Ports b) (T : PermutationTest)
    (reps : Fin T.queries → Option (Fin k)) :
    ∃ M, QueryRule C T reps M := by
  obtain ⟨Λ, unit⟩ := read_pair C
  obtain ⟨Δ, across⟩ := across_exists (fun _ : Fin k => Λ)
  let label := queryBits (b := b) T reps
  let Ψ := QIT.Channel.prepare fun x => QIT.Classical.basisState (label x)
  refine ⟨Ψ.comp Δ, ?_⟩
  intro i j u v
  change Ψ.map (Δ.map (Matrix.single i j 1)) u v = _
  unfold Across at across
  simp only [Ψ, QIT.Channel.prepare_map, Matrix.sum_apply, Matrix.smul_apply,
    QIT.Classical.basisState_matrix, Matrix.single_apply, across, unit]
  by_cases h : u = v
  · subst v
    rw [if_pos rfl]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : queryBits T reps x = u <;> simp [label, hx]
  · rw [if_neg h]
    refine sum_eq_zero fun x _ => ?_
    have ne : ¬(label x = u ∧ label x = v) := fun t => h (t.1.symm.trans t.2)
    simp [ne]

theorem query_units (C : Ports b) (T : PermutationTest)
    (reps : Fin T.queries → Option (Fin k)) (e : Repair.Port m (Fin k) ≃ Fin n)
    (M : QIT.Channel (SiteInput b k) (Fin T.queries → Bool)) (rule : QueryRule C T reps M)
    (M' : QIT.Channel (Fin (m+1) → SiteInput b k) (Fin (m+1) → Fin T.queries → Bool))
    (across : Across (fun _ => M) M')
    (i j : PortWord b n × PortWord b n) (y : Fin (m+1) → Fin T.queries → Bool) :
    M'.map (Matrix.single (groupInput e i) (groupInput e j) 1) y y =
      ∑ z : Arrays b n, if (fun v => Repair.readBits T reps (agrees e z) v) = y then
        jointEffect C z j i else 0 := by
  rw [across]
  unfold QueryRule at rule
  simp only [rule, if_true]
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (groupSymbols e) _ _ fun z => ?_
  rw [Fintype.prod_ite_zero, atom_factors, ← e.prod_comp, Fintype.prod_prod_type]
  simp only [funext_iff]
  rfl

theorem query_law (C : Ports b) (T : PermutationTest)
    (reps : Fin T.queries → Option (Fin k)) (e : Repair.Port m (Fin k) ≃ Fin n)
    (M : QIT.Channel (SiteInput b k) (Fin T.queries → Bool)) (rule : QueryRule C T reps M)
    (M' : QIT.Channel (Fin (m+1) → SiteInput b k) (Fin (m+1) → Fin T.queries → Bool))
    (across : Across (fun _ => M) M')
    (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Rows b n) (PortWord b n)) (read : C.Reads ρ E)
    (y : Fin (m+1) → Fin T.queries → Bool) :
    ((M'.applyState (ρ.reindex (groupInput e))).matrix y y).re =
      law (jointLaw C E) (fun z v => Repair.readBits T reps (agrees e z) v) y := by
  have born : jointLaw C E = fun z => (ρ.matrix * jointEffect C z).trace.re :=
    funext fun z => C.joint_trace ρ E read z.1 z.2
  rw [born]
  exact diagonal_fibres (groupInput e) M' (jointEffect C)
    (fun z v => Repair.readBits T reps (agrees e z) v) ρ y
    (fun i j => query_units C T reps e M rule M' across i j y)

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ReportPadding -/
section
/-! # Adding unused coordinates to a report -/

namespace Noncomputability.Sampling
open ReferencePurity Finset
open scoped Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {A Z B : Type} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]
    [Fintype B] [DecidableEq B]

theorem blank_report (z : Z) (N : QIT.Channel A B) :
    ∃ Φ : QIT.Channel A (Z × B), ∀ (X : QIT.CMatrix A) (i j : Z),
      block (Φ.map X) i j = if i = z ∧ j = z then N.map X else 0 := by
  let V := QIT.ReferenceIsometry.ofInjective (fun a : B => (z,a))
    (fun _ _ h => congrArg Prod.snd h)
  refine ⟨(QIT.Channel.ofReferenceIsometry V).comp N, ?_⟩
  intro X i j
  change block (QIT.MatrixMap.ofReferenceIsometry V (N.map X)) i j = _
  rw [QIT.MatrixMap.ofReferenceIsometry_apply]
  ext a c : 1
  simp only [block, Matrix.mul_apply, Matrix.conjTranspose_apply]
  by_cases hi : i = z <;> by_cases hj : j = z <;>
    simp [V, QIT.ReferenceIsometry.ofInjective, hi, hj]

theorem padded_report (N : QIT.Channel A Z) (χ : QIT.State B) :
    ∃ Φ : QIT.Channel A (Z × B), ∀ (X : QIT.CMatrix A) (i j : Z),
      block (Φ.map X) i j = (N.map X i j) • χ.matrix := by
  let e := (Equiv.prodUnique A Unit).symm
  let P := QIT.Channel.prepare (fun _ : Unit => χ)
  refine ⟨(N.prod P).comp (QIT.Channel.reindex e), ?_⟩
  intro X i j
  have unit : (QIT.Channel.reindex e).map X = Matrix.kronecker X (1 : QIT.CMatrix Unit) := by
    ext ⟨a,⟨⟩⟩ ⟨c,⟨⟩⟩ : 1
    simp only [QIT.Channel.reindex, QIT.MatrixMap.ofReferenceIsometry_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp [QIT.ReferenceIsometry.ofEquiv, e, Matrix.kronecker, Matrix.kroneckerMap_apply]
  have state : P.map 1 = χ.matrix := by simp [P, QIT.Channel.prepare_map]
  change block ((N.prod P).map ((QIT.Channel.reindex e).map X)) i j = _
  rw [unit, QIT.Channel.prod_map_kronecker, state]
  rfl

theorem widen_report {I : Type} [Fintype I] [DecidableEq I] (f : I ↪ Z)
    (N : QIT.Channel A (I × B)) :
    ∃ Φ : QIT.Channel A (Z × B), ∀ (X : QIT.CMatrix A) (z z' : Z),
      block (Φ.map X) z z' =
        ∑ i, ∑ j, if f i = z ∧ f j = z' then block (N.map X) i j else 0 := by
  let V := QIT.ReferenceIsometry.ofInjective f f.injective
  refine ⟨((QIT.Channel.ofReferenceIsometry V).prod (QIT.Channel.idChannel B)).comp N, ?_⟩
  intro X z z'
  change block (QIT.MatrixMap.kron (QIT.MatrixMap.ofReferenceIsometry V)
    (QIT.Channel.idChannel B).map (N.map X)) z z' = _
  rw [QIT.MatrixMap.kron_ofReferenceIsometry_idChannel_apply_eq_applyMatrixLeft]
  ext a c : 1
  simp only [block, QIT.ReferenceIsometry.applyMatrix, Matrix.mul_apply,
    sum_mul, Matrix.sum_apply, Matrix.conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [@eq_comm Z (f i) z, @eq_comm Z (f j) z']
  by_cases hi : z = f i <;> by_cases hj : z' = f j <;>
    simp [V, QIT.ReferenceIsometry.ofInjective, Matrix.conjTranspose_apply,
      QIT.ReferenceIsometry.targetBlock, block, hi, hj]

end Noncomputability.Sampling
end

/- Noncomputability.PaddedBranch -/
section
/-! # Unused coordinates in a branch of the replacement channel -/

namespace Noncomputability.Sampling
open Sharing Finset
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

theorem padded_exists {W : ℕ} (d : D) (Q : QIT.Channel A D) (R : QIT.Channel A (Word W)) :
    ∃ F, Padded d Q R F := by
  obtain ⟨U,hU⟩ := padded_report Q (QIT.Classical.basisState (0 : Word W))
  obtain ⟨V,hV⟩ := blank_report d R
  refine ⟨fun b => if b then V else U, ?_, ?_⟩
  · rintro i j ⟨a,x⟩ ⟨c,y⟩
    have h := congrFun (congrFun (hU (Matrix.single i j 1) a c) x) y
    simpa [ReferencePurity.block, QIT.Classical.basisState_matrix, Matrix.single_apply,
      eq_comm] using h
  · rintro i j ⟨a,x⟩ ⟨c,y⟩
    have h := congrFun (congrFun (hV (Matrix.single i j 1) a c) x) y
    by_cases eq : a = d ∧ c = d <;> simpa [ReferencePurity.block, eq] using h

private theorem basis_bits {B : Type} [Fintype B] [DecidableEq B] (z : B) :
    (QIT.Classical.basisState z).vonNeumann = 0 := by
  let p := fun x => if z = x then (1:ℝ) else 0
  have diag : (QIT.Classical.basisState z).matrix =
      Matrix.diagonal (fun i => (p i : ℂ)) := by
    ext i j : 1
    rw [QIT.Classical.basisState_matrix, Matrix.single_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      by_cases e : z = i <;> simp [p,e]
    · exact (if_neg (fun e => h (e.1.symm.trans e.2))).trans (if_neg h).symm
  rw [QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ p diag]
  have entry (i : B) : QIT.xlog2 (p i) = 0 := by
    by_cases h : z = i <;> simp [p,h,QIT.xlog2,QIT.log2]
  simp only [entry, sum_const_zero, neg_zero]

/-- Verify the padded channel on matrix units before extending to a joint input. -/
private theorem discard_padding {B U V : Type} [Fintype B] [DecidableEq B]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (e : A ≃ U) (g : B ≃ V × D) (z : D) (L : QIT.Channel A B) (N : QIT.Channel U V)
    (ρ : QIT.State A)
    (entry : ∀ (i j : A) (u v : B), L.map (Matrix.single i j 1) u v =
      N.map (Matrix.single (e i) (e j) 1) (g u).1 (g v).1 *
        (QIT.Classical.basisState z).matrix (g u).2 (g v).2) :
    (L.applyState ρ).vonNeumann = (N.applyState (ρ.reindex e)).vonNeumann := by
  have output : L.applyState ρ =
      ((N.applyState (ρ.reindex e)).prod (QIT.Classical.basisState z)).reindex g.symm := by
    apply QIT.State.ext
    ext u v : 1
    change L.map ρ.matrix u v = N.map (ρ.reindex e).matrix (g u).1 (g v).1 *
      (QIT.Classical.basisState z).matrix (g u).2 (g v).2
    rw [QIT.MatrixMap.map_eq_sum_single L.map, QIT.MatrixMap.map_eq_sum_single N.map]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul]
    refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
    rw [entry, QIT.State.reindex_matrix, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_assoc]
  rw [output, QIT.State.vonNeumann_reindex, QIT.State.vonNeumann_prod, basis_bits, add_zero]

private def splitPaddedOutput {n W : ℕ} (D : Type) (s : Finset (Fin n)) :
    (Fin n → D × Word W) ≃ ((↥s → Word W) × (↥(sᶜ) → D)) ×
      (↥s → D) × (↥(sᶜ) → Word W) where
  toFun u := ((fun i => (u i).2,fun j => (u j).1),fun i => (u i).1,fun j => (u j).2)
  invFun y i := if hi : i ∈ s then (y.2.1 ⟨i,hi⟩,y.1.1 ⟨i,hi⟩)
      else (y.1.2 ⟨i,mem_compl.mpr hi⟩,y.2.2 ⟨i,mem_compl.mpr hi⟩)
  left_inv u := by funext i; by_cases h : i ∈ s <;> simp [h]
  right_inv y := by
    apply Prod.ext <;> apply Prod.ext <;> funext i
    · simp [i.property]
    · simp [mem_compl.mp i.property]
    · simp [i.property]
    · simp [mem_compl.mp i.property]

/-- At every choice of sites, removing the fixed coordinates leaves the
joint output entropy unchanged, even on an entangled input. -/
theorem padded_entropy {n W : ℕ} {d : D} {Q : QIT.Channel A D} {R : QIT.Channel A (Word W)}
    {F : Bool → QIT.Channel A (D × Word W)} (p : Padded d Q R F) (w : Fin n → Bool)
    (L : QIT.Channel (Fin n → A) (Fin n → D × Word W)) (hl : Across (fun i => F (w i)) L)
    (X : QIT.Channel (↥(selectedSites w) → A) (↥(selectedSites w) → Word W))
    (hx : Across (fun _ => R) X)
    (Y : QIT.Channel (↥((selectedSites w)ᶜ) → A) (↥((selectedSites w)ᶜ) → D))
    (hy : Across (fun _ => Q) Y) (ρ : QIT.State (Fin n → A)) :
    (L.applyState ρ).vonNeumann =
      ((X.prod Y).applyState (ρ.reindex (Cyclic.cut A (selectedSites w)))).vonNeumann := by
  let s := selectedSites w
  have yes (k : ↥s) : w k = true := (mem_filter.mp k.property).2
  have no (k : ↥(sᶜ)) : w k = false := by
    have h := mem_compl.mp k.property
    simpa [s, selectedSites] using h
  refine discard_padding (Cyclic.cut A s) (splitPaddedOutput (W := W) D s)
    ((fun _ => d),0) L (X.prod Y) ρ ?_
  intro i j u v
  let on (i : Fin n → A) : ↥s → A := fun k => i k
  let off (i : Fin n → A) : ↥(sᶜ) → A := fun k => i k
  let live (u : Fin n → D × Word W) :=
    ((fun k : ↥s => (u k).2),fun k : ↥(sᶜ) => (u k).1)
  let idle (u : Fin n → D × Word W) :=
    ((fun k : ↥s => (u k).1),fun k : ↥(sᶜ) => (u k).2)
  change _ = (X.prod Y).map (Matrix.single (on i,off i) (on j,off j) 1) (live u) (live v) *
    (QIT.Classical.basisState ((fun _ => d),0)).matrix (idle u) (idle v)
  rw [hl i j u v, ← prod_mul_prod_compl s, ← prod_coe_sort s, ← prod_coe_sort sᶜ,
    QIT.single_prod_eq_kronecker_single]
  erw [QIT.Channel.prod_map_kronecker X Y (Matrix.single (on i) (on j) 1)
    (Matrix.single (off i) (off j) 1)]
  rw [Matrix.kronecker, Matrix.kroneckerMap_apply, hx (on i) (on j), hy (off i) (off j),
    QIT.Classical.basisState_matrix, Matrix.single_apply]
  simp only [yes, no, p.1, p.2, Fintype.prod_ite_zero, forall_and, idle, live, on, off,
    Prod.mk.injEq, funext_iff, Pi.zero_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    mul_one, ← ite_and]
  apply if_congr _ rfl rfl
  simp only [eq_comm, and_assoc, and_left_comm, and_comm]

end Noncomputability.Sampling
end

/- Noncomputability.PartialOutput -/
section
namespace Noncomputability.Sampling
open Finset Control
open scoped Classical Matrix Kronecker
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {I A B C D E : Type}
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

private theorem id_comp_map (Φ : QIT.Channel A B) :
    (QIT.Channel.idChannel B).map.comp Φ.map = Φ.map := by
  ext X i j
  simp [QIT.Channel.idChannel, QIT.MatrixMap.ofKraus]

private theorem map_comp_id (Φ : QIT.Channel A B) :
    Φ.map.comp (QIT.Channel.idChannel A).map = Φ.map := by
  ext X i j
  simp [QIT.Channel.idChannel, QIT.MatrixMap.ofKraus]

theorem cut_law (s : Finset I) (θ : QIT.State (I → A)) {Ω : Type} [Fintype Ω]
    (q : Ω → ℝ) (f : Ω → I → A) (diag : ∀ y, (θ.matrix y y).re = law q f y)
    (y : ↥s → A) :
    (((θ.reindex (Cyclic.cut A s)).marginalA).matrix y y).re =
      law q (fun z (i : ↥s) => f z i.val) y := by
  let e := Cyclic.cut A s
  change (∑ w : Cyclic.Words A sᶜ, θ.matrix (e.symm (y,w)) (e.symm (y,w))).re = _
  simp only [Complex.re_sum, diag, law]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [Equiv.eq_symm_apply, Prod.ext_iff]
  change (∑ w : Cyclic.Words A sᶜ,
    if (e (f z)).1 = y ∧ (e (f z)).2 = w then q z else 0) =
    if (e (f z)).1 = y then q z else 0
  by_cases h : (e (f z)).1 = y <;> simp [h]

theorem left_after_right (X : QIT.Channel A B) (Y : QIT.Channel C D)
    (ρ : QIT.State (A × C)) :
    (X.prod (QIT.Channel.idChannel D)).applyState (((QIT.Channel.idChannel A).prod Y).applyState ρ) =
      (X.prod Y).applyState ρ := by
  apply QIT.State.ext
  change QIT.MatrixMap.kron X.map (QIT.Channel.idChannel D).map
    (QIT.MatrixMap.kron (QIT.Channel.idChannel A).map Y.map ρ.matrix) =
    QIT.MatrixMap.kron X.map Y.map ρ.matrix
  rw [QIT.MatrixMap.kron_comp_apply_general, map_comp_id, id_comp_map]

theorem marginal_after (X : QIT.Channel A B) (Y : QIT.Channel C D) (Z : QIT.Channel C E)
    (ρ : QIT.State (A × C)) :
    ((X.prod Y).applyState ρ).marginalA =
      X.applyState (((QIT.Channel.idChannel A).prod Z).applyState ρ).marginalA := by
  rw [← left_after_right, QIT.State.marginalA_applyState_prod_id,
    QIT.State.marginalA_applyState_id_prod, QIT.State.marginalA_applyState_id_prod]

theorem left_comp (X : QIT.Channel A B) (Y : QIT.Channel B C) (ρ : QIT.State (A × D)) :
    (Y.prod (QIT.Channel.idChannel D)).applyState ((X.prod (QIT.Channel.idChannel D)).applyState ρ) =
      ((Y.comp X).prod (QIT.Channel.idChannel D)).applyState ρ := by
  apply QIT.State.ext
  change QIT.MatrixMap.kron Y.map (QIT.Channel.idChannel D).map
    (QIT.MatrixMap.kron X.map (QIT.Channel.idChannel D).map ρ.matrix) =
    QIT.MatrixMap.kron (Y.map.comp X.map) (QIT.Channel.idChannel D).map ρ.matrix
  rw [QIT.MatrixMap.kron_comp_apply_general, id_comp_map]

end Noncomputability.Sampling
end

/- Noncomputability.VisibleFlags -/
section
namespace Noncomputability.Sampling
open Finset
open scoped Classical Matrix Kronecker ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {J A B : Type} [Fintype J] [DecidableEq J]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem flag_reindex_entry (e : A ≃ B) (X : QIT.CMatrix A) (i j : B) :
    (QIT.Channel.reindex e).map X i j = X (e.symm i) (e.symm j) := by
  simp only [QIT.Channel.reindex, QIT.MatrixMap.ofReferenceIsometry_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [QIT.ReferenceIsometry.ofEquiv, ← Equiv.symm_apply_eq]

theorem with_flags_exists (q : J → ℝ) (nn : ∀ i, 0 ≤ q i) (one : ∑ i, q i = 1)
    (F : J → QIT.Channel A B) :
    ∃ N, WithFlags q F N := by
  let T : QIT.MatrixMap A (J × B) :=
    { toFun := fun X => ∑ s, q s • (Matrix.single s s (1 : ℂ) ⊗ₖ (F s).map X)
      map_add' := by
        intro X Y
        simp only [map_add, Matrix.kronecker_add, smul_add, sum_add_distrib]
      map_smul' := by
        intro c X
        simp only [map_smul, RingHom.id_apply, Matrix.kronecker_smul, smul_sum]
        exact sum_congr rfl fun s _ => smul_comm _ _ _ }
  have positive {D : Type} [Fintype D] [DecidableEq D] (X : J → QIT.CMatrix D)
      (ha : ∀ s, (X s).PosSemidef) :
      (∑ s, q s • (Matrix.single s s (1 : ℂ) ⊗ₖ X s)).PosSemidef :=
    Matrix.posSemidef_sum univ fun s _ =>
      ((QIT.posSemidef_single s).kronecker (ha s)).smul (nn s)
  have cp : QIT.MatrixMap.IsCompletelyPositive T := by
    let r (x : A × J × B) := (x.2.1,x.1,x.2.2)
    have reorder : QIT.MatrixMap.choi T =
        (∑ s, q s • (Matrix.single s s (1 : ℂ) ⊗ₖ
          QIT.MatrixMap.choi (F s).map)).submatrix r r := by
      ext x y : 1
      simp only [T, r, QIT.MatrixMap.choi, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply]
    unfold QIT.MatrixMap.IsCompletelyPositive
    rw [reorder]
    exact (positive _ (fun s => (F s).completelyPositive)).submatrix r
  have tp : QIT.MatrixMap.IsTracePreserving T := by
    intro X
    have tr (s : J) : ((F s).map X).trace = X.trace := (F s).tracePreserving X
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum, Matrix.trace_smul,
      Matrix.trace_kronecker, QIT.trace_single_one, if_true, one_mul, tr,
      ← sum_smul, one, one_smul]
  refine ⟨⟨T, cp, tp, fun X h => positive (fun s => (F s).map X)
    (fun s => (F s).mapsPositive X h)⟩, ?_⟩
  intro i j s t u v
  change T (Matrix.single i j 1) (s,u) (t,v) = _
  simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [sum_eq_single s]
  · by_cases h : s = t <;> simp [h, Complex.real_smul]
  · intro k _ hk
    simp [hk]
  · simp

theorem flags_across {I : Type} [Fintype I] [DecidableEq I]
    {q : J → ℝ} {F : J → QIT.Channel A B} {N : QIT.Channel A (J × B)}
    {N' : QIT.Channel (I → A) (I → J × B)}
    (flag : WithFlags q F N) (across : Across (fun _ : I => N) N')
    (L : (I → J) → QIT.Channel (I → A) (I → B))
    (branches : ∀ w, Across (fun i => F (w i)) (L w)) :
    WithFlags (fun w => ∏ i, q (w i)) L
      ((QIT.Channel.reindex (Equiv.arrowProdEquivProdArrow I (fun _ => J) (fun _ => B))).comp N') := by
  unfold WithFlags at flag
  unfold Across at branches
  intro i j s t u v
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => J) (fun _ => B)
  change (QIT.Channel.reindex e).map (N'.map (Matrix.single i j 1)) (s,u) (t,v) = _
  rw [flag_reindex_entry, across]
  change (∏ a, N.map (Matrix.single (i a) (j a) 1) (s a,u a) (t a,v a)) = _
  simp only [flag]
  by_cases h : s = t
  · subst t
    simp only [if_true, branches, prod_mul_distrib, Complex.ofReal_prod]
  · rw [if_neg h]
    obtain ⟨a, ha⟩ : ∃ a, s a ≠ t a := not_forall.mp (fun H => h (funext H))
    exact prod_eq_zero (mem_univ a) (if_neg ha)

theorem flags_output (q : J → ℝ) (nn : ∀ i, 0 ≤ q i) (one : ∑ i, q i = 1)
    (F : J → QIT.Channel A B) (N : QIT.Channel A (J × B)) (flag : WithFlags q F N)
    (ρ : QIT.State A) :
    ∃ E : QIT.Ensemble J B, (∀ i, (E.probs i : ℝ) = q i) ∧
      (∀ i, E.states i = (F i).applyState ρ) ∧ N.applyState ρ = E.cqState := by
  unfold WithFlags at flag
  let E : QIT.Ensemble J B := {
    probs := fun i => ⟨q i, nn i⟩
    weights_sum := by
      apply NNReal.eq
      erw [NNReal.coe_sum, NNReal.coe_one]
      exact one
    states := fun i => (F i).applyState ρ }
  refine ⟨E, fun _ => rfl, fun _ => rfl, ?_⟩
  apply QIT.State.ext
  ext ⟨s,u⟩ ⟨t,v⟩ : 1
  change N.map ρ.matrix (s,u) (t,v) = QIT.Classical.block E.cqState.matrix s t u v
  rw [QIT.MatrixMap.map_eq_sum_single N.map]
  by_cases h : s = t
  · subst t
    rw [QIT.Classical.cqState_block_self]
    change _ = (q s : ℂ) * (F s).map ρ.matrix u v
    rw [QIT.MatrixMap.map_eq_sum_single (F s).map]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, flag, if_true, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · rw [QIT.Classical.cqState_block_ne E h]
    simp [Matrix.sum_apply, Matrix.smul_apply, flag, h]

end Noncomputability.Sampling
end

/- Noncomputability.WordRule -/
section
/-! # From independent word replacements to the joint rejection channel -/

namespace Noncomputability.Sampling
open Sharing Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

private theorem uniform_entries {J : Type} [Fintype J] [DecidableEq J]
    (W : ℕ) (u v : J → Word W) :
    (QIT.State.maximallyMixed (J → Word W)).matrix u v =
      ∏ j, (QIT.State.maximallyMixed (Word W)).matrix (u j) (v j) := by
  simp [Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]

private theorem zero_entries {J : Type} [Fintype J] [DecidableEq J]
    (W : ℕ) (u v : J → Word W) :
    (QIT.Classical.basisState (0 : J → Word W)).matrix u v =
      ∏ j, (QIT.Classical.basisState (0 : Word W)).matrix (u j) (v j) := by
  simp [QIT.Classical.basisState_matrix, Matrix.single_apply, Fintype.prod_ite_zero,
    funext_iff, forall_and]

theorem fresh_word_entries {I : Type} [Fintype I] [DecidableEq I]
    (s : Finset I) (W : ℕ) (u v : I → Word W) :
    (freshWords s W).matrix u v =
      ∏ i, (replacementWord W (decide (i ∈ s))).matrix (u i) (v i) := by
  change (QIT.State.maximallyMixed (Cyclic.Words (Word W) s)).matrix
      (fun i => u i) (fun i => v i) *
    (QIT.Classical.basisState (0 : Cyclic.Words (Word W) sᶜ)).matrix
      (fun i => u i) (fun i => v i) = _
  rw [uniform_entries, zero_entries, ← prod_mul_prod_compl s
    (fun i => (replacementWord W (decide (i ∈ s))).matrix (u i) (v i)),
    ← prod_coe_sort s, ← prod_coe_sort sᶜ]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    simp [replacementWord, i.property]
  · refine prod_congr rfl fun i _ => ?_
    simp [replacementWord, mem_compl.mp i.property]

theorem word_rule_exists {A : Type} [Fintype A] [DecidableEq A]
    (T : PermutationTest) (W : ℕ) (M : QIT.Channel A (Fin T.queries → Bool)) :
    ∃ R : QIT.Channel A (Word W), WordRule T W M R := by
  let τ (y : Fin T.queries → Bool) := QIT.State.convexCombination (T.table y)
    (replacementWord W false) (replacementWord W true)
    (by exact_mod_cast T.table_nonneg y) (by exact_mod_cast T.table_le_one y)
  refine ⟨(QIT.Channel.prepare τ).comp M, ?_⟩
  intro i j u v
  change (QIT.Channel.prepare τ).map (M.map (Matrix.single i j 1)) u v = _
  simp only [QIT.Channel.prepare_map, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, τ,
    QIT.State.convexCombination, Matrix.add_apply, Complex.ofReal_sub,
    Complex.ofReal_one, wordEntry]

private def selected (I : Type) [Fintype I] [DecidableEq I] :
    (I → Bool) ≃ Finset I where
  toFun b := univ.filter fun i => b i
  invFun s i := decide (i ∈ s)
  left_inv b := by funext i; simp
  right_inv s := by ext i; simp

private theorem replacement_sum {I : Type} [Fintype I] [DecidableEq I]
    (W : ℕ) (a : I → ℝ) (u v : I → Word W) :
    (∑ s : Finset I, ((∏ i, if i ∈ s then 1 - a i else a i) : ℂ) *
      (freshWords s W).matrix u v) = ∏ i, wordEntry W (a i) (u i) (v i) := by
  let f (i : I) (b : Bool) :=
    (if b then 1 - (a i : ℂ) else (a i : ℂ)) * (replacementWord W b).matrix (u i) (v i)
  have local_sum (i : I) : ∑ b, f i b = wordEntry W (a i) (u i) (v i) := by
    rw [Fintype.sum_bool, add_comm]
    rfl
  rw [← (selected I).sum_comp (fun s =>
    ((∏ i, if i ∈ s then 1 - a i else a i) : ℂ) * (freshWords s W).matrix u v)]
  refine Eq.trans ?_ ((Fintype.prod_sum f).symm.trans (prod_congr rfl fun i _ => local_sum i))
  refine sum_congr rfl fun b _ => ?_
  rw [fresh_word_entries, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [selected, f]

theorem words_across {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (T : PermutationTest) (W : ℕ) (M : QIT.Channel A (Fin T.queries → Bool))
    (R : QIT.Channel A (Word W)) (rule : WordRule T W M R)
    (M' : QIT.Channel (I → A) (I → Fin T.queries → Bool))
    (across : Across (fun _ : I => M) M')
    (Γ : QIT.Channel (I → A) (Finset I))
    (reject : ∀ (X : QIT.CMatrix (I → A)) s t,
      Γ.map X s t = if s = t then ∑ y, M'.map X y y *
        ((∏ i, if i ∈ s then 1 - (T.table (y i) : ℝ) else (T.table (y i) : ℝ)) : ℂ)
      else 0) :
    Across (fun _ : I => R)
      ((QIT.Channel.prepare (fun s : Finset I => freshWords s W)).comp Γ) := by
  intro i j u v
  change (QIT.Channel.prepare (fun s : Finset I => freshWords s W)).map
    (Γ.map (Matrix.single i j 1)) u v = _
  rw [QIT.Channel.prepare_map, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, reject, if_true, sum_mul]
  rw [sum_comm]
  let term (k : I) (y : Fin T.queries → Bool) :=
    M.map (Matrix.single (i k) (j k) 1) y y * wordEntry W (T.table y) (u k) (v k)
  refine Eq.trans ?_ ((Fintype.prod_sum term).symm.trans
    (prod_congr rfl fun k _ => (rule (i k) (j k) (u k) (v k)).symm))
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_assoc, ← mul_sum]
  rw [across i j y y, replacement_sum W (fun k => (T.table (y k) : ℝ)) u v, ← prod_mul_distrib]

end Noncomputability.Sampling
end

/- Noncomputability.ClassicalBlocks -/
section
/-! # Reading a classical register as an ensemble -/

namespace Noncomputability.ReferencePurity
open scoped NNReal ComplexOrder

/-- A state diagonal in its first register is a classical-quantum ensemble.
The weight of a label is the trace of its block. A zero block allows any
conditional state, for which we use the maximally mixed state. -/
theorem ensemble_of_diagonal {ι B : Type} [Fintype ι] [DecidableEq ι]
    [Fintype B] [DecidableEq B] [Nonempty B] (ρ : QIT.State (ι × B))
    (diag : ∀ i j, i ≠ j → block ρ.matrix i j = 0) :
    ∃ E : QIT.Ensemble ι B, E.cqState = ρ := by
  let M (i : ι) := block ρ.matrix i i
  have pos (i) : (M i).PosSemidef := ρ.pos.submatrix (fun b => (i,b))
  let p (i : ι) : ℝ≥0 := ⟨(M i).trace.re, (pos i).trace_nonneg.1⟩
  have one : ∑ i, p i = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_one]
    change ∑ i, (M i).trace.re = 1
    rw [← Complex.re_sum]
    exact ρ.marginalA.trace_re_eq_one
  have split (i) : ∃ σ : QIT.State B, (p i : ℂ) • σ.matrix = M i := by
    by_cases h : M i = 0
    · refine ⟨QIT.State.maximallyMixed B, ?_⟩
      change ((M i).trace.re : ℂ) • _ = _
      simp [h]
    · have nz := QIT.State.posSemidef_trace_ne_zero_of_ne_zero (pos i) h
      refine ⟨QIT.State.normalizePSD (M i) (pos i) nz, ?_⟩
      change ((M i).trace.re : ℂ) • ((M i).trace.re⁻¹ • M i) = M i
      ext x y : 1
      rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr nz)]
  choose σ hσ using split
  let E : QIT.Ensemble ι B := ⟨p, one, σ⟩
  refine ⟨E, QIT.State.ext ?_⟩
  ext ⟨i, x⟩ ⟨j, y⟩ : 1
  change QIT.Classical.block E.cqState.matrix i j x y = block ρ.matrix i j x y
  by_cases h : i = j
  · subst j
    rw [QIT.Classical.cqState_block_self]
    exact congrArg (fun X => X x y) (hσ i)
  · rw [QIT.Classical.cqState_block_ne E h, diag i j h]

end Noncomputability.ReferencePurity
end

/- Noncomputability.LocalTrace -/
section
/-! # Tracing out a local isometry -/
namespace Noncomputability.Control
open scoped Matrix Kronecker

/-- A local isometry on the traced register preserves every observable
on the other register, even when the input is correlated. -/
theorem local_trace {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X P : Matrix (I × J) (I × J) ℂ) (hP : Pᴴ * P = 1)
    (locality : ∃ Y : Matrix I I ℂ, P = Y ⊗ₖ (1 : Matrix J J ℂ)) :
    QIT.partialTraceA (P * X * Pᴴ) = QIT.partialTraceA X := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro Z
  have commute : ((1 : Matrix I I ℂ) ⊗ₖ Z) * P = P * ((1 : Matrix I I ℂ) ⊗ₖ Z) := by
    obtain ⟨Y, hY⟩ := locality
    rw [hY, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rw [QIT.partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right,
    QIT.partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right, Matrix.kronecker,
    Matrix.mul_assoc P X, Matrix.mul_assoc P, Matrix.trace_mul_comm P,
    Matrix.mul_assoc _ _ P, commute, Matrix.mul_assoc X, ← Matrix.mul_assoc Pᴴ,
    hP, Matrix.one_mul]

end Noncomputability.Control
end

/- Noncomputability.MeasuredEnsemble -/
section
/-! # Coarse projective measurements with a quantum side register -/
namespace Noncomputability.ReferencePurity
open Finset
open scoped NNReal ComplexOrder Matrix Kronecker

section
variable {I B : Type} [Fintype I] [Fintype B] [DecidableEq B]

private theorem trace_right (X : Matrix (I × B) (I × B) ℂ) (T : Matrix I I ℂ) :
    QIT.partialTraceB (X * (T ⊗ₖ (1 : Matrix B B ℂ))) = QIT.partialTraceB X * T := by
  ext i j
  simp [QIT.partialTraceB, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, sum_mul]
  rw [sum_comm]

private theorem trace_left (X : Matrix (I × B) (I × B) ℂ) (T : Matrix I I ℂ) :
    QIT.partialTraceB ((T ⊗ₖ (1 : Matrix B B ℂ)) * X) = T * QIT.partialTraceB X := by
  ext i j
  simp [QIT.partialTraceB, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]

end

/-- Group positive blocks according to the reported symbol. The normalized
state on a zero-probability symbol can be chosen arbitrarily. -/
theorem coarse_blocks {I B M : Type} [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M]
    (σ : QIT.State (I × B)) (f : I → M) :
    ∃ E : QIT.Ensemble M B, E.averageState = σ.marginalB ∧
      (∀ m, (E.probs m : ℝ) = ∑ i, if f i = m then (σ.marginalA.matrix i i).re else 0) ∧
      ∀ m, (E.probs m : ℝ) • (E.states m).matrix =
        ∑ i, if f i = m then block σ.matrix i i else 0 := by
  let X (m : M) := ∑ i, if f i = m then block σ.matrix i i else 0
  have pos (m) : (X m).PosSemidef := by
    refine Matrix.posSemidef_sum univ fun i _ => ?_
    split
    · exact σ.pos.submatrix (fun b => (i,b))
    · exact Matrix.PosSemidef.zero
  have total : ∑ m, X m = σ.marginalB.matrix := by
    unfold X
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true]
    ext x y : 1
    rw [Matrix.sum_apply]
    rfl
  let p (m : M) : ℝ≥0 := ⟨(X m).trace.re, (pos m).trace_nonneg.1⟩
  have one : ∑ m, p m = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_one]
    change ∑ m, (X m).trace.re = 1
    rw [← Complex.re_sum, ← Matrix.trace_sum, total, σ.marginalB.trace_eq_one, Complex.one_re]
  have split_state (m : M) : ∃ τ : QIT.State B, (p m : ℝ) • τ.matrix = X m := by
    by_cases h : X m = 0
    · refine ⟨QIT.State.maximallyMixed B, ?_⟩
      change (X m).trace.re • _ = _
      simp [h]
    · have nz := QIT.State.posSemidef_trace_ne_zero_of_ne_zero (pos m) h
      refine ⟨QIT.State.normalizePSD (X m) (pos m) nz, ?_⟩
      change (X m).trace.re • ((X m).trace.re⁻¹ • X m) = X m
      rw [smul_smul, mul_inv_cancel₀ nz, one_smul]
  choose τ hτ using split_state
  let E : QIT.Ensemble M B := ⟨p, one, τ⟩
  refine ⟨E, QIT.State.ext ?_, ?_, hτ⟩
  · rw [QIT.Ensemble.averageState_matrix, ← total]
    exact sum_congr rfl fun m _ => hτ m
  · intro m
    change (X m).trace.re = _
    unfold X
    rw [Matrix.trace_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    · simp

/-- Measure the first register in a fixed orthonormal basis and report
only f of that result. The weighted conditional matrices sum to the original
second marginal for every joint state. -/
theorem measured_ensemble {A B I M : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] (P : I ≃ A) (U : unitary (Matrix I I ℂ))
    (ρ : QIT.State (A × B)) (f : I → M) :
    ∃ E : QIT.Ensemble M B, E.averageState = ρ.marginalB ∧
      (∀ m, (E.probs m : ℝ) = ∑ i, if f i = m then
        ((U.val * ρ.marginalA.matrix.submatrix P P * U.valᴴ) i i).re else 0) ∧
      ∀ m, (E.probs m : ℝ) • (E.states m).matrix =
        ∑ i, if f i = m then block ((U.val ⊗ₖ (1 : Matrix B B ℂ)) *
          ρ.matrix.submatrix (P.prodCongr (Equiv.refl B)) (P.prodCongr (Equiv.refl B)) *
          (U.val ⊗ₖ (1 : Matrix B B ℂ))ᴴ) i i else 0 := by
  let τ := ρ.reindex (P.symm.prodCongr (Equiv.refl B))
  let N := U.val ⊗ₖ (1 : Matrix B B ℂ)
  have unit : Nᴴ * N = 1 := by
    unfold N
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul, Matrix.one_kronecker_one]
  let σ : QIT.State (I × B) :=
    ⟨N * τ.matrix * Nᴴ, τ.pos.mul_mul_conjTranspose_same N, by
      rw [Matrix.trace_mul_cycle, unit, Matrix.one_mul, τ.trace_eq_one]⟩
  have right : σ.marginalB = ρ.marginalB := by
    apply QIT.State.ext
    refine (Control.local_trace τ.matrix N unit ⟨U.val,rfl⟩).trans ?_
    ext x y : 1
    exact P.sum_comp (fun i => ρ.matrix (i,x) (i,y))
  have left : σ.marginalA.matrix = U.val * ρ.marginalA.matrix.submatrix P P * U.valᴴ := by
    change QIT.partialTraceB (N * τ.matrix * Nᴴ) = _
    unfold N
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, trace_right, trace_left]
    rfl
  obtain ⟨E,avg,prob,blocks⟩ := coarse_blocks σ f
  rw [left] at prob
  exact ⟨E,avg.trans right,prob,blocks⟩

end Noncomputability.ReferencePurity
end

/- Noncomputability.FreshEntropy -/
section
/-! # Entropy gained by preparing fresh strings after erasure -/

namespace Noncomputability.Sampling
open Finset
open scoped Kronecker

variable {A B F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype F] [DecidableEq F]

/-- Applying a preparation channel to only the first register of
an arbitrary joint state retains its diagonal blocks on the other side. -/
theorem prepare_blocks (ρ : QIT.State (A × B)) (τ : A → QIT.State F) :
    (((QIT.Channel.prepare τ).prod (QIT.Channel.idChannel B)).applyState ρ).matrix =
      ∑ a, (τ a).matrix ⊗ₖ (ReferencePurity.block ρ.matrix a a) := by
  ext ⟨x,u⟩ ⟨y,v⟩ : 1
  change QIT.MatrixMap.kron (QIT.Channel.prepare τ).map (QIT.Channel.idChannel B).map
    ρ.matrix (x,u) (y,v) = _
  rw [QIT.MatrixMap.kron_idChannel_apply_slice]
  erw [QIT.Channel.prepare_map τ (Matrix.of fun i j => ρ.matrix (i,u) (j,v)),
    Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,ReferencePurity.block]
  exact mul_comm _ _

/-- Conditional on the preparation label, the fresh output is independent
of the residual state. Public parts of the label may remain in that state. -/
theorem fresh_ensemble (E : QIT.Ensemble A B) (τ : A → QIT.State F)
    (σ : QIT.State (F × B))
    (out : σ.matrix = ∑ a, (E.probs a : ℝ) • ((τ a).prod (E.states a)).matrix) :
    (∑ a, (E.probs a : ℝ) * (τ a).vonNeumann) ≤
      σ.vonNeumann - E.averageState.vonNeumann := by
  let L : QIT.Ensemble A (F × B) :=
    ⟨E.probs, E.weights_sum, fun a => (τ a).prod (E.states a)⟩
  have avg : L.averageState = σ := by
    apply QIT.State.ext
    exact out.symm
  have marg (a : A) : (L.states a).marginalB = E.states a := by
    apply QIT.State.ext
    exact QIT.State.partialTraceA_prod (τ a) (E.states a)
  have rest : L.averageState.marginalB = E.averageState := by
    rw [← L.marginalBipartiteB_averageState]
    apply QIT.State.ext
    rw [QIT.Ensemble.averageState_matrix, QIT.Ensemble.averageState_matrix]
    refine sum_congr rfl fun a _ => ?_
    change E.probs a • (L.states a).marginalB.matrix = E.probs a • (E.states a).matrix
    rw [marg]
  have each (a : A) : (L.states a).conditionalEntropy = (τ a).vonNeumann := by
    rw [QIT.State.conditionalEntropy_eq, marg]
    change ((τ a).prod (E.states a)).vonNeumann - (E.states a).vonNeumann = _
    rw [QIT.State.vonNeumann_prod, add_sub_cancel_right]
  have lower := QIT.State.conditionalEntropy_concave L
  simp only [each] at lower
  rw [QIT.State.conditionalEntropy_eq, rest, avg] at lower
  exact lower

/-- The preparation label may collect the erased symbols, activation
flags and public coins. Its diagonal blocks suffice even when the input
has coherences between different labels. -/
theorem fresh_entropy (ρ : QIT.State (A × B)) (τ : A → QIT.State F)
    (σ : QIT.State (F × B))
    (out : σ.matrix = ∑ a, (τ a).matrix ⊗ₖ (ReferencePurity.block ρ.matrix a a)) :
    (∑ a, (ρ.marginalA.matrix a a).re * (τ a).vonNeumann) ≤
      σ.vonNeumann - ρ.marginalB.vonNeumann := by
  haveI : Nonempty B := ρ.marginalB.nonempty
  obtain ⟨E,avg,prob,blocks⟩ := ReferencePurity.coarse_blocks ρ id
  have p (a : A) : (E.probs a : ℝ) = (ρ.marginalA.matrix a a).re := by
    simpa using prob a
  have state (a : A) : (E.probs a : ℝ) • (E.states a).matrix =
      ReferencePurity.block ρ.matrix a a := by
    rw [blocks a,sum_eq_single_of_mem a (mem_univ _)]
    · exact if_pos rfl
    · exact fun i _ ne => if_neg ne
  have eq : σ.matrix = ∑ a, (E.probs a : ℝ) • ((τ a).prod (E.states a)).matrix := by
    rw [out]
    refine sum_congr rfl fun a _ => ?_
    rw [← state a]
    exact Matrix.kronecker_smul (E.probs a : ℝ) (τ a).matrix (E.states a).matrix
  simpa only [p, avg] using fresh_ensemble E τ σ eq

end Noncomputability.Sampling
end


