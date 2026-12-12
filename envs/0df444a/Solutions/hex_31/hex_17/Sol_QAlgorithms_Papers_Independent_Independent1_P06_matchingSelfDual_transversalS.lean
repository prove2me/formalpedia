-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Independent1.P06.matchingSelfDual_transversalS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T10:05:19.422828+00:00
-- url     : https://prove2.me/submissions/c1209ad0-0cbf-4e48-aba7-30594ab233c8

import Definitions.hex_1a.hex_25.Def_QAlgorithms_Defs_SurgeryFaultComplexes
import Definitions.hex_7f.hex_63.Def_QAlgorithms_Defs_MitigationOperationBasis
import Definitions.hex_b9.hex_9f.Def_QAlgorithms_Papers_Independent_Independent1_P06_Model
set_option autoImplicit false

noncomputable section
open scoped Matrix

namespace QAlgorithms.Papers.Independent.Independent1.P06

attribute [local instance] Classical.propDecidable

open Matrix

private def surgeryBits {n : ℕ} (u : Qubits n) : Fin n → F2 :=
  fun j => if u j then 1 else 0

private theorem surgery_bits_left {n : ℕ} (v : Fin n → F2) :
    surgeryBits (bitsOfZMod v) = v := by
  funext j
  have h : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  rcases h (v j) with he | he <;> simp [surgeryBits, bitsOfZMod, he]

private theorem surgery_bits_right {n : ℕ} (u : Qubits n) :
    bitsOfZMod (surgeryBits u) = u := by
  funext j
  cases h : u j <;> simp [bitsOfZMod, surgeryBits, h]

private theorem surgery_bits_inj {n : ℕ} : Function.Injective (bitsOfZMod (n := n)) :=
  Function.LeftInverse.injective surgery_bits_left

private def surgeryDouble : F2 →+ ZMod 4 where
  toFun b := 2 * (b.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

private def surgeryWeight {n : ℕ} (v : Fin n → F2) : ZMod 4 :=
  ∑ j, ((v j).val : ZMod 4)

private theorem surgery_weight_add {n : ℕ} (v w : Fin n → F2) :
    surgeryWeight (v+w) = surgeryWeight v + surgeryWeight w - surgeryDouble (v ⬝ᵥ w) := by
  have h : ∀ a b : F2, (((a+b).val : ℕ) : ZMod 4) =
      (a.val : ZMod 4) + (b.val : ZMod 4) - surgeryDouble (a*b) := by decide
  simp only [surgeryWeight, dotProduct, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => h (v j) (w j))

private def surgeryPhase (x : ZMod 4) : ℂ := Complex.I ^ x.val

private theorem surgery_phase_add (x y : ZMod 4) :
    surgeryPhase (x+y) = surgeryPhase x * surgeryPhase y := by
  unfold surgeryPhase
  rw [← pow_add, ZMod.val_add, ← Complex.I_pow_eq_pow_mod]

private def surgerySign (x : F2) : ℂ := if x = 0 then 1 else -1

private theorem surgery_phase_double (x : F2) :
    surgeryPhase (surgeryDouble x) = surgerySign x := by
  have h : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl
  · simp [surgeryDouble, surgeryPhase, surgerySign, ZMod.val_zero]
  · have hval : (surgeryDouble (1 : F2)).val = 2 := by decide
    rw [surgeryPhase, hval, Complex.I_sq, surgerySign, if_neg one_ne_zero]


private theorem surgery_sign_inj : Function.Injective surgerySign := by
  intro x y he
  have h : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;>
    first | rfl | (exfalso; norm_num [surgerySign] at he)

private theorem surgery_sign_sum {ι : Type*} (S : Finset ι) (f : ι → F2) :
    surgerySign (∑ i ∈ S, f i) = ∏ i ∈ S, surgerySign (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [surgerySign]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih, ← surgery_phase_double,
      ← surgery_phase_double, ← surgery_phase_double, map_add, surgery_phase_add]

private theorem surgery_kron_phase {n : ℕ} :
    kronAll (fun _ : Fin n => phaseS) =
      diagonal (fun x : Qubits n => surgeryPhase (surgeryWeight (surgeryBits x))) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp only [kronAll, Matrix.of_apply, phaseS, Matrix.diagonal_apply_eq, surgeryWeight]
    have hprod (S : Finset (Fin n)) :
        ∏ i ∈ S, (if x i then Complex.I else 1) =
          surgeryPhase (∑ i ∈ S, ((surgeryBits x i).val : ZMod 4)) := by
      induction S using Finset.induction_on with
      | empty => simp [surgeryPhase]
      | insert i S hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, surgery_phase_add]
        cases hx : x i
        · simp [surgeryPhase, surgeryBits, hx]
        · have hone : surgeryPhase ((1 : ℕ) : ZMod 4) = Complex.I := by
            change Complex.I ^ 1 = Complex.I
            simp
          simp only [surgeryBits, hx, if_true, ZMod.val_one, hone]
    exact hprod Finset.univ
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hh
      exact h (funext hh)
    rw [Matrix.diagonal_apply_ne _ h]
    unfold kronAll
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [phaseS, Matrix.diagonal_apply_ne _ hi]

private theorem surgery_z_matrix {n : ℕ} (q : Fin n) :
    qubitOp1 pauliZ q = diagonal fun x : Qubits n => surgerySign (surgeryBits x q) := by
  classical
  ext x y
  change (if ∀ a : Fin n, a ∉ Set.range (Stabilizer.wire1 q) → x a = y a then
      pauliZ (x q) (y q) else 0) =
    diagonal (fun x : Qubits n => surgerySign (surgeryBits x q)) x y
  by_cases h : x = y
  · subst y
    rw [if_pos (fun _ _ => rfl), Matrix.diagonal_apply_eq]
    cases hx : x q <;> simp [pauliZ, surgerySign, surgeryBits, hx]
  · rw [Matrix.diagonal_apply_ne _ h]
    by_cases hq : x q = y q
    · have he : ¬ ∀ a : Fin n, a ∉ Set.range (Stabilizer.wire1 q) → x a = y a := by
        intro H
        apply h
        funext a
        by_cases ha : a = q
        · simpa [ha] using hq
        · apply H
          rintro ⟨j,hj⟩
          exact ha hj.symm
      exact if_neg he
    · simp [pauliZ, Matrix.diagonal_apply_ne _ hq]

private theorem surgery_z_correction {n : ℕ} (v : Fin n → F2) :
    (⟨0, fun j => if v j = 0 then Stabilizer.Pauli.I else Stabilizer.Pauli.Z⟩ :
      Stabilizer.PauliString n).toMatrix =
      diagonal (fun x : Qubits n => surgerySign (v ⬝ᵥ surgeryBits x)) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp only [Stabilizer.PauliString.toMatrix, Matrix.of_apply, ZMod.val_zero, pow_zero,
      one_mul, Matrix.diagonal_apply_eq, dotProduct, surgery_sign_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : v i = 0
    · simp [hi, Stabilizer.Pauli.mat, surgerySign]
    · have hb : v i = 1 := (show ∀ b : F2, b = 0 ∨ b = 1 by decide) (v i) |>.resolve_left hi
      cases hx : x i <;> simp [hi, hb, Stabilizer.Pauli.mat, pauliZ, surgeryBits, surgerySign, hx]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hh
      exact h (funext hh)
    simp only [Stabilizer.PauliString.toMatrix, Matrix.of_apply, ZMod.val_zero, pow_zero, one_mul,
      Matrix.diagonal_apply_ne _ h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hv : v i = 0 <;>
      simp [hv, Stabilizer.Pauli.mat, Matrix.one_apply_ne hi, pauliZ, Matrix.diagonal_apply_ne _ hi]

private theorem surgery_coset_eval {n : ℕ}
    (K : Submodule F2 (Fin n → F2)) (u x : Fin n → F2) :
    cssCosetState K u (bitsOfZMod x) = if x - u ∈ binDual K then 1 else 0 := by
  classical
  simp only [cssCosetState, WithLp.ofLp_sum, Finset.sum_apply, ket, EuclideanSpace.single_apply]
  by_cases hx : x - u ∈ binDual K
  · rw [if_pos hx]
    rw [Finset.sum_eq_single (⟨x - u,hx⟩ : binDual K)]
    · simp [add_comm u, sub_add_cancel]
    · intro w hw hne
      rw [if_neg]
      intro He
      have h := surgery_bits_inj He
      apply hne
      apply Subtype.ext
      change w.val = x - u
      rw [h, add_comm u, add_sub_cancel_right]
    · simp
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    intro He
    have He' := surgery_bits_inj He
    have he : x - u = w.val := by rw [He', add_comm, add_sub_cancel_right]
    exact hx (he ▸ w.property)

end QAlgorithms.Papers.Independent.Independent1.P06


/-!
# Fast and fault-tolerant logical measurements (arXiv:2510.14895v1)

Paper-local definitions and statement-only targets. Deferred nodes are recorded in the
assigned unit's HARD.md and GAPS.json. No operational fault-distance lower bound is
inferred from the open-boundary homology calculation.
-/

noncomputable section

open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq

namespace QAlgorithms.Papers.Independent.Independent1.P06












































/-- Lemma B.4, PDF p.85: the specified matching paired representatives admit physical
transversal S implementing S on every logical qubit after a state-independent Pauli
correction. The isometric encoder fixes the logical X and Z conventions. -/
theorem _root_.solution {n m k : ℕ}
    (H : Matrix (Fin m) (Fin n) F2) (selfOrthogonal : H * H.transpose = 0)
    (E : Matrix (Qubits n) (Qubits k) ℂ)
    (isometry : E.conjTranspose * E = 1)
    (codespace : LinearMap.range (Matrix.toEuclideanLin E) =
      cssCode (LinearMap.ker H.mulVecLin) (LinearMap.ker H.mulVecLin))
    (representatives : Fin k → Fin n → F2)
    (normalizer : ∀ i, H.mulVec (representatives i) = 0)
    (paired : ∀ i j, representatives i ⬝ᵥ representatives j = if i = j then 1 else 0)
    (logicalAction : ∀ i,
      binaryPauli true (representatives i) * E = E * qubitOp1 pauliX i ∧
      binaryPauli false (representatives i) * E = E * qubitOp1 pauliZ i) :
    ∃ correction : Stabilizer.PauliString n,
      correction.toMatrix * kronAll (fun _ : Fin n => phaseS) * E =
        E * kronAll (fun _ : Fin k => phaseS) := by
  classical
  let K := LinearMap.ker H.mulVecLin
  have hKdual : binDual K ≤ K := by
    intro v hv
    change H.mulVecLin v = 0
    ext r
    change H r ⬝ᵥ v = 0
    apply hv
    change H.mulVecLin (H r) = 0
    ext s
    change (H * H.transpose) s r = 0
    rw [selfOrthogonal, Matrix.zero_apply]
  let p : (Fin n → F2) →ₗ[F2] (Fin k → F2) :=
    { toFun := fun v i => representatives i ⬝ᵥ v
      map_add' := fun v w => funext (fun i => dotProduct_add _ _ _)
      map_smul' := fun a v => funext (fun i => by
        simp [dotProduct, Finset.mul_sum, mul_left_comm]) }
  have hrep (i : Fin k) : representatives i ∈ K := normalizer i
  have hentry (x : Qubits n) (y : Qubits k) (hxy : E x y ≠ 0) :
      p (surgeryBits x) = surgeryBits y := by
    funext i
    have hi := (logicalAction i).2
    change (⟨0, fun j => if representatives i j = 0 then Stabilizer.Pauli.I
      else Stabilizer.Pauli.Z⟩ : Stabilizer.PauliString n).toMatrix * E = _ at hi
    rw [surgery_z_correction, surgery_z_matrix] at hi
    have he := congrArg (fun M : Matrix (Qubits n) (Qubits k) ℂ => M x y) hi
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    apply surgery_sign_inj
    change surgerySign (representatives i ⬝ᵥ surgeryBits x) =
      surgerySign (surgeryBits y i)
    rw [mul_comm (E x y)] at he
    exact mul_right_cancel₀ hxy he
  let zeroWord : Qubits k := bitsOfZMod 0
  have hzeroEval (x : Fin n → F2) (hx : p x = 0) (z : EuclideanSpace ℂ (Qubits k)) :
      (Matrix.toEuclideanLin E z) (bitsOfZMod x) =
        E (bitsOfZMod x) zeroWord * z zeroWord := by
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single zeroWord]
    · intro y _ hy
      have he : E (bitsOfZMod x) y = 0 := by
        by_contra h
        have h' := hentry _ _ h
        rw [surgery_bits_left, hx] at h'
        apply hy
        change y = bitsOfZMod (0 : Fin k → F2)
        rw [h', surgery_bits_right]
      simp [he]
    · simp
  have hcosetPreimage (x : Fin n → F2) (hx : x ∈ K) :
      ∃ z, Matrix.toEuclideanLin E z = cssCosetState K x := by
    apply (LinearMap.mem_range (f := Matrix.toEuclideanLin E)).mp
    rw [codespace]
    exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  have hEzero : E (bitsOfZMod (0 : Fin n → F2)) zeroWord ≠ 0 := by
    obtain ⟨z,hz⟩ := hcosetPreimage 0 (K.zero_mem)
    have he := hzeroEval 0 p.map_zero z
    rw [hz, surgery_coset_eval] at he
    simp only [sub_zero, Submodule.zero_mem, if_true] at he
    intro h
    rw [h, zero_mul] at he
    exact one_ne_zero he
  have hradical (x : Fin n → F2) (hx : x ∈ K) (hp : p x = 0) :
      x ∈ binDual K := by
    obtain ⟨z,hz⟩ := hcosetPreimage x hx
    have he := hzeroEval x hp z
    rw [hz, surgery_coset_eval, sub_self, if_pos (Submodule.zero_mem _)] at he
    have hz0 : z zeroWord ≠ 0 := by
      intro h
      rw [h, mul_zero] at he
      exact one_ne_zero he
    have hf := hzeroEval 0 p.map_zero z
    rw [hz, surgery_coset_eval, zero_sub] at hf
    have hf0 := mul_ne_zero hEzero hz0
    have hmem : -x ∈ binDual K := by
      by_contra h
      rw [if_neg h] at hf
      exact hf0 hf.symm
    simpa using (binDual K).neg_mem hmem
  have hsupport (x : Qubits n) (y : Qubits k) (hxy : E x y ≠ 0) :
      surgeryBits x ∈ K := by
    let M : Submodule ℂ (EuclideanSpace ℂ (Qubits n)) :=
      LinearMap.ker (PiLp.proj 2 (fun _ : Qubits n => ℂ) x).toLinearMap
    by_contra hx
    have hle : cssCode K K ≤ M := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      change cssCosetState K (u : Fin n → F2) x = 0
      rw [← surgery_bits_right x, surgery_coset_eval, if_neg]
      intro h
      apply hx
      exact (K.sub_mem_iff_left u.property).mp (hKdual h)
    have hmem : Matrix.toEuclideanLin E (ket y) ∈ cssCode K K := by
      rw [← codespace]
      exact ⟨ket y,rfl⟩
    have h := hle hmem
    change (Matrix.toEuclideanLin E (ket y)) x = 0 at h
    apply hxy
    simpa [Matrix.toEuclideanLin_apply, ket, Matrix.mulVec, dotProduct,
      EuclideanSpace.single_apply, mul_ite] using h
  have hmodel (x : Fin n → F2) :
      p (∑ i, p x i • representatives i) = p x := by
    funext j
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    change ∑ i, p x i * (representatives j ⬝ᵥ representatives i) = _
    simp [paired, mul_ite]
  have hpolar (x y : K) :
      x.val ⬝ᵥ y.val = p x.val ⬝ᵥ p y.val := by
    let w : Fin n → F2 := ∑ i, p y.val i • representatives i
    have hw : w ∈ K := K.sum_mem fun i _ => K.smul_mem _ (hrep i)
    have hz : y.val - w ∈ binDual K := hradical _ (K.sub_mem y.property hw) (by
      rw [map_sub, hmodel y.val, sub_self])
    have hp : x.val ⬝ᵥ w = p x.val ⬝ᵥ p y.val := by
      dsimp only [w]
      rw [dotProduct_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x.val]
      exact mul_comm _ _
    have hz0 := hz _ x.property
    rw [dotProduct_sub, hp, sub_eq_zero] at hz0
    exact hz0
  let d : K →+ ZMod 4 :=
    { toFun := fun x => surgeryWeight (p x.val) - surgeryWeight x.val
      map_zero' := by simp [surgeryWeight]
      map_add' := fun x y => by
        change surgeryWeight (p (x.val + y.val)) - surgeryWeight (x.val+y.val) =
          (surgeryWeight (p x.val) - surgeryWeight x.val) +
            (surgeryWeight (p y.val) - surgeryWeight y.val)
        rw [map_add, surgery_weight_add, surgery_weight_add, hpolar]
        abel }
  have hd (x : K) : d x + d x = 0 := by
    have htwo : (2 : F2) = 0 := by decide
    have hxx : x + x = 0 := by
      simpa only [htwo, zero_smul] using (two_smul F2 x).symm
    rw [← map_add, hxx, map_zero]
  have hEven : ∀ a : ZMod 4, a + a = 0 → ∃ b, surgeryDouble b = a := by decide
  have hDoubleInj : Function.Injective surgeryDouble := by decide
  let l : K →ₗ[F2] F2 :=
    { toFun := fun x => Classical.choose (hEven (d x) (hd x))
      map_add' := fun x y => hDoubleInj (by
        rw [Classical.choose_spec (hEven (d (x+y)) (hd (x+y))), map_add, map_add,
          Classical.choose_spec (hEven (d x) (hd x)), Classical.choose_spec (hEven (d y) (hd y))])
      map_smul' := fun c x => by
        have hc : ∀ c : F2, c = 0 ∨ c = 1 := by decide
        rcases hc c with rfl | rfl
        · apply hDoubleInj
          rw [Classical.choose_spec (hEven (d (0 • x)) (hd (0 • x)))]
          simp
        · simp }
  have hl (x : K) : surgeryDouble (l x) = d x := Classical.choose_spec (hEven (d x) (hd x))
  obtain ⟨L, hL⟩ := Submodule.exists_isCompl K
  let l' := l.comp (K.projectionOnto L hL)
  let c : Fin n → F2 := fun j => l' (Pi.single j 1)
  have hl' (x : K) : l' x.val = l x := by simp [l']
  have hdot (x : Fin n → F2) : c ⬝ᵥ x = l' x := by
    conv_rhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h : Pi.single j (x j) = x j • Pi.single j (1 : F2) := by
      ext i
      by_cases he : i = j <;> simp [Pi.single_apply, he]
    rw [h, map_smul]
    exact mul_comm _ _
  refine ⟨⟨0, fun j => if c j = 0 then Stabilizer.Pauli.I else Stabilizer.Pauli.Z⟩, ?_⟩
  rw [surgery_z_correction, surgery_kron_phase, surgery_kron_phase, Matrix.mul_assoc]
  ext x y
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : E x y = 0
  · simp [he]
  · have hx : (surgeryBits x) ∈ K := hsupport x y he
    have hp := hentry x y he
    rw [← mul_assoc, ← surgery_phase_double, hdot, hl' ⟨surgeryBits x,hx⟩, hl,
      ← surgery_phase_add]
    change surgeryPhase (surgeryWeight (p (surgeryBits x)) - surgeryWeight (surgeryBits x) +
      surgeryWeight (surgeryBits x)) * E x y = _
    rw [sub_add_cancel, hp, mul_comm]




end QAlgorithms.Papers.Independent.Independent1.P06
