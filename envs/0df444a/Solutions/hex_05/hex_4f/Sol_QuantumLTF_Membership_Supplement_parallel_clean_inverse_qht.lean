-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.parallel_clean_inverse_qht
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T22:45:13.358487+00:00
-- url     : https://prove2.me/submissions/9479f101-d279-44d9-a6e0-fa4162267a37

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_72.hex_7f.Def_Section5Verified_Section5HermiteTransfer
import Definitions.hex_aa.hex_63.Def_Section5Verified_Section5PhysicalHermiteGrid
import Theorems.hex_87.hex_37.Thm_section5_tensor_power_basis_entry
import Theorems.hex_7f.hex_cd.Thm_QuantumLTF_Membership_Supplement_parallel_circuit_product_entries
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical
open Thm49Primitives Matrix
set_option autoImplicit false
set_option maxHeartbeats 1300000

/- The tensor hybrid lemmas in this namespace are from stockfish-soup,
   Prove2Me submission a95b91f7-79e7-40ac-8a6b-a6cd7f66de7f, Apache-2.0. -/
namespace ReusedHermiteHybrid
theorem section5_hermite_hybrid_budget (n : ℕ) (hn : 1 ≤ n)
    (η : ℝ) (hη : 0 < η) (hη' : η < 1/2) :
    (1+η/(4*n))^n-1 ≤ η/2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 ≤ η/(4*n) := by positivity
  have hb : 1+η/(4*n) ≤ Real.exp (η/(4*n)) := by
    simpa [add_comm] using Real.add_one_le_exp (η/(4*n))
  have hp : (1+η/(4*n))^n ≤ Real.exp (η/4) := by
    calc
      _ ≤ (Real.exp (η/(4*n)))^n := pow_le_pow_left₀ (by positivity) hb n
      _ = Real.exp ((n:ℝ)*(η/(4*n))) := (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; field_simp
  have he := Real.abs_exp_sub_one_le (x := η/4)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  have he' : Real.exp (η/4)-1 ≤ η/2 := by
    have hl := (le_abs_self (Real.exp (η/4)-1)).trans he
    rw [abs_of_nonneg (by positivity)] at hl
    linarith
  linarith

theorem section5_projected_inverse_stability
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A S : E →L[ℂ] F) (δ : ℝ) (hδ : ‖A-S‖ ≤ δ) (ψ : F) :
    ‖ContinuousLinearMap.adjoint A ψ-ContinuousLinearMap.adjoint S ψ‖ ≤ δ*‖ψ‖ := by
  have heq : ContinuousLinearMap.adjoint A ψ-ContinuousLinearMap.adjoint S ψ =
      (ContinuousLinearMap.adjoint (A-S)) ψ := by
    simp
  rw [heq]
  calc
    _ ≤ ‖ContinuousLinearMap.adjoint (A-S)‖*‖ψ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖A-S‖*‖ψ‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ _ := mul_le_mul_of_nonneg_right hδ (norm_nonneg _)



theorem section5_hermite_coefficient_transfer
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A S : E →L[ℂ] F) (ψ : F) (c : E) (η : ℝ)
    (hψ : ‖ψ‖ ≤ 1) (hη : 0 ≤ η) (hAS : ‖A-S‖ ≤ η/2)
    (hdisc : ‖ContinuousLinearMap.adjoint S ψ-c‖ ≤ η/2) :
    ‖ContinuousLinearMap.adjoint A ψ-c‖ ≤ η := by
  have hi := section5_projected_inverse_stability A S (η/2) hAS ψ
  calc
    _ ≤ ‖ContinuousLinearMap.adjoint A ψ-ContinuousLinearMap.adjoint S ψ‖+
        ‖ContinuousLinearMap.adjoint S ψ-c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η/2*1+η/2 := add_le_add
      (hi.trans (mul_le_mul_of_nonneg_left hψ (by positivity))) hdisc
    _ = _ := by ring



theorem section5_isometry_transport_norm
    {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (e : E ≃ₗᵢ[ℂ] E') (f : F ≃ₗᵢ[ℂ] F') (A : E →L[ℂ] F) :
    ‖section5_isometry_transport e f A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖f (A (e.symm x))‖ ≤ ‖A‖*‖x‖
  rw [f.norm_map]
  simpa only [e.symm.norm_map] using A.le_opNorm (e.symm x)

theorem section5_isometry_transport_sub
    {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    (e : E ≃ₗᵢ[ℂ] E') (f : F ≃ₗᵢ[ℂ] F') (A B : E →L[ℂ] F) :
    section5_isometry_transport e f (A-B) =
      section5_isometry_transport e f A-section5_isometry_transport e f B := by
  ext x
  simp [section5_isometry_transport]



theorem section5_tensor_matrix_norm
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (B : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ δ) :
    ‖section5_tensor_matrix A B‖ ≤ ‖A‖*‖B‖ :=
  (section5_isometry_transport_norm _ _ _).trans (TensorProduct.norm_mapL_le A B)



theorem section5_tensor_matrix_sub_left
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A A' : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (B : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ δ) :
    section5_tensor_matrix (A-A') B = section5_tensor_matrix A B-section5_tensor_matrix A' B := by
  have h : TensorProduct.mapL (A-A') B = TensorProduct.mapL A B-TensorProduct.mapL A' B := by
    calc
      _ = TensorProduct.mapL (A+(-1:ℂ) • A') B := by rw [neg_one_smul ℂ A', sub_eq_add_neg]
      _ = TensorProduct.mapL A B+(-1:ℂ) • TensorProduct.mapL A' B := by
        rw [TensorProduct.mapL_add_left, TensorProduct.mapL_smul_left]
      _ = _ := by rw [neg_one_smul ℂ (TensorProduct.mapL A' B), sub_eq_add_neg]
  simp only [section5_tensor_matrix, h, section5_isometry_transport_sub]

theorem section5_tensor_matrix_sub_right
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (B B' : EuclideanSpace ℂ γ →L[ℂ] EuclideanSpace ℂ δ) :
    section5_tensor_matrix A (B-B') = section5_tensor_matrix A B-section5_tensor_matrix A B' := by
  have h : TensorProduct.mapL A (B-B') = TensorProduct.mapL A B-TensorProduct.mapL A B' := by
    calc
      _ = TensorProduct.mapL A (B+(-1:ℂ) • B') := by rw [neg_one_smul ℂ B', sub_eq_add_neg]
      _ = TensorProduct.mapL A B+(-1:ℂ) • TensorProduct.mapL A B' := by
        rw [TensorProduct.mapL_add_right, TensorProduct.mapL_smul_right]
      _ = _ := by rw [neg_one_smul ℂ (TensorProduct.mapL A B'), sub_eq_add_neg]
  simp only [section5_tensor_matrix, h, section5_isometry_transport_sub]







theorem section5_tensor_cons_norm
    {α β : Type*} [Fintype α] [Fintype β] (n : ℕ)
    (A : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (B : EuclideanSpace ℂ (Fin n → α) →L[ℂ] EuclideanSpace ℂ (Fin n → β)) :
    ‖section5_tensor_cons n A B‖ ≤ ‖A‖*‖B‖ :=
  (section5_isometry_transport_norm _ _ _).trans (section5_tensor_matrix_norm A B)



theorem section5_tensor_cons_sub_left
    {α β : Type*} [Fintype α] [Fintype β] (n : ℕ)
    (A A' : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (B : EuclideanSpace ℂ (Fin n → α) →L[ℂ] EuclideanSpace ℂ (Fin n → β)) :
    section5_tensor_cons n (A-A') B = section5_tensor_cons n A B-section5_tensor_cons n A' B := by
  simp only [section5_tensor_cons, section5_tensor_matrix_sub_left, section5_isometry_transport_sub]

theorem section5_tensor_cons_sub_right
    {α β : Type*} [Fintype α] [Fintype β] (n : ℕ)
    (A : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (B B' : EuclideanSpace ℂ (Fin n → α) →L[ℂ] EuclideanSpace ℂ (Fin n → β)) :
    section5_tensor_cons n A (B-B') = section5_tensor_cons n A B-section5_tensor_cons n A B' := by
  simp only [section5_tensor_cons, section5_tensor_matrix_sub_right, section5_isometry_transport_sub]



theorem section5_tensor_power_norm {α β : Type*} [Fintype α] [Fintype β]
    (A : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β) (n : ℕ) :
    ‖section5_tensor_power A n‖ ≤ ‖A‖^n := by
  induction n with
  | zero =>
    simpa only [section5_tensor_power, pow_zero] using
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (section5_empty_tuple_equiv α β)).toLinearIsometry.norm_toContinuousLinearMap_le
  | succ n ih =>
    exact (section5_tensor_cons_norm n A _).trans
      ((mul_le_mul_of_nonneg_left ih (norm_nonneg A)).trans_eq (by rw [pow_succ]; ring))



theorem section5_tensor_power_hybrid {α β : Type*} [Fintype α] [Fintype β]
    (A S : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ β)
    (δ : ℝ) (hδ : 0 ≤ δ) (hA : ‖A‖ ≤ 1) (hAS : ‖A-S‖ ≤ δ) (n : ℕ) :
    ‖section5_tensor_power A n-section5_tensor_power S n‖ ≤ (1+δ)^n-1 := by
  have hS : ‖S‖ ≤ 1+δ := by
    calc
      _ = ‖A-(A-S)‖ := by congr 1; abel
      _ ≤ ‖A‖+‖A-S‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hA hAS
  induction n with
  | zero => simp [section5_tensor_power]
  | succ n ih =>
    have hp : ‖section5_tensor_power A n‖ ≤ 1 :=
      (section5_tensor_power_norm A n).trans (by simpa using pow_le_pow_left₀ (norm_nonneg A) hA n)
    have hid : section5_tensor_power A (n+1)-section5_tensor_power S (n+1) =
        section5_tensor_cons n (A-S) (section5_tensor_power A n) +
        section5_tensor_cons n S (section5_tensor_power A n-section5_tensor_power S n) := by
      rw [section5_tensor_cons_sub_left, section5_tensor_cons_sub_right]
      simp only [section5_tensor_power]
      abel
    rw [hid]
    calc
      _ ≤ ‖section5_tensor_cons n (A-S) (section5_tensor_power A n)‖+
          ‖section5_tensor_cons n S (section5_tensor_power A n-section5_tensor_power S n)‖ :=
        norm_add_le _ _
      _ ≤ ‖A-S‖*‖section5_tensor_power A n‖+
          ‖S‖*‖section5_tensor_power A n-section5_tensor_power S n‖ :=
        add_le_add (section5_tensor_cons_norm _ _ _) (section5_tensor_cons_norm _ _ _)
      _ ≤ δ*1+(1+δ)*((1+δ)^n-1) := add_le_add
        (mul_le_mul hAS hp (norm_nonneg _) hδ)
        (mul_le_mul hS ih (norm_nonneg _) (by positivity))
      _ = (1+δ)^(n+1)-1 := by rw [pow_succ]; ring



end ReusedHermiteHybrid

private def appendSplit (N a : ℕ) : Qubits (N+a) ≃ Qubits N × Qubits a where
  toFun z := (z ∘ Fin.castAddEmb a, fun j => z (Fin.natAdd N j))
  invFun u := Fin.append u.1 u.2
  left_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv u := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _

private noncomputable def pad {N : ℕ} (a : ℕ) (v : EuclideanSpace ℂ (Qubits N)) :
    EuclideanSpace ℂ (Qubits (N+a)) :=
  WithLp.toLp 2 fun z =>
    if ∀ j : Fin a, z (Fin.natAdd N j) = false then v (z ∘ Fin.castAddEmb a) else 0

private lemma pad_append {N a : ℕ} (v : EuclideanSpace ℂ (Qubits N)) (r : Qubits N) (s : Qubits a) :
    pad a v (Fin.append r s) = if s = (fun _ => false) then v r else 0 := by
  have hr : Fin.append r s ∘ Fin.castAddEmb a = r := by
    funext i
    exact Fin.append_left _ _ _
  have hs : (∀ j : Fin a, Fin.append r s (Fin.natAdd N j) = false) ↔
      s = (fun _ => false) := by
    simp only [Fin.append_right]
    exact ⟨fun h => funext h, fun h j => congrFun h j⟩
  change (if ∀ j : Fin a, Fin.append r s (Fin.natAdd N j) = false
    then v (Fin.append r s ∘ Fin.castAddEmb a) else 0) = _
  rw [hr]
  by_cases h : s = (fun _ : Fin a => false)
  · rw [if_pos h,if_pos (hs.mpr h)]
  · rw [if_neg h,if_neg (fun h' => h (hs.mp h'))]

private lemma pad_inner {N : ℕ} (a : ℕ) (v w : EuclideanSpace ℂ (Qubits N)) :
    inner ℂ (pad a v) (pad a w) = inner ℂ v w := by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply']
  rw [← Equiv.sum_comp (appendSplit N a).symm (fun i => (starRingEnd ℂ) (pad a v i) * pad a w i),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  let s0 : Qubits a := fun _ => false
  change (∑ s : Qubits a, (starRingEnd ℂ) (pad a v (Fin.append r s)) * pad a w (Fin.append r s)) = _
  rw [Finset.sum_eq_single s0]
  · simp [pad_append,s0]
  · intro s _ hs
    have hz : s ≠ (fun _ : Fin a => false) := hs
    simp [pad_append,hz]
  · exact fun h => (h (Finset.mem_univ _)).elim

private lemma pad_norm {N : ℕ} (a : ℕ) (v : EuclideanSpace ℂ (Qubits N)) :
    ‖pad a v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, pad_inner]

private noncomputable def colMap {I J : Type*} [Fintype I] [Fintype J] (g : I → J → ℂ) :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ J :=
  (Matrix.toLpLin 2 2 (fun j i => g i j : Matrix J I ℂ)).toContinuousLinearMap

private lemma colMap_apply {I J : Type*} [Fintype I] [Fintype J] (g : I → J → ℂ)
    (v : EuclideanSpace ℂ I) (j : J) : colMap g v j = ∑ i, g i j * v i := rfl

private lemma colMap_basis {I J : Type*} [Fintype I] [Fintype J] (g : I → J → ℂ) (i : I) (j : J) :
    colMap g (EuclideanSpace.basisFun I ℂ i) j = g i j := by
  classical
  rw [colMap_apply,EuclideanSpace.basisFun_apply,Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [PiLp.single_apply,hk,Ne.symm hk]
  · exact fun h => (h (Finset.mem_univ _)).elim

private lemma op_norm_unit {I J : Type*} [Fintype I] [Fintype J]
    (T : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ J) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ v, ‖v‖=1 → ‖T v‖ ≤ δ) : ‖T‖ ≤ δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let r : ℂ := (‖v‖⁻¹ : ℝ)
    have hr : ‖r‖ = ‖v‖⁻¹ := by simp [r,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    have hunit : ‖r • v‖ = 1 := by rw [norm_smul,hr,inv_mul_cancel₀ hp.ne']
    have hv' := h _ hunit
    rw [map_smul,norm_smul,hr,← one_div,div_mul_eq_mul_div,one_mul] at hv'
    exact (div_le_iff₀ hp).mp hv'

private def place (n q a : ℕ) : Fin n × Fin (q+a) ≃ Fin (n*q+n*a) :=
  (((Equiv.refl (Fin n)).prodCongr (finSumFinEquiv : Fin q ⊕ Fin a ≃ Fin (q+a)).symm).trans
    (Equiv.prodSumDistrib (Fin n) (Fin q) (Fin a))).trans
      ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)

private lemma place_data (n q a : ℕ) (i : Fin n) (j : Fin q) :
    place n q a (i,j.castAdd a) = (finProdFinEquiv (i,j)).castAdd (n*a) := by
  simp [place,Equiv.prodSumDistrib]

private lemma place_work (n q a : ℕ) (i : Fin n) (j : Fin a) :
    place n q a (i,Fin.natAdd q j) = Fin.natAdd (n*q) (finProdFinEquiv (i,j)) := by
  simp [place,Equiv.prodSumDistrib]

private def pack {n q a : ℕ} : (Fin n → Qubits (q+a)) ≃ Qubits (n*q+n*a) where
  toFun x k := x ((place n q a).symm k).1 ((place n q a).symm k).2
  invFun x i j := x (place n q a (i,j))
  left_inv x := by funext i j; simp
  right_inv x := by
    funext j
    exact congrArg x ((place n q a).apply_symm_apply j)

private lemma pack_append {n q a : ℕ} (r : Fin n → Qubits q) (s : Fin n → Qubits a) :
    (pack : (Fin n → Qubits (q+a)) ≃ _) (fun i => Fin.append (r i) (s i)) =
      Fin.append (flatReg n q r) (flatReg n a s) := by
  apply (pack : (Fin n → Qubits (q+a)) ≃ _).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · change Fin.append (r i) (s i) (k.castAdd a) =
      Fin.append (flatReg n q r) (flatReg n a s) (place n q a (i,k.castAdd a))
    simp only [place_data,Fin.append_left,flatReg,Equiv.symm_apply_apply]
  · change Fin.append (r i) (s i) (Fin.natAdd q k) =
      Fin.append (flatReg n q r) (flatReg n a s) (place n q a (i,Fin.natAdd q k))
    simp only [place_work,Fin.append_right,flatReg,Equiv.symm_apply_apply]

private lemma reverse_adjoint {L : ℕ} (C : Circuit gates12 L) :
    Circuit.unitary (C.reverse.map Thm49Primitives.GateApp.adj) = star C.unitary := by
  induction C with
  | nil => simp [Circuit.unitary]
  | cons g c ih =>
    rw [List.reverse_cons,List.map_append,circuit_unitary_append,circuit_unitary_cons,star_mul,ih]
    simp [circuit_unitary_cons,Circuit.unitary,Thm49Primitives.GateApp.adj,embedOp_star]
theorem solution
    (n q a D : ℕ) (hn : 1 ≤ n) (hD : D ≤ 2^q) (η : ℝ) (hη : 0 < η) (hη' : η < 1/2)
    (U : Circuit gates12 (q+a))
    (hU : ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
      ‖act U.unitary (∑ k : Fin D, c k •
          ket (Fin.append (natToBits q k) (fun _ : Fin a => false))) -
        ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+a) =>
          if ∀ j : Fin a, z (Fin.natAdd q j) = false then
            discreteHermiteKet q k (z ∘ Fin.castAddEmb a) else 0)‖ ≤ η/(4*n)) :
    ∃ V : Circuit gates12 (n*q+n*a), V.size ≤ n*U.size ∧
      ∀ ψ : EuclideanSpace ℂ (Qubits (n*q)), ‖ψ‖ ≤ 1 →
        Real.sqrt (∑ α : Fin n → Fin D,
          ‖act V.unitary (WithLp.toLp 2 fun z : Qubits (n*q+n*a) =>
              if ∀ j : Fin (n*a), z (Fin.natAdd (n*q) j) = false then
                ψ (z ∘ Fin.castAddEmb (n*a)) else 0)
              (Fin.append (flatReg n q fun i => natToBits q (α i)) (fun _ : Fin (n*a) => false)) -
            inner ℂ (section5_flat_hermite_tensor n q D α) ψ‖^2) ≤ η/2 := by
  classical
  let d (i : Fin D) : Qubits (q+a) :=
    Fin.append (natToBits q i) (fun _ : Fin a => false)
  have hd : Function.Injective d := by
    intro i j h
    have hh : natToBits q i = natToBits q j := by
      funext k
      simpa only [d,Fin.append_left] using congrFun h (k.castAdd a)
    have hv := congrArg Fin.val (congrArg (bitsEquivFin q) hh)
    exact Fin.ext (by
      simpa [natToBits,Nat.mod_eq_of_lt (i.isLt.trans_le hD),
        Nat.mod_eq_of_lt (j.isLt.trans_le hD)] using hv)
  let A := colMap (fun i z => U.unitary z (d i))
  let S := colMap (fun (i : Fin D) z => pad a (discreteHermiteKet q i) z)
  have hact (i : Qubits (q+a)) (z : Qubits (q+a)) : act U.unitary (ket i) z = U.unitary z i := by
    change (∑ j, U.unitary z j * (ket i : EuclideanSpace ℂ (Qubits (q+a))) j) = _
    rw [Finset.sum_eq_single i]
    · simp [ket]
    · intro j _ hj
      simp [ket,PiLp.single_apply,hj,Ne.symm hj]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have ha (v : EuclideanSpace ℂ (Fin D)) : A v = act U.unitary (∑ i, v i • ket (d i)) := by
    rw [act_sum]
    simp_rw [act_smul]
    ext z
    simp [A,colMap_apply,hact,mul_comm]
  have hs (v : EuclideanSpace ℂ (Fin D)) : S v = ∑ i, v i • pad a (discreteHermiteKet q i) := by
    ext z
    simp [S,colMap_apply,mul_comm]
  have hnA : ‖A‖ ≤ 1 := by
    apply op_norm_unit _ _ (by norm_num)
    intro v hv
    let ψ : EuclideanSpace ℂ (Qubits (q+a)) := ∑ i, v i • ket (d i)
    have hord : Orthonormal ℂ (fun i => (ket (d i) : EuclideanSpace ℂ (Qubits (q+a)))) := by
      simpa only [ket, ← EuclideanSpace.basisFun_apply,Function.comp_def] using
        (EuclideanSpace.basisFun (Qubits (q+a)) ℂ).orthonormal.comp d hd
    have hψ : ‖ψ‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
      rw [@norm_sq_eq_re_inner ℂ, show inner ℂ ψ ψ = ∑ i, (starRingEnd ℂ) (v i)*v i from
        hord.inner_sum (fun i => v i) (fun i => v i) Finset.univ]
      have h := EuclideanSpace.norm_sq_eq v
      rw [hv] at h
      rw [h]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm,Complex.mul_conj]
      change (Complex.normSq (v i) : ℂ).re = _
      rw [Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    rw [ha,act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup U)]
    exact hψ.le
  have hAS : ‖A-S‖ ≤ η/(4*n) := by
    apply op_norm_unit _ _ (by positivity)
    intro v hv
    have hvc : (∑ k, ‖v k‖^2) = 1 := by
      rw [← EuclideanSpace.norm_sq_eq,hv]
      norm_num
    change ‖A v-S v‖ ≤ _
    rw [ha,hs]
    exact hU (fun i => v i) hvc
  obtain ⟨C,hC,hentry⟩ :=
    parallel_circuit_product_entries n (q+a) (n*q+n*a) (place n q a) U
  let V : Circuit gates12 (n*q+n*a) := C.reverse.map Thm49Primitives.GateApp.adj
  refine ⟨V,by simp [V,Circuit.size] at hC ⊢; exact hC.le,?_⟩
  intro ψ hψ
  let ψp := pad (n*a) ψ
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (pack : (Fin n → Qubits (q+a)) ≃ Qubits (n*q+n*a))
  let ξ := e.symm ψp
  have hnξ : ‖ξ‖ ≤ 1 := by rw [show ‖ξ‖ = ‖ψp‖ from e.symm.norm_map _,pad_norm]; exact hψ
  let N := section5_tensor_power A n
  let M := section5_tensor_power S n
  have hb : ‖ContinuousLinearMap.adjoint N ξ - ContinuousLinearMap.adjoint M ξ‖ ≤ η/2 := by
    have hT := (ReusedHermiteHybrid.section5_tensor_power_hybrid A S (η/(4*n))
      (by positivity) hnA hAS n).trans (ReusedHermiteHybrid.section5_hermite_hybrid_budget n hn η hη hη')
    exact (ReusedHermiteHybrid.section5_projected_inverse_stability N M (η/2) hT ξ).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hnξ (show 0 ≤ η/2 by positivity)])
  have hcoeffA (α : Fin n → Fin D) :
      (ContinuousLinearMap.adjoint N ξ) α =
        act V.unitary ψp
          (Fin.append (flatReg n q fun i => natToBits q (α i)) (fun _ : Fin (n*a) => false)) := by
    rw [← EuclideanSpace.basisFun_inner,ContinuousLinearMap.adjoint_inner_right,
      PiLp.inner_apply]
    simp only [RCLike.inner_apply']
    let r := Fin.append (flatReg n q fun i => natToBits q (α i)) (fun _ : Fin (n*a) => false)
    change (∑ x : Fin n → Qubits (q+a), (starRingEnd ℂ) (N (EuclideanSpace.basisFun _ ℂ α) x) * ξ x) =
      ∑ z : Qubits (n*q+n*a), V.unitary r z * ψp z
    rw [← Equiv.sum_comp (pack : (Fin n → Qubits (q+a)) ≃ Qubits (n*q+n*a))
      (fun z => V.unitary r z * ψp z)]
    apply Finset.sum_congr rfl
    intro x _
    have hp : (pack : (Fin n → Qubits (q+a)) ≃ _) (fun i => d (α i)) = r := by
      rw [show (fun i => d (α i)) = (fun i =>
        Fin.append (natToBits q (α i)) (fun _ : Fin a => false)) from rfl,pack_append]
      rfl
    have he := hentry x (fun i => d (α i))
    change C.unitary (pack x) (pack fun i => d (α i)) = _ at he
    rw [hp] at he
    have hv : V.unitary = star C.unitary := reverse_adjoint C
    rw [hv,Matrix.star_apply,he]
    have hξ : ξ x = ψp (pack x) := by
      change ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (pack : (Fin n → Qubits (q+a)) ≃ _)).symm ψp) x = _
      rw [LinearIsometryEquiv.piLpCongrLeft_symm] <;> rfl
    rw [hξ]
    change (starRingEnd ℂ) (section5_tensor_power A n (EuclideanSpace.basisFun _ ℂ α) x) * ψp (pack x) =
      (starRingEnd ℂ) (∏ i, U.unitary (x i) (d (α i))) * ψp (pack x)
    rw [section5_tensor_power_basis_entry]
    simp only [A,colMap_basis]
  have hcoeffS (α : Fin n → Fin D) :
      (ContinuousLinearMap.adjoint M ξ) α =
        inner ℂ (section5_flat_hermite_tensor n q D α) ψ := by
    rw [← EuclideanSpace.basisFun_inner,ContinuousLinearMap.adjoint_inner_right,
      ← e.inner_map_map]
    have heξ : e ξ = ψp := e.apply_symm_apply _
    rw [heξ]
    have he : e (M (EuclideanSpace.basisFun _ ℂ α)) =
        pad (n*a) (section5_flat_hermite_tensor n q D α) := by
      ext z
      obtain ⟨x,rfl⟩ := (pack : (Fin n → Qubits (q+a)) ≃ _).surjective z
      let r : Fin n → Qubits q := fun i => (appendSplit q a (x i)).1
      let s : Fin n → Qubits a := fun i => (appendSplit q a (x i)).2
      have hx (i : Fin n) : Fin.append (r i) (s i) = x i := (appendSplit q a).symm_apply_apply _
      have hp : (pack : (Fin n → Qubits (q+a)) ≃ _) x =
          Fin.append (flatReg n q r) (flatReg n a s) := by
        rw [← pack_append]
        exact congrArg pack (funext fun i => (hx i).symm)
      have hf : section5_flat_hermite_tensor n q D α (flatReg n q r) =
          ∏ i, discreteHermiteKet q (α i) (r i) := by
        change section5_discrete_hermite_tensor n q D α ((section5_register_equiv n q).symm (flatReg n q r)) = _
        rw [show flatReg n q r = section5_register_equiv n q r from rfl, Equiv.symm_apply_apply]
        rfl
      have hh : flatReg n a s = (fun _ : Fin (n*a) => false) ↔
          ∀ i, s i = (fun _ : Fin a => false) := by
        constructor
        · intro h i
          funext j
          simpa only [flatReg,Equiv.symm_apply_apply] using congrFun h (finProdFinEquiv (i,j))
        · intro h
          funext j
          change s (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 = false
          rw [h]
      change M (EuclideanSpace.basisFun _ ℂ α) ((pack : (Fin n → Qubits (q+a)) ≃ _).symm (pack x)) =
        pad (n*a) (section5_flat_hermite_tensor n q D α) (pack x)
      rw [Equiv.symm_apply_apply,hp,pad_append,hf]
      change section5_tensor_power S n (EuclideanSpace.basisFun _ ℂ α) x = _
      rw [section5_tensor_power_basis_entry]
      simp only [S,colMap_basis]
      simp_rw [← hx, pad_append]
      by_cases h : ∀ i, s i = (fun _ : Fin a => false)
      · rw [if_pos (hh.mpr h)]
        exact Finset.prod_congr rfl (fun i _ => if_pos (h i))
      · rw [if_neg (fun ht => h (hh.mp ht))]
        push_neg at h
        obtain ⟨i,hi⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [he,pad_inner]
  have hsq := EuclideanSpace.norm_sq_eq
    (ContinuousLinearMap.adjoint N ξ - ContinuousLinearMap.adjoint M ξ)
  have ht := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] at ht
  change Real.sqrt (∑ α, ‖act V.unitary ψp
    (Fin.append (flatReg n q fun i => natToBits q (α i)) (fun _ : Fin (n*a) => false)) -
        inner ℂ (section5_flat_hermite_tensor n q D α) ψ‖^2) ≤ η/2
  exact (le_of_eq (by simpa only [PiLp.sub_apply,hcoeffA,hcoeffS] using ht.symm)).trans hb
