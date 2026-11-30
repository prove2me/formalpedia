-- Prove2me | solution 1 for LindbladTolerant.Testing.PROT.binary_flag_protocol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:14.448133+00:00
-- url     : https://prove2.me/submissions/2272362c-f512-4a39-ae30-7278c8e1ec6d

import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols

set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped ComplexOrder Matrix BigOperators ENNReal MatrixOrder Kronecker
open MeasureTheory
open LindbladTolerant.Testing

noncomputable section

namespace BFPAux

lemma trace_submatrix_equiv {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X X ℂ) (e : Y ≃ X) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma applySuper_smul_super (c : ℂ) (G : Super X Y) (x : Op X) :
    applySuper (c • G) x = c • applySuper G x := by
  ext i j; simp [applySuper, Finset.mul_sum, mul_assoc]

lemma applySuper_smul_state (c : ℂ) (G : Super X Y) (x : Op X) :
    applySuper G (c • x) = c • applySuper G x := by
  ext i j; simp [applySuper, Finset.mul_sum, mul_left_comm]

lemma tensorId_smul_state {K : Type} [Fintype K] [DecidableEq K] (G : Super X Y) (c : ℂ)
    (x : Op (X × K)) : tensorId G (c • x) = c • tensorId G x := by
  ext i j; simp [tensorId, Finset.mul_sum, mul_left_comm]

lemma tensorId_smul_super {K : Type} [Fintype K] [DecidableEq K] (c : ℂ) (G : Super X Y)
    (x : Op (X × K)) : tensorId (c • G) x = c • tensorId G x := by
  ext i j; simp [tensorId, Finset.mul_sum, mul_assoc]

lemma tensorId_zero_super {K : Type} [Fintype K] [DecidableEq K] (x : Op (X × K)) :
    tensorId (0 : Super X Y) x = 0 := by
  ext i j; simp [tensorId]

lemma isCP_smul (c : ℂ) (hc : 0 ≤ c) (G : Super X Y) (hG : IsCP G) : IsCP (c • G) := by
  intro r x hx; rw [tensorId_smul_super]; exact (hG r x hx).smul hc

lemma isCP_zero : IsCP (0 : Super X Y) := by
  intro r x hx; rw [tensorId_zero_super]; exact Matrix.PosSemidef.zero

lemma tensorId_submatrix_mem {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K']
    [DecidableEq K'] (G : Super X Y) (f : K' → K) (x : Op (X × K)) :
    tensorId G (x.submatrix (Prod.map id f) (Prod.map id f)) =
      (tensorId G x).submatrix (Prod.map id f) (Prod.map id f) := by
  ext i j; simp [tensorId, Matrix.submatrix_apply]

lemma isCP_any {K : Type} [Fintype K] [DecidableEq K] (G : Super X Y) (hG : IsCP G)
    (x : Op (X × K)) (hx : x.PosSemidef) : (tensorId G x).PosSemidef := by
  let e := Fintype.equivFin K
  let x' : Op (X × Fin (Fintype.card K)) :=
    x.submatrix (Prod.map id e.symm) (Prod.map id e.symm)
  have hx' : x'.PosSemidef := hx.submatrix _
  have hxx : x = x'.submatrix (Prod.map id e) (Prod.map id e) := by
    ext i j; simp [x', Prod.map]
  rw [hxx, tensorId_submatrix_mem]
  exact (hG _ x' hx').submatrix _

lemma applySuper_psd (G : Super X Y) (hG : IsCP G) (y : Op X) (hy : y.PosSemidef) :
    (applySuper G y).PosSemidef := by
  have h1 := hG 1 (y.submatrix Prod.fst Prod.fst) (hy.submatrix _)
  have : applySuper G y = (tensorId G (y.submatrix Prod.fst Prod.fst)).submatrix
      (fun a => (a, (0 : Fin 1))) (fun a => (a, (0 : Fin 1))) := by
    ext i j; simp [applySuper, tensorId]
  rw [this]; exact h1.submatrix _

end

lemma re_trace_mul_nonneg {X : Type} [Fintype X] [DecidableEq X] {A B : Op X}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h := (hB.mul_mul_conjTranspose_same a).trace_nonneg
  exact (Complex.le_def.mp h).1

def liftE {Q Mem Slot : Type} [DecidableEq Q] [DecidableEq Mem] (A : Matrix Slot Slot ℂ) :
    Op (Q × (Mem × Slot)) :=
  Matrix.of (fun i j => if i.1 = j.1 ∧ i.2.1 = j.2.1 then A i.2.2 j.2.2 else 0)

section
variable {Q Mem Slot : Type} [Fintype Q] [DecidableEq Q] [Fintype Mem] [DecidableEq Mem]
  [Fintype Slot] [DecidableEq Slot]

lemma liftE_eq_kron (A : Matrix Slot Slot ℂ) :
    (liftE A : Op (Q × (Mem × Slot))) = ((1 : Op (Q × Mem)) ⊗ₖ A).submatrix
      (Equiv.prodAssoc Q Mem Slot).symm (Equiv.prodAssoc Q Mem Slot).symm := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [liftE, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

lemma liftE_psd {A : Matrix Slot Slot ℂ} (hA : A.PosSemidef) :
    (liftE A : Op (Q × (Mem × Slot))).PosSemidef := by
  rw [liftE_eq_kron]; exact (Matrix.PosSemidef.one.kronecker hA).submatrix _

lemma one_sub_liftE (A : Matrix Slot Slot ℂ) :
    1 - (liftE A : Op (Q × (Mem × Slot))) = liftE (1 - A) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [liftE, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all
end

def relS {X Y : Type} (φ : Y ≃ X) (F : Super X X) : Super Y Y :=
  fun ij rs => F (φ ij.1, φ ij.2) (φ rs.1, φ rs.2)

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

lemma applySuper_relS (φ : Y ≃ X) (F : Super X X) (ρ : Op X) :
    applySuper (relS φ F) (ρ.submatrix φ φ) = (applySuper F ρ).submatrix φ φ := by
  ext i j
  simp only [applySuper, relS, Matrix.submatrix_apply]
  exact Fintype.sum_equiv φ _ _ (fun r => Fintype.sum_equiv φ _ _ (fun s => rfl))

lemma applySuper_relS' (φ : Y ≃ X) (F : Super X X) (x : Op Y) :
    applySuper (relS φ F) x = (applySuper F (x.submatrix φ.symm φ.symm)).submatrix φ φ := by
  conv_lhs => rw [show x = (x.submatrix φ.symm φ.symm).submatrix φ φ by ext; simp]
  exact applySuper_relS _ _ _

lemma isCP_relS (φ : Y ≃ X) (F : Super X X) (hF : IsCP F) : IsCP (relS φ F) := by
  intro r x hx
  have : tensorId (relS φ F) x = (tensorId F (x.submatrix (Prod.map φ.symm id)
      (Prod.map φ.symm id))).submatrix (Prod.map φ id) (Prod.map φ id) := by
    ext i j
    simp only [tensorId, relS, Matrix.submatrix_apply, Prod.map]
    exact Fintype.sum_equiv φ _ _ (fun r => Fintype.sum_equiv φ _ _ (fun s => by simp))
  rw [this]; exact (hF r _ (hx.submatrix _)).submatrix _
end

/-! ## The dominating measure on outcomes -/

def baseM : Measure ℕ := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure baseM := by
  constructor
  simp only [baseM, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

lemma integrable_baseM (f : ℕ → ℝ) : Integrable f baseM :=
  ((integrable_dirac enorm_lt_top).add_measure (integrable_dirac enorm_lt_top)).smul_measure
    (by simp)

lemma integral_baseM (f : ℕ → ℝ) : ∫ o, f o ∂baseM = (f 0 + f 1) / 2 := by
  rw [baseM, integral_smul_measure,
    integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top),
    integral_dirac, integral_dirac]
  simp; ring

lemma lintegral_baseM (f : ℕ → ℝ≥0∞) : ∫⁻ o, f o ∂baseM = 2⁻¹ * (f 0 + f 1) := by
  rw [baseM, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    smul_eq_mul]

/-! ## Homogeneity of runOutcome -/

lemma runOutcome_smul {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (p : Protocol n Ω)
    (g : Super (Qubits n) (Qubits n)) (yes : Bool) (q : ℕ) :
    ∀ (h : List Ω) (ρ : Op (Qubits n × Fin (p.memory h))) (c : ℝ), 0 ≤ c →
      runOutcome p g yes q h ((c : ℂ) • ρ) = ENNReal.ofReal c * runOutcome p g yes q h ρ := by
  induction q with
  | zero =>
    intro h ρ c hc
    simp only [runOutcome]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ENNReal.ofReal_mul hc]
  | succ q ih =>
    intro h ρ c hc
    simp only [runOutcome]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext o
    rw [tensorId_smul_state, applySuper_smul_state, ih _ _ c hc]

end BFPAux

namespace BFPAux

section Construction
variable {n : ℕ} {Mem Slot : Type} [Fintype Mem] [DecidableEq Mem] [Nonempty Mem] [Fintype Slot]
  [DecidableEq Slot] [Nonempty Slot]

variable (Mem Slot) in
def mp : ℕ+ := ⟨Fintype.card (Mem × Slot), Fintype.card_pos⟩

variable (n) in
def phiE : Qubits n × Fin (mp Mem Slot) ≃ Qubits n × (Mem × Slot) :=
  (Equiv.refl _).prodCongr (Fintype.equivFinOfCardEq (α := Mem × Slot) rfl).symm

def boolHist (h : List ℕ) : List Bool := h.map (fun o => decide (o = 1))

def enc (l : List Bool) : List ℕ := l.map (fun b => if b then 1 else 0)

lemma boolHist_enc (l : List Bool) : boolHist (enc l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp_all [boolHist, enc]

lemma tensorId_phiE (G : Super (Qubits n) (Qubits n)) (ρ : Op (Qubits n × (Mem × Slot))) :
    tensorId G (ρ.submatrix (phiE n (Mem := Mem) (Slot := Slot)) (phiE n)) =
      (tensorId G ρ).submatrix (phiE n) (phiE n) := by
  ext i j; rfl

def brS (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (h : List ℕ) (o : ℕ) : Super (Qubits n × Fin (mp Mem Slot)) (Qubits n × Fin (mp Mem Slot)) :=
  if o = 0 then (2 : ℂ) • relS (phiE n) (F (boolHist h) false)
  else if o = 1 then (2 : ℂ) • relS (phiE n) (F (boolHist h) true) else 0

def inst (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b))
    (hTP : ∀ (h : List Bool) (x : Op (Qubits n × (Mem × Slot))),
      (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace)
    (h : List ℕ) :
    QuantumInstrument (Qubits n × Fin (mp Mem Slot)) (fun _ : ℕ => Qubits n × Fin (mp Mem Slot)) where
  base := baseM
  probability := inferInstance
  branch := brS F h
  outputDimensionMeasurable := measurable_of_countable _
  coefficientMeasurable := fun _ _ _ => measurable_of_countable _
  completelyPositive := by
    intro o
    unfold brS
    split_ifs
    · exact isCP_smul _ (by norm_num) _ (isCP_relS _ _ (hF _ _))
    · exact isCP_smul _ (by norm_num) _ (isCP_relS _ _ (hF _ _))
    · exact isCP_zero
  integrableMass := fun _ _ => integrable_baseM _
  normalized := by
    intro x _
    rw [integral_baseM]
    have h0 : brS F h 0 = (2 : ℂ) • relS (phiE n) (F (boolHist h) false) := by simp [brS]
    have h1 : brS F h 1 = (2 : ℂ) • relS (phiE n) (F (boolHist h) true) := by simp [brS]
    rw [h0, h1, applySuper_smul_super, applySuper_smul_super, Matrix.trace_smul,
      Matrix.trace_smul, applySuper_relS', applySuper_relS', trace_submatrix_equiv,
      trace_submatrix_equiv]
    have := congrArg Complex.re (hTP (boolHist h) (x.submatrix (phiE n).symm (phiE n).symm))
    rw [Complex.add_re, trace_submatrix_equiv] at this
    simp only [smul_eq_mul, Complex.mul_re] at *
    norm_num
    linarith

def prot (M : ℕ) (t : ℝ) (init : Op (Qubits n × (Mem × Slot)))
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b))
    (hTP : ∀ (h : List Bool) (x : Op (Qubits n × (Mem × Slot))),
      (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace)
    (E : (Fin M → Bool) → Op Slot) : Protocol n ℕ where
  queries := M
  memory := fun _ => mp Mem Slot
  initial := init.submatrix (phiE n) (phiE n)
  duration := fun _ => t
  instrument := fun h => inst F hF hTP h
  effect := fun h => (liftE (Q := Qubits n) (Mem := Mem)
    (E (fun i => (boolHist h).getD i false))).submatrix (phiE n) (phiE n)

end Construction
end BFPAux

namespace BFPAux

section Run
variable {n : ℕ} {Mem Slot : Type} [Fintype Mem] [DecidableEq Mem] [Nonempty Mem] [Fintype Slot]
  [DecidableEq Slot] [Nonempty Slot]

def stepS (g : Super (Qubits n) (Qubits n)) (t : ℝ)
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (st : List Bool × Op (Qubits n × (Mem × Slot))) (c : Bool) :
    List Bool × Op (Qubits n × (Mem × Slot)) :=
  (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2))

lemma sum_split {q : ℕ} (G : (Fin (q + 1) → Bool) → ℝ≥0∞) :
    ∑ f, G f = ∑ f : Fin q → Bool, G (Fin.cons false f) + ∑ f : Fin q → Bool, G (Fin.cons true f) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

lemma enc_append (l : List Bool) (b : Bool) :
    enc l ++ [if b then 1 else 0] = enc (l ++ [b]) := by simp [enc]

def RO (M : ℕ) (t : ℝ) (init : Op (Qubits n × (Mem × Slot)))
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b))
    (hTP : ∀ (h : List Bool) (x : Op (Qubits n × (Mem × Slot))),
      (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace)
    (E : (Fin M → Bool) → Op Slot) (g : Super (Qubits n) (Qubits n)) (yes : Bool) (q : ℕ)
    (h : List ℕ) (ρ : Op (Qubits n × Fin (mp Mem Slot))) : ℝ≥0∞ :=
  runOutcome (prot M t init F hF hTP E) g yes q h ρ

lemma RO_zero (M : ℕ) (t : ℝ) (init : Op (Qubits n × (Mem × Slot)))
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b))
    (hTP : ∀ (h : List Bool) (x : Op (Qubits n × (Mem × Slot))),
      (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace)
    (E : (Fin M → Bool) → Op Slot) (g : Super (Qubits n) (Qubits n)) (yes : Bool)
    (h : List ℕ) (ρ : Op (Qubits n × Fin (mp Mem Slot))) :
    RO M t init F hF hTP E g yes 0 h ρ = ENNReal.ofReal (((if yes then (liftE (Q := Qubits n) (Mem := Mem)
                (E (fun i => (boolHist h).getD i false))).submatrix (phiE n) (phiE n)
              else (1 : Op (Qubits n × Fin (mp Mem Slot))) - (liftE (Q := Qubits n) (Mem := Mem)
                (E (fun i => (boolHist h).getD i false))).submatrix (phiE n) (phiE n)) *
          ρ).trace.re) := rfl

lemma RO_succ (M : ℕ) (t : ℝ) (init : Op (Qubits n × (Mem × Slot)))
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b))
    (hTP : ∀ (h : List Bool) (x : Op (Qubits n × (Mem × Slot))),
      (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace)
    (E : (Fin M → Bool) → Op Slot) (g : Super (Qubits n) (Qubits n)) (yes : Bool) (q : ℕ)
    (h : List ℕ) (ρ : Op (Qubits n × Fin (mp Mem Slot))) :
    RO M t init F hF hTP E g yes (q + 1) h ρ = ∫⁻ o, RO M t init F hF hTP E g yes q (h ++ [o])
      (applySuper (brS F h o) (tensorId (evolution g t) ρ)) ∂baseM := rfl

lemma key (M : ℕ) (t : ℝ) (init : Op (Qubits n × (Mem × Slot)))
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b))
    (hTP : ∀ (h : List Bool) (x : Op (Qubits n × (Mem × Slot))),
      (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace)
    (E : (Fin M → Bool) → Op Slot) (g : Super (Qubits n) (Qubits n)) (yes : Bool) (q : ℕ) :
    ∀ (l : List Bool) (ρ : Op (Qubits n × (Mem × Slot))),
      RO M t init F hF hTP E g yes q (enc l) (ρ.submatrix (phiE n) (phiE n)) =
        ∑ f : Fin q → Bool, ENNReal.ofReal
          (((if yes then (liftE (Q := Qubits n) (Mem := Mem)
                (E (fun i => (l ++ List.ofFn f).getD i false))).submatrix (phiE n) (phiE n)
              else (1 : Op (Qubits n × Fin (mp Mem Slot))) - (liftE (Q := Qubits n) (Mem := Mem)
                (E (fun i => (l ++ List.ofFn f).getD i false))).submatrix (phiE n) (phiE n)) *
            (((List.ofFn f).foldl (stepS g t F) (l, ρ)).2.submatrix (phiE n) (phiE n))).trace.re) := by
  induction q with
  | zero =>
    intro l ρ
    rw [RO_zero, Fintype.sum_unique]
    simp only [List.ofFn_zero, List.append_nil, List.foldl_nil]
    rw [boolHist_enc]
  | succ q ih =>
    intro l ρ
    rw [RO_succ, lintegral_baseM]
    have hb : ∀ b : Bool, applySuper (brS F (enc l) (if b then 1 else 0))
        (tensorId (evolution g t) (ρ.submatrix (phiE n) (phiE n))) =
        ((2 : ℝ) : ℂ) • (stepS g t F (l, ρ) b).2.submatrix (phiE n) (phiE n) := by
      intro b
      have : brS F (enc l) (if b then 1 else 0) = (2 : ℂ) • relS (phiE n) (F l b) := by
        cases b <;> simp [brS, boolHist_enc]
      rw [this, applySuper_smul_super, tensorId_phiE, applySuper_relS]
      simp [stepS]
    have h0 := hb false
    have h1 := hb true
    simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
    have hs : ∀ (h' : List ℕ) (ρ' : Op (Qubits n × Fin (mp Mem Slot))),
        RO M t init F hF hTP E g yes q h' (((2 : ℝ) : ℂ) • ρ') =
          ENNReal.ofReal 2 * RO M t init F hF hTP E g yes q h' ρ' :=
      fun h' ρ' => runOutcome_smul _ _ _ _ _ _ _ (by norm_num : (0:ℝ) ≤ 2)
    rw [h0, h1, hs, hs, ENNReal.ofReal_ofNat,
      ← mul_add, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    have e0 := enc_append l false
    have e1 := enc_append l true
    simp only [Bool.false_eq_true, if_false, if_true] at e0 e1
    rw [e0, e1, ih, ih, sum_split]
    simp only [List.ofFn_cons, List.foldl_cons, List.append_assoc, List.singleton_append]
    rfl

lemma fold_psd (g : Super (Qubits n) (Qubits n)) (t : ℝ) (hg : IsCP (evolution g t))
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b)) (cs : List Bool) :
    ∀ st : List Bool × Op (Qubits n × (Mem × Slot)), st.2.PosSemidef →
      (cs.foldl (stepS g t F) st).2.PosSemidef := by
  induction cs with
  | nil => intro st h; exact h
  | cons c cs ih =>
    intro st h
    rw [List.foldl_cons]
    exact ih _ (applySuper_psd _ (hF _ _) _ (isCP_any _ hg _ h))

lemma getD_ofFn {M : ℕ} (f : Fin M → Bool) (i : Fin M) : (List.ofFn f).getD i false = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

lemma one_sub_submatrix {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Op X) (φ : Y ≃ X) : (1 : Op Y) - A.submatrix φ φ = (1 - A).submatrix φ φ := by
  ext i j; simp [Matrix.one_apply]

end Run
end BFPAux

open BFPAux in
theorem solution {n : ℕ} {Mem Slot : Type} [Fintype Mem] [DecidableEq Mem]
    [Nonempty Mem] [Fintype Slot] [DecidableEq Slot] [Nonempty Slot]
    (M : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (init : Op (Qubits n × (Mem × Slot))) (hinit : IsDensity init)
    (F : List Bool → Bool → Super (Qubits n × (Mem × Slot)) (Qubits n × (Mem × Slot)))
    (hF : ∀ h b, IsCP (F h b))
    (hTP : ∀ (h : List Bool) (x : Op (Qubits n × (Mem × Slot))),
      (applySuper (F h false) x).trace + (applySuper (F h true) x).trace = x.trace)
    (E : (Fin M → Bool) → Op Slot) (hE0 : ∀ f, (E f).PosSemidef)
    (hE1 : ∀ f, (1 - E f).PosSemidef) :
    ∃ p : Protocol n ℕ, Admissible p ∧ p.queries = M ∧
      (∀ T : ℝ, 0 ≤ T → (M : ℝ) * t ≤ T → TimeAtMost p T) ∧
      ∀ g : Super (Qubits n) (Qubits n), IsCP (evolution g t) → ∀ b : Bool,
        outputProbability p g b = ENNReal.ofReal (∑ f : Fin M → Bool,
          ((Matrix.of (fun (i j : Qubits n × (Mem × Slot)) => if i.1 = j.1 ∧ i.2.1 = j.2.1 then
                (if b then E f else 1 - E f) i.2.2 j.2.2 else 0)) *
            ((List.ofFn f).foldl
              (fun (st : List Bool × Op (Qubits n × (Mem × Slot))) (c : Bool) =>
                (st.1 ++ [c], applySuper (F st.1 c) (tensorId (evolution g t) st.2)))
              ([], init)).2).trace.re) := by
  refine ⟨prot M t init F hF hTP E, ?_, rfl, ?_, ?_⟩
  · refine ⟨⟨hinit.1.submatrix _, ?_⟩, fun _ => ht, fun h => (liftE_psd (hE0 _)).submatrix _,
      fun h => ?_, fun r => measurable_of_countable _, fun r => measurable_of_countable _,
      fun r a _ => measurable_of_countable _, fun r ij rs a b c d => measurable_of_countable _,
      fun r i j a b => measurable_of_countable _⟩
    · change (init.submatrix (phiE n) (phiE n)).trace = 1
      rw [trace_submatrix_equiv]; exact hinit.2
    · change ((1 : Op (Qubits n × Fin (mp Mem Slot))) - (liftE _).submatrix (phiE n) (phiE n)).PosSemidef
      rw [one_sub_submatrix, one_sub_liftE]
      exact (liftE_psd (hE1 _)).submatrix _
  · intro T hT hMT
    refine ⟨hT, fun h _ => ?_⟩
    change ∑ j ∈ Finset.range M, t ≤ T
    simpa using hMT
  · intro g hg b
    unfold outputProbability
    change RO M t init F hF hTP E g b M (enc []) (init.submatrix (phiE n) (phiE n)) = _
    rw [key, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl (fun f _ => ?_)
      congr 1
      simp only [List.nil_append, getD_ofFn]
      rw [show ((if b then (liftE (Q := Qubits n) (Mem := Mem) (E f)).submatrix (phiE n) (phiE n)
          else 1 - (liftE (E f)).submatrix (phiE n) (phiE n))) =
          (liftE (if b then E f else 1 - E f)).submatrix (phiE n) (phiE n) by
        cases b
        · simp [one_sub_submatrix, one_sub_liftE]
        · simp]
      rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv]
      rfl
    · intro f _
      refine re_trace_mul_nonneg (liftE_psd ?_) (fold_psd g t hg F hF _ _ hinit.1)
      cases b
      · simpa using hE1 f
      · simpa using hE0 f
