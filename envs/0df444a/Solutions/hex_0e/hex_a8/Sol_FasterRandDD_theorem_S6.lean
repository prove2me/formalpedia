-- Prove2me | solution 1 for FasterRandDD.theorem_S6
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T16:36:51.787045+00:00
-- url     : https://prove2.me/submissions/c13e5250-c98b-493a-862d-ad857b0ece9a

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
open FasterRandDD

open WildeQIT (partialTraceRight partialTraceLeft)
open QAlgorithms (traceNorm)
open scoped MatrixOrder ComplexOrder
namespace XY
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ
lemma unitBound : ‖(1 : A)‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := (1 : A))
  rw [star_one,one_mul] at e
  nlinarith

lemma left {x : A} (h : ‖x‖ ≤ 1) (y : A) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (one_mul _).le)
variable {n : ℕ}
noncomputable def tensor (f : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ := Matrix.of fun i j => ∏ k, f k (i k) (j k)
lemma tmul (f g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor f * tensor g = tensor (fun k => f k * g k) := by
  ext i j
  simp only [tensor,Matrix.mul_apply,of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k z => f k (i k) z * g k z (j k))).symm
lemma tone : tensor (fun _ : Fin n => 1) = 1 := by
  ext i j
  simp [tensor,Matrix.one_apply,Finset.prod_ite_zero,funext_iff,Qubits]
lemma ph (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli]
lemma psq (a : Fin 4) : pauli a * pauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
lemma strH (f : Fin n → Fin 4) : (pauliString f)ᴴ = pauliString f := by
  ext i j
  simp only [pauliString,of_apply,conjTranspose_apply,star_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact congrArg (fun m => m (i k) (j k)) (ph (f k))
lemma strSq (f : Fin n → Fin 4) : pauliString f * pauliString f = 1 := by
  change tensor (fun k => pauli (f k)) * tensor (fun k => pauli (f k)) = _
  rw [tmul]; simp only [psq,tone]

noncomputable def bath (s : Type) [DecidableEq s] [Fintype s] :
    A →⋆ₐ[ℂ] Matrix (s × ι) (s × ι) ℂ where
  toFun x := (1 : Matrix s s ℂ) ⊗ₖ x
  map_one' := one_kronecker_one
  map_zero' := by simp
  map_add' _ _ := kronecker_add _ _ _
  map_mul' x y := by rw [← mul_kronecker_mul,one_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,kronecker_smul,one_kronecker_one]
  map_star' x := by simp [Matrix.star_eq_conjTranspose,conjTranspose_kronecker]
lemma bn (s : Type) [Fintype s] [DecidableEq s] (x : A) :
    ‖(1 : Matrix s s ℂ) ⊗ₖ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (bath s) x

noncomputable def act (g x : A) := g*x*gᴴ
lemma usmall {g : A} (h : gᴴ*g=1) : ‖g‖ ≤ 1 := by
  have b : ‖star g * g‖ ≤ 1 := by rw [Matrix.star_eq_conjTranspose,h]; exact unitBound
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

variable {b : Type} [Fintype b] [DecidableEq b]
lemma liftSq (f : Fin n → Fin 4) (b : Type) [Fintype b] [DecidableEq b] :
    liftSys b (pauliString f) * liftSys b (pauliString f) = 1 := by
  unfold liftSys
  rw [← mul_kronecker_mul,strSq,one_mul,one_kronecker_one]
lemma liftH (f : Fin n → Fin 4) (b : Type) [DecidableEq b] :
    (liftSys b (pauliString f))ᴴ = liftSys b (pauliString f) := by
  unfold liftSys
  rw [conjTranspose_kronecker,strH,conjTranspose_one]


lemma tn (x : A) : traceNorm x = (CFC.abs x).trace.re := by
  unfold traceNorm CFC.abs
  rw [CFC.sqrt_eq_real_sqrt _ (star_mul_self_nonneg x),cfcₙ_eq_cfc]
  rfl

lemma polar (x : A) :
    ∃ u : A, ‖u‖ ≤ 1 ∧ u * CFC.abs x = x ∧ star u * x = CFC.abs x := by
  let p := CFC.abs x
  let q := cfc (fun t : ℝ => t⁻¹) p
  have hp : IsSelfAdjoint p := .of_nonneg (CFC.abs_nonneg x)
  have hq : star q = q := by unfold q; rw [← cfc_star]; simp
  have sq : star x * x = p * p := (CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg x)).symm
  have cont (f : ℝ → ℝ) := p.finite_real_spectrum.continuousOn f
  have qp : q * p * p = p := by
    unfold q
    have e := cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _)
    have f := cfc_mul (fun t : ℝ => t⁻¹ * id t) id p (cont _) (cont _)
    rw [cfc_id ℝ p hp] at e f
    rw [← e,← f]
    exact (cfc_congr (g := id) (fun t _ => by by_cases z : t = 0 <;> simp [z])).trans (cfc_id ℝ p hp)
  have unit : q*p ≤ 1 := by
    have e : q*p = cfc (fun t : ℝ => t⁻¹*id t) p := by
      rw [cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _),cfc_id ℝ p hp]
    rw [e,← cfc_one ℝ p hp,cfc_le_iff _ _ p (cont _) (cont _) hp]
    intro t _
    change t⁻¹*t ≤ 1
    by_cases z : t = 0 <;> simp [z]
  have pq : p*q = q*p := by
    have e := cfc_mul (fun t : ℝ => t⁻¹) id p (cont _) (cont _)
    have f := cfc_mul id (fun t : ℝ => t⁻¹) p (cont _) (cont _)
    rw [cfc_id ℝ p hp] at e f
    unfold q
    rw [← f,← e]
    exact cfc_congr (fun t _ => mul_comm _ _)
  have ux : star (x*q) * x = p := by rw [star_mul,hq,mul_assoc,sq,← mul_assoc,qp]
  have uu : star (x*q) * (x*q) = q*p := by rw [← mul_assoc,ux,pq]
  refine ⟨x*q,?_,?_,ux⟩
  · have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg (x*q))).mpr
      (uu.le.trans unit)
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  · apply sub_eq_zero.mp
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    change star (x*q*p - x) * (x*q*p - x) = 0
    have e : star x * (x*q) = p := by simpa [hp.star_eq] using congrArg star ux
    rw [star_sub,star_mul,hp.star_eq,sub_mul,mul_sub,mul_sub,
      ← mul_assoc (star x),e,mul_assoc p,← mul_assoc (star (x*q)),uu,qp,
      mul_assoc p,ux,sq,sub_self]

omit [DecidableEq ι] in
lemma traceMono {x y : A} (h : x ≤ y) : x.trace.re ≤ y.trace.re :=
  (Complex.le_def.mp ((Matrix.tracePositiveLinearMap ι ℂ ℂ).monotone h)).1

lemma posTrace (x p : A) (hp : 0 ≤ p) : (x*p).trace.re ≤ ‖x‖ * p.trace.re := by
  let s := CFC.sqrt p
  have hs : star s = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg p)).star_eq
  have sq : s*s = p := CFC.sqrt_mul_sqrt_self _ hp
  have sa : IsSelfAdjoint (x + star x) := by change star _ = _; simp [add_comm]
  have h := traceMono (star_left_conjugate_le_conjugate sa.le_algebraMap_norm_self s)
  rw [hs,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,sq,
    Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    Matrix.trace_mul_cycle,sq,mul_add,Matrix.trace_add,Complex.add_re] at h
  have eq : (p*star x).trace.re = (x*p).trace.re := by
    have e := congrArg Complex.re (Matrix.trace_conjTranspose (x*p))
    simpa [← Matrix.star_eq_conjTranspose,star_mul,(IsSelfAdjoint.of_nonneg hp).star_eq] using e
  rw [eq,Matrix.trace_mul_comm] at h
  have nn : 0 ≤ p.trace.re := by simpa using traceMono hp
  have b := norm_add_le x (star x)
  rw [norm_star] at b
  nlinarith [mul_le_mul_of_nonneg_right b nn]

lemma dualBound (x y : A) (hy : traceNorm y ≤ 1) : (x*y).trace.re ≤ ‖x‖ := by
  obtain ⟨u,hu,e,_⟩ := polar y
  rw [← e,← mul_assoc]
  rw [tn] at hy
  exact (posTrace _ _ (CFC.abs_nonneg y)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)))

lemma testBound (w a y b : A) (hw : ‖w‖ ≤ 1) (hy : traceNorm y ≤ 1) :
    (w*(a*y*bᴴ)).trace.re ≤ ‖a‖*‖b‖ := by
  rw [← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle]
  apply (dualBound _ _ hy).trans
  apply (norm_mul_le _ _).trans
  rw [← Matrix.star_eq_conjTranspose,norm_star,mul_comm ‖a‖]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hw)) (norm_nonneg _)
variable {κ : Type} [Fintype κ] [Nonempty κ]
noncomputable def avg (f : κ → A) : A :=
  (Fintype.card κ : ℝ)⁻¹ • ∑ i, f i

lemma single (i j k l : Fin 2) :
    ∑ a : Fin 4, pauli a i j * pauli a k l = if i=l ∧ j=k then (2:ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Fin.sum_univ_four,pauli,Matrix.one_apply]

lemma complete (i j k l : Qubits n) :
    ∑ a : Fin n → Fin 4, pauliString a i j * pauliString a k l =
      if i=l ∧ j=k then (2:ℂ)^n else 0 := by
  simp only [pauliString,of_apply,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t a => pauli a (i t) (j t) * pauli a (k t) (l t))]
  simp [single,Finset.prod_ite_zero,forall_and,funext_iff]

local notation "S" => Matrix (Qubits n) (Qubits n) ℂ
local notation "B" => Matrix b b ℂ
local notation "Z" => Matrix (Qubits n × b) (Qubits n × b) ℂ

lemma coeff (D : Z) (a : Fin n → Fin 4) (x y : b) :
    pauliCoeff D a x y = ((2:ℂ)^n)⁻¹ *
    ∑ k, ∑ l, pauliString a k l * D (l,x) (k,y) := by
  simp [pauliCoeff,partialTraceLeft,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,Matrix.kroneckerMap_apply]

lemma rebuild (D : Z) : ∑ a, pauliString a ⊗ₖ pauliCoeff D a = D := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,coeff]
  simp_rw [mul_left_comm (pauliString _ _ _) ((2:ℂ)^n)⁻¹,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin 4))),← Finset.sum_mul]
  simp only [mul_assoc]
  simp only [← Finset.mul_sum,complete]
  simp [ite_mul,mul_ite,ite_and]
lemma actN {g : A} (h : gᴴ*g=1) (x : A) : ‖act g x‖ ≤ ‖x‖ := by
  have b := usmall h
  have c : ‖gᴴ‖ ≤ 1 := by rw [← Matrix.star_eq_conjTranspose,norm_star]; exact b
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (norm_mul_le _ _) c (norm_nonneg _) (by positivity)).trans
  rw [mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) b

noncomputable def sys (b : Type) [DecidableEq b] [Fintype b] :
    A →⋆ₐ[ℂ] Matrix (ι × b) (ι × b) ℂ where
  toFun x := liftSys b x
  map_one' := one_kronecker_one
  map_zero' := by simp [liftSys]
  map_add' _ _ := add_kronecker _ _ _
  map_mul' x y := by unfold liftSys; rw [← mul_kronecker_mul,one_mul]
  commutes' r := by
    unfold liftSys
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_kronecker,one_kronecker_one]
  map_star' x := by simp [liftSys,Matrix.star_eq_conjTranspose,conjTranspose_kronecker]

omit [DecidableEq ι] in
lemma ptr (w : A) (x : Matrix (ι × b) (ι × b) ℂ) :
    (w * partialTraceRight x).trace = (liftSys b w * x).trace := by
  simp [partialTraceRight,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
    liftSys,Matrix.one_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

lemma reduce (ρ : A) (σ : B) (ht : σ.trace = 1)
    (x : Matrix (ι × b) (ι × b) ℂ) {r : ℝ}
    (h : ∀ w : A, ‖w‖ ≤ 1 → (liftSys b w * (x - ρ ⊗ₖ σ)).trace.re ≤ r) :
    traceNorm (partialTraceRight x - ρ) ≤ r := by
  obtain ⟨v,hv,_,e⟩ := polar (partialTraceRight x - ρ)
  rw [tn,← e,mul_sub,Matrix.trace_sub,ptr]
  have z := h (star v) (by rwa [norm_star])
  unfold liftSys at *
  rw [mul_sub,Matrix.trace_sub,← mul_kronecker_mul,one_mul,trace_kronecker,ht,mul_one] at z
  exact z

lemma commBound (w d : A) (hw : ‖w‖ ≤ 1) :
    ‖w*d-d*w‖ ≤ 2*‖d‖ := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (left hw d)
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hw)))

lemma diff (w y u d : A) (hu : uᴴ*u = 1) (hc : w*(u-d) = (u-d)*w) :
    (w*(act u y-y)).trace = ((w*d-d*w)*y*uᴴ).trace := by
  rw [mul_sub,sub_mul] at hc
  have e : w*d-d*w = w*u-u*w := by
    rw [show w*u = u*w-d*w+w*d from sub_eq_iff_eq_add.mp hc]
    abel
  unfold act
  rw [e,sub_mul,sub_mul,mul_sub,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_mul_cycle (u*w),← mul_assoc uᴴ,hu,one_mul]
  simp only [mul_assoc]

lemma averageError (w y c : A) (d : κ → A) (hw : ‖w‖ ≤ 1) (hy : traceNorm y ≤ 1)
    (hc : w*c=c*w) (hu : ∀ i, (c+d i)ᴴ*(c+d i)=1) (hz : ∑ i, d i = 0)
    {r : ℝ} (hd : ∀ i, ‖d i‖ ≤ r) :
    (w*(avg (fun i => act (c+d i) y)-y)).trace.re ≤ 2*r^2 := by
  have t (i) := diff w y (c+d i) (d i) (hu i) (by simpa using hc)
  have z : ∑ i, (w*d i-d i*w)*y*cᴴ = 0 := by
    rw [← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← Finset.sum_mul,hz,mul_zero,zero_mul,sub_self,zero_mul,zero_mul]
  have e : ∑ i, (w*(act (c+d i) y-y)).trace =
      ∑ i, ((w*d i-d i*w)*y*(d i)ᴴ).trace := by
    simp only [t,conjTranspose_add,mul_add,Matrix.trace_add,Finset.sum_add_distrib]
    rw [← Matrix.trace_sum,z,Matrix.trace_zero,zero_add]
  have hn : 0 < (Fintype.card κ : ℝ) := by positivity
  have a : avg (fun i => act (c+d i) y)-y = avg (fun i => act (c+d i) y-y) := by
    unfold avg
    rw [Finset.sum_sub_distrib,smul_sub,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn.ne']
  rw [a,avg,mul_smul_comm,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    inv_mul_le_iff₀ hn,Finset.mul_sum,Matrix.trace_sum,e,Complex.re_sum]
  suffices ∀ i, ((w*d i-d i*w)*y*(d i)ᴴ).trace.re ≤ 2*r^2 from
    (Finset.sum_le_sum (fun i _ => this i)).trans (by simp)
  intro i
  have b := testBound (1:A) (w*d i-d i*w) y (d i) unitBound hy
  rw [one_mul] at b
  apply b.trans
  rw [sq,← mul_assoc]
  exact mul_le_mul ((commBound _ _ hw).trans (by gcongr; exact hd i)) (hd i)
    (norm_nonneg _) (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hd i)))

lemma density (y : A) (h : IsDensity y) : traceNorm y ≤ 1 := by
  obtain ⟨v,hv,_,e⟩ := polar y
  rw [tn,← e]
  apply (posTrace _ _ (Matrix.nonneg_iff_posSemidef.mpr h.1)).trans
  simpa [h.2] using hv

lemma strId : pauliString (idString n) = (1:S) := by
  exact tone

lemma tensorNorm (a : Fin n → Fin 4) (y : B) : ‖pauliString a ⊗ₖ y‖ ≤ ‖y‖ := by
  have h : ‖liftSys b (pauliString a)‖ ≤ 1 := usmall (by rw [liftH,liftSq])
  have v := (left h ((1 : S) ⊗ₖ y)).trans (bn _ _)
  unfold liftSys at v
  rw [← mul_kronecker_mul,mul_one,one_mul] at v
  exact v

lemma zeroSum (G : Finset S) (P : S) (E : B) (h : ∑ g ∈ G, g*P*gᴴ = 0) :
    ∑ i : G, act (liftSys b i.val) (P ⊗ₖ E) = 0 := by
  simp only [act,liftSys,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,one_mul,mul_one]
  rw [Finset.sum_coe_sort G (fun g => (g*P*gᴴ) ⊗ₖ E)]
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.kroneckerMap_apply,← Finset.sum_mul,← Matrix.sum_apply,
    h,Matrix.zero_apply,zero_mul]

lemma actUnit (g u : A) (hl : g*gᴴ=1) (hr : gᴴ*g=1) (h : uᴴ*u=1) :
    (act g u)ᴴ*act g u=1 := by
  unfold act
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
  simp only [mul_assoc,← mul_assoc gᴴ g,hr,one_mul,← mul_assoc uᴴ u,h,hl]

end XY
open XY
theorem solution {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (D : Matrix (Qubits n × b) (Qubits n × b) ℂ)
    (hD : D ∈ Matrix.unitaryGroup (Qubits n × b) ℂ)
    (Ps : Finset (Fin n → Fin 4)) (hI : idString n ∈ Ps)
    (hout : ∀ a, a ∉ Ps → pauliCoeff D a = 0)
    (hs : ∑ a ∈ Ps.erase (idString n), ‖pauliCoeff D a‖ ≤ 1)
    (G : Finset (Matrix (Qubits n) (Qubits n) ℂ)) (hGne : G.Nonempty)
    (hGu : ∀ g ∈ G, g ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (htwirl : ∀ a ∈ Ps.erase (idString n), ∑ g ∈ G, g * pauliString a * gᴴ = 0)
    (ρS : Matrix (Qubits n) (Qubits n) ℂ) (hρS : IsDensity ρS)
    (ρB : Matrix b b ℂ) (hρB : IsDensity ρB) :
    let sE : ℝ := ∑ a ∈ Ps.erase (idString n), ‖pauliCoeff D a‖
    QAlgorithms.traceNorm (WildeQIT.partialTraceRight (D * (ρS ⊗ₖ ρB) * Dᴴ) - ρS) / 2 ≤
        2 * sE ∧
      QAlgorithms.traceNorm
          (WildeQIT.partialTraceRight
              (randChannel (fun g : G => (g : Matrix (Qubits n) (Qubits n) ℂ)) D (ρS ⊗ₖ ρB)) -
            ρS) / 2 ≤ 2 * sE ^ 2 := by
  intro sE
  let : Nonempty ↥G := hGne.to_subtype
  let y := ρS ⊗ₖ ρB
  let c := (1 : Matrix (Qubits n) (Qubits n) ℂ) ⊗ₖ pauliCoeff D (idString n)
  let d := ∑ a ∈ Ps.erase (idString n), pauliString a ⊗ₖ pauliCoeff D a
  have hd : ‖d‖ ≤ sE :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => tensorNorm a _))
  have nonneg := (norm_nonneg _).trans hd
  have splitD : c+d = D := by
    unfold c d
    rw [← strId,Finset.add_sum_erase Ps (fun a => pauliString a ⊗ₖ pauliCoeff D a) hI]
    apply Eq.trans _ (rebuild D)
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp [hout a ha]
  have hu : Dᴴ*D=1 := Matrix.mem_unitaryGroup_iff'.mp hD
  have hy : traceNorm y ≤ 1 := density _ ⟨hρS.1.kronecker hρB.1,by
    unfold y
    rw [trace_kronecker,hρS.2,hρB.2,one_mul]⟩
  have comm (w : Matrix (Qubits n) (Qubits n) ℂ) : liftSys b w*c = c*liftSys b w := by
    unfold c liftSys
    rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,one_mul,mul_one]
  have small (w : Matrix (Qubits n) (Qubits n) ℂ) (hw : ‖w‖ ≤ 1) : ‖liftSys b w‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le (sys b) w).trans hw
  constructor
  · suffices traceNorm (partialTraceRight (act D y) - ρS) ≤ 2*sE by
      change traceNorm (partialTraceRight (act D y) - ρS) / 2 ≤ _
      linarith
    apply reduce ρS ρB hρB.2
    intro w hw
    have hc : D-d = c := by rw [← splitD,add_sub_cancel_right]
    change (liftSys b w * (act D y-y)).trace.re ≤ _
    rw [diff _ _ _ d hu (by rw [hc,comm])]
    have z := testBound 1 (liftSys b w*d-d*liftSys b w) y D unitBound hy
    rw [one_mul] at z
    exact z.trans ((mul_le_of_le_one_right (norm_nonneg _) (usmall hu)).trans
      ((commBound _ _ (small w hw)).trans (by gcongr)))
  · let g := fun i : G => liftSys b i.val
    let f := fun i => act (g i) d
    have hl (i : G) : g i * (g i)ᴴ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp (hGu _ i.property)
      rw [Matrix.star_eq_conjTranspose] at h
      unfold g liftSys
      rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h,one_mul,one_kronecker_one]
    have hr (i : G) : (g i)ᴴ * g i = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp (hGu _ i.property)
      rw [Matrix.star_eq_conjTranspose] at h
      unfold g liftSys
      rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h,one_mul,one_kronecker_one]
    have eq (i : G) : act (g i) D = c + f i := by
      have e : g i*c = c*g i := comm _
      calc
        _ = act (g i) (c+d) := by rw [splitD]
        _ = _ := by unfold f act; rw [mul_add,add_mul,e,mul_assoc c,hl,mul_one]
    have hz : ∑ i, f i = 0 := by
      unfold f d act
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero (fun a ha => zeroSum G _ _ (htwirl a ha))
    have ch : randChannel (fun i : G => i.val) D y = avg (fun i => act (c+f i) y) := by
      simp_rw [← eq]
      unfold avg
      rw [← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
      rfl
    change traceNorm (partialTraceRight (randChannel (fun i : G => i.val) D y) - ρS) / 2 ≤ _
    rw [ch]
    suffices traceNorm (partialTraceRight (avg (fun i => act (c+f i) y)) - ρS) ≤ 2*sE^2 by
      linarith [sq_nonneg sE]
    apply reduce ρS ρB hρB.2
    intro w hw
    exact averageError _ y c f (small w hw) hy (comm w)
      (fun i => by rw [← eq]; exact actUnit _ _ (hl i) (hr i) hu)
      hz (fun i => (actN (hr i) d).trans hd)
