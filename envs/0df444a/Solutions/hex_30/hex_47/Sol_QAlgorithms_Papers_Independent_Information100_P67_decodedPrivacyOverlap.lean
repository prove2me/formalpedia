-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P67.decodedPrivacyOverlap
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T20:31:26.937946+00:00
-- url     : https://prove2.me/submissions/06dec352-5fc9-4c1b-8adc-ccb98eed880b

import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Information100.P67 Matrix
open scoped Matrix ComplexConjugate
namespace Overlap
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {M : ℕ} {I J K L S T U X C Y G1 G2 T1 T2 : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
variable [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
variable [Fintype G1] [DecidableEq G1] [Fintype G2] [DecidableEq G2]
variable [Fintype T1] [DecidableEq T1] [Fintype T2] [DecidableEq T2]

section
abbrev Twist (M : ℕ) (S T : Type*) := Fin M → Matrix (S × T) (S × T) ℂ
variable (W : Twist M S T) (D : Matrix (Fin M × T) I ℂ)
def core : Matrix (Fin M × (S × I)) (S × T) ℂ :=
  Matrix.of fun i j => ∑ t, star (D (i.1,t) i.2.2) * W i.1 (i.2.1,t) j
lemma coreGram (hw : ∀ m, W m ∈ Matrix.unitaryGroup (S × T) ℂ) (hd : D * Dᴴ = 1) :
    (core W D)ᴴ * core W D = (M:ℂ) • 1 := by
  have e (m : Fin M) (t u : T) :
      (∑ i, D (m,t) i * star (D (m,u) i)) = if t=u then 1 else 0 := by
    change (D * Dᴴ) (m,t) (m,u) = _
    simp [hd,Matrix.one_apply]
  have a (m : Fin M) (s : S) (x y : S × T) :
      (∑ i, star (core W D (m,s,i) x) * core W D (m,s,i) y) =
        ∑ t, star (W m (s,t) x) * W m (s,t) y := by
    simp only [core,Matrix.of_apply,star_sum,star_mul,star_star]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have g (u : T) : (∑ i, star (W m (s,t) x) * D (m,t) i * (star (D (m,u) i) * W m (s,u) y)) =
        star (W m (s,t) x) * W m (s,u) y * (if t=u then 1 else 0) := by
      rw [← e m t u,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [g,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.smul_apply,smul_eq_mul]
  have j (m : Fin M) : (∑ p : S × I, (core W D)ᴴ x (m,p) * core W D (m,p) y) =
      (1:Matrix (S × T) (S × T) ℂ) x y := by
    simp only [Fintype.sum_prod_type,conjTranspose_apply,a]
    have h : (W m)ᴴ * W m = 1 := (hw m).1
    rw [← Fintype.sum_prod_type (fun p => star (W m p x) * W m p y)]
    exact congrArg (fun Z : Matrix (S × T) (S × T) ℂ => Z x y) h
  simp only [j,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
lemma revSum (f : I → J → K → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  conv => rhs;rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
lemma decoded : decodedPrivacyTest W D = (M:ℂ)⁻¹ • (core W D * (core W D)ᴴ) := by
  ext ⟨m,s,i⟩ ⟨l,r,j⟩
  simp only [decodedPrivacyTest,privacyTest,ite_and,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,conjTranspose_apply,core,Matrix.of_apply,
    star_sum,star_mul,star_star]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  
  simp only [Finset.mul_sum]
  rw [revSum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

end

section
def wire (D : Matrix (Fin M × T) I ℂ) (W : Fin M → Matrix J J ℂ) :
    Matrix (Fin M × (T × J)) (I × J) ℂ :=
  Matrix.of fun a x => D (a.1,a.2.1) x.1 * W a.1 a.2.2 x.2
lemma wireIso (D : Matrix (Fin M × T) I ℂ) (W : Fin M → Matrix J J ℂ)
    (hd : Dᴴ * D = 1) (hw : ∀ m, W m ∈ Matrix.unitaryGroup J ℂ) :
    (wire D W)ᴴ * wire D W = 1 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  have g (m : Fin M) (t : T) :
      (∑ u, star (D (m,t) x * W m u i) * (D (m,t) y * W m u j)) =
        star (D (m,t) x) * D (m,t) y * (1:Matrix J J ℂ) i j := by
    have h : (W m)ᴴ * W m = 1 := (hw m).1
    rw [← h,Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [star_mul,conjTranspose_apply]; ring
  have e := congrArg (fun Z : Matrix I I ℂ => Z x y) hd
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply] at e
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,wire,Matrix.of_apply,
    g,← Finset.sum_mul,e]
  simp [Matrix.one_apply,ite_and]; split_ifs <;> rfl
lemma wireCo (D : Matrix (Fin M × T) I ℂ) (W : Fin M → Matrix J J ℂ)
    (hd : D * Dᴴ = 1) (hw : ∀ m, W m ∈ Matrix.unitaryGroup J ℂ) :
    wire D W * (wire D W)ᴴ = 1 := by
  ext ⟨a,t,i⟩ ⟨b,u,j⟩
  have g (k : J) :
      (∑ x, D (a,t) x * W a i k * star (D (b,u) x * W b j k)) =
        (1:Matrix (Fin M × T) (Fin M × T) ℂ) (a,t) (b,u) * (W a i k * star (W b j k)) := by
    rw [← hd,Matrix.mul_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [star_mul,conjTranspose_apply];ring
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,wire,Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [g,← Finset.mul_sum]
  by_cases h : a=b
  · subst b
    have e : W a * (W a)ᴴ = 1 := (hw a).2
    have f := congrArg (fun B : Matrix J J ℂ => B i j) e
    simp only [Matrix.mul_apply,conjTranspose_apply] at f
    rw [f];simp [Matrix.one_apply,ite_and]; split_ifs <;> rfl
  · simp [Matrix.one_apply,h]
lemma sliceIso (D : Matrix K I ℂ) (hd : Dᴴ * D = 1) (f : J → I) (hf : Function.Injective f) :
    (D.submatrix id f)ᴴ * D.submatrix id f = 1 := by
  ext i j
  change (Dᴴ * D) (f i) (f j) = _
  simp [hd,Matrix.one_apply,hf.eq_iff]
lemma rowPerm (A : Matrix I J ℂ) (p : K ≃ I) :
    (A.submatrix p id)ᴴ * A.submatrix p id = Aᴴ * A := by
  rw [conjTranspose_submatrix,submatrix_mul_equiv];rfl

end

section
lemma starIf (p : Prop) [Decidable p] (a : ℂ) : star (if p then a else 0) = if p then star a else 0 := by split <;> simp
def extF (p : K ≃ I × J) (A : Matrix I L ℂ) : Matrix K (J × L) ℂ :=
  Matrix.of fun x y => if (p x).2 = y.1 then A (p x).1 y.2 else 0
omit [DecidableEq K] in
lemma extIso (p : K ≃ I × J) (A : Matrix I L ℂ) (h : Aᴴ * A = (M:ℂ) • 1) :
    (extF p A)ᴴ * extF p A = (M:ℂ) • 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.mul_apply,← Equiv.sum_comp p.symm,Fintype.sum_prod_type]
  simp only [extF,conjTranspose_apply,Matrix.of_apply,Equiv.apply_symm_apply,starIf,
    star_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases e : i=j
  · subst j
    have f := congrArg (fun B : Matrix L L ℂ => B x y) h
    simp only [Matrix.mul_apply,conjTranspose_apply] at f
    simpa [Matrix.one_apply] using f
  · simp [e,Matrix.one_apply]
omit [DecidableEq K] in
lemma extGram (p : K ≃ I × J) (A : Matrix I L ℂ) (x y : K) :
    (extF p A * (extF p A)ᴴ) x y =
      if (p x).2 = (p y).2 then (A * Aᴴ) (p x).1 (p y).1 else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [extF,conjTranspose_apply,Matrix.of_apply,starIf,star_zero,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  split
  · rename_i h; simp [h,Matrix.mul_apply]
  · rename_i h; simp [Ne.symm h]
abbrev Space (M : ℕ) (S X C Y G1 G2 : Type*) := Fin M × (S × (X × (C × (Y × (G1 × G2)))))
def p1 : Space M S X C Y G1 G2 ≃ (Fin M × (S × (X × (C × G1)))) × (Y × G2) where
  toFun | (m,s,x,c,y,a,b) => ((m,s,x,c,a),y,b)
  invFun | ((m,s,x,c,a),y,b) => (m,s,x,c,y,a,b)
  left_inv _ := rfl
  right_inv _ := rfl
def p2 : Space M S X C Y G1 G2 ≃ (Fin M × (S × (C × (Y × G2)))) × (X × G1) where
  toFun | (m,s,x,c,y,a,b) => ((m,s,c,y,b),x,a)
  invFun | ((m,s,c,y,b),x,a) => (m,s,x,c,y,a,b)
  left_inv _ := rfl
  right_inv _ := rfl
variable (W : Twist M S T1) (V : Twist M S T2)
  (D : Matrix (Fin M × T1) (X × (C × G1)) ℂ) (H : Matrix (Fin M × T2) (C × (Y × G2)) ℂ)
lemma first : firstTest (Y := Y) (G2 := G2) W D =
    (M:ℂ)⁻¹ • (extF p1 (core W D) * (extF p1 (core W D))ᴴ) := by
  ext ⟨m,s,x,c,y,a,b⟩ ⟨l,r,u,d,z,e,f⟩
  erw [Matrix.smul_apply,extGram (p1 (Y := Y) (G2 := G2)) (core W D)]
  simp only [firstTest,decoded,Matrix.smul_apply,extGram,p1,Equiv.coe_fn_mk,Prod.mk.injEq,
    smul_eq_mul,mul_ite,mul_zero]
lemma second : secondTest (X := X) (G1 := G1) V H =
    (M:ℂ)⁻¹ • (extF p2 (core V H) * (extF p2 (core V H))ᴴ) := by
  ext ⟨m,s,x,c,y,a,b⟩ ⟨l,r,u,d,z,e,f⟩
  erw [Matrix.smul_apply,extGram (p2 (X := X) (G1 := G1)) (core V H)]
  simp only [secondTest,decoded,Matrix.smul_apply,extGram,p2,Equiv.coe_fn_mk,Prod.mk.injEq,
    smul_eq_mul,mul_ite,mul_zero]

end

section
abbrev Mid (M : ℕ) (S T1 T2 : Type*) := Fin M × (S × (T1 × T2))
def q1 : Mid M S T1 T2 ≃ Fin M × (T1 × (S × T2)) where
  toFun | (m,s,t,u) => (m,t,s,u)
  invFun | (m,t,s,u) => (m,s,t,u)
  left_inv _ := rfl
  right_inv _ := rfl
def q2 : Mid M S T1 T2 ≃ Fin M × (T2 × (S × T1)) where
  toFun | (m,s,t,u) => (m,u,s,t)
  invFun | (m,u,s,t) => (m,s,t,u)
  left_inv _ := rfl
  right_inv _ := rfl
variable (W : Twist M S T1) (V : Twist M S T2)
  (D : Matrix (Fin M × T1) (X × (C × G1)) ℂ) (H : Matrix (Fin M × T2) (C × (Y × G2)) ℂ)
def sideL (c : C) : Matrix (Mid M S T1 T2) ((Y × G2) × (S × T1)) ℂ :=
  (wire (H.submatrix id (fun y => (c,y))) W).submatrix q2 id
def sideR (c : C) : Matrix (Mid M S T1 T2) ((X × G1) × (S × T2)) ℂ :=
  (wire (D.submatrix id (fun x : X × G1 => (x.1,c,x.2))) V).submatrix q1 id
lemma leftIso (hw : ∀ m, W m ∈ Matrix.unitaryGroup _ ℂ) (hh : Hᴴ * H = 1) (c : C) :
    (sideL W H c)ᴴ * sideL W H c = 1 := by
  rw [sideL,rowPerm]
  exact wireIso _ W (sliceIso H hh _ (by intro x y e; exact (Prod.mk.inj e).2)) hw
lemma rightIso (hv : ∀ m, V m ∈ Matrix.unitaryGroup _ ℂ) (hd : Dᴴ * D = 1) (c : C) :
    (sideR V D c)ᴴ * sideR V D c = 1 := by
  rw [sideR,rowPerm]
  exact wireIso _ V (sliceIso D hd _ (by rintro ⟨x,a⟩ ⟨y,b⟩ e;simpa using e)) hv
lemma leftCo [Unique C] (hw : ∀ m, W m ∈ Matrix.unitaryGroup _ ℂ) (hh : H * Hᴴ = 1) :
    sideL W H (default:C) * (sideL W H (default:C))ᴴ = 1 := by
  let A := H.submatrix id (fun y => (default,y))
  have e : A * Aᴴ = 1 := by
    ext x y
    have h := congrArg (fun Z : Matrix (Fin M × T2) (Fin M × T2) ℂ => Z x y) hh
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_unique] at h
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    exact h
  have g := wireCo A W e hw
  ext i j
  change (wire A W * (wire A W)ᴴ) (q2 i) (q2 j) = _
  simp [g,Matrix.one_apply]
lemma cross :
    (extF (p1 (Y := Y) (G2 := G2)) (core W D))ᴴ * extF p2 (core V H) =
      ∑ c : C, (sideL W H c)ᴴ * sideR V D c := by
  ext ⟨⟨y,b⟩,i⟩ ⟨⟨x,a⟩,j⟩
  erw [Matrix.mul_apply,Matrix.sum_apply]
  simp only [Matrix.mul_apply,conjTranspose_apply]
  simp only [Space,Mid,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply,Matrix.mul_apply,Space,Mid,Fintype.sum_prod_type,
    conjTranspose_apply,extF,Matrix.of_apply,p1,p2,Equiv.coe_fn_mk,
    Prod.mk.injEq,ite_and,starIf,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [revSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [core,Matrix.of_apply,star_sum,star_mul,star_star]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,sideL,sideR,q1,q2,Equiv.coe_fn_mk,wire,
    Matrix.submatrix_apply,id_eq,Matrix.of_apply,star_mul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  ring

end
open scoped Matrix.Norms.L2Operator
def gram (m : ℕ) (A : Matrix I J ℂ) := (m:ℂ)⁻¹ • (A * Aᴴ)
lemma scaled {A : Matrix I J ℂ} (Z : Matrix J K ℂ) (ha : Aᴴ * A = (M:ℂ) • 1) :
    ‖A * Z‖ ^ 2 = (M:ℝ) * ‖Z‖ ^ 2 := by
  rw [pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self,conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,ha,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
    norm_smul,Complex.norm_natCast,Matrix.l2_opNorm_conjTranspose_mul_self,pow_two]
lemma ison {A : Matrix I J ℂ} (Z : Matrix J K ℂ) (ha : Aᴴ * A = 1) :
    ‖A * Z‖ = ‖Z‖ := by
  have h := scaled (A := A) (M := 1) Z (by simpa using ha)
  simp only [Nat.cast_one,one_mul] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
lemma unitn [Nonempty J] {A : Matrix I J ℂ} (ha : Aᴴ * A = 1) :
    ‖A‖ = 1 := by
  simpa using ison (1 : Matrix J J ℂ) ha
lemma product {A : Matrix I J ℂ} {B : Matrix I K ℂ} (hm : 0 < M)
    (ha : Aᴴ * A = (M:ℂ) • 1) (hb : Bᴴ * B = (M:ℂ) • 1) :
    ‖gram M A * gram M B‖ = ‖Aᴴ * B‖ / (M:ℝ) := by
  have h (W : Matrix J K ℂ) : ‖A * W * Bᴴ‖ = (M:ℝ) * ‖W‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← Matrix.l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
      scaled _ hb,Matrix.l2_opNorm_conjTranspose,scaled _ ha]
    ring
  rw [gram,gram,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_assoc A Aᴴ B,
    norm_smul,norm_smul,norm_inv,Complex.norm_natCast,h]
  field_simp
lemma projn [Nonempty J] {A : Matrix I J ℂ} (hm : 0 < M)
    (ha : Aᴴ * A = (M:ℂ) • 1) : ‖gram M A‖ = 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,
    ← Matrix.l2_opNorm_conjTranspose_mul_self,ha,norm_smul,Complex.norm_natCast,norm_one] at e
  rw [gram,norm_smul,norm_inv,Complex.norm_natCast,e,mul_one,inv_mul_cancel₀ (by positivity)]

end Overlap
open Overlap
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {A B E R S T X C Y G1 G2 : Type*}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

variable [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]

variable [Fintype Y] [DecidableEq Y] [Fintype G1] [DecidableEq G1]

variable [Fintype G2] [DecidableEq G2]

theorem solution [Nonempty S] [Nonempty X] [Nonempty C]
    [Nonempty Y] [Nonempty G1] [Nonempty G2]
    {T1 T2 : Type*} [Fintype T1] [DecidableEq T1] [Nonempty T1]
    [Fintype T2] [DecidableEq T2] [Nonempty T2]
    (M : ℕ) (hM : 0 < M)
    (twist1 : Fin M → Matrix (S × T1) (S × T1) ℂ)
    (twist2 : Fin M → Matrix (S × T2) (S × T2) ℂ)
    (ht1 : ∀ m, twist1 m ∈ Matrix.unitaryGroup (S × T1) ℂ)
    (ht2 : ∀ m, twist2 m ∈ Matrix.unitaryGroup (S × T2) ℂ)
    (D1 : Matrix (Fin M × T1) (X × (C × G1)) ℂ)
    (D2 : Matrix (Fin M × T2) (C × (Y × G2)) ℂ)
    (hD1 : D1ᴴ * D1 = 1 ∧ D1 * D1ᴴ = 1)
    (hD2 : D2ᴴ * D2 = 1 ∧ D2 * D2ᴴ = 1) :
    letI : DecidableEq (Fin M × (S × (X × (C × (Y × (G1 × G2)))))) :=
      Classical.decEq _
    specNorm (n := Fin M × (S × (X × (C × (Y × (G1 × G2))))))
      (firstTest (Y := Y) (G2 := G2) twist1 D1 *
        secondTest (X := X) (G1 := G1) twist2 D2) ≤
      min 1 ((Fintype.card C : ℝ) / M) := by
  letI : DecidableEq (Space M S X C Y G1 G2) := Classical.decEq _
  let A := extF (p1 (Y := Y) (G2 := G2)) (core twist1 D1)
  let B := extF (p2 (X := X) (G1 := G1)) (core twist2 D2)
  have ha : Aᴴ * A = (M:ℂ) • 1 := extIso _ _ (coreGram _ _ ht1 hD1.2)
  have hb : Bᴴ * B = (M:ℂ) • 1 := extIso _ _ (coreGram _ _ ht2 hD2.2)
  try dsimp only
  erw [Overlap.first,Overlap.second]
  change ‖Overlap.gram M A * Overlap.gram M B‖ ≤ _
  apply le_min
  · exact (Matrix.l2_opNorm_mul _ _).trans (by rw [projn hM ha,projn hM hb,mul_one])
  rw [product hM ha hb]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold A B
  rw [cross]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : C, (1:ℝ) := by
      refine Finset.sum_le_sum fun c _ => (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose,unitn (leftIso _ _ ht1 hD2.1 c),
        unitn (rightIso _ _ ht2 hD1.1 c),mul_one]
    _ = _ := by simp

end
