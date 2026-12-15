-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.bipartite_pure_test
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:56.767285+00:00
-- url     : https://prove2.me/submissions/52e2dad0-2767-4ee2-b4dd-fc2d77914613

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace SymmetryResource
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
variable {G : Type*} [Fintype G] [Group G]
theorem group_projector (U : G →* Matrix.unitaryGroup A ℂ) :
    let P := symmetryControlAverage (fun g => (U g).val)
    Pᴴ=P ∧ P*P=P := by
  intro P
  let D : ℂ := Fintype.card G
  have nz : D ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mult (g h) : (U g).val*(U h).val=(U (g*h)).val := by rw [map_mul]; rfl
  have inv (g) : (U g).valᴴ=(U g⁻¹).val := by rw [map_inv]; rfl
  have fixed g : (U g).val*P=P := by
    change (U g).val*(D⁻¹ • ∑ h,(U h).val)=_
    rw [Matrix.mul_smul,Matrix.mul_sum]; simp_rw [mult]
    exact congrArg (D⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (U h).val))
  constructor
  · dsimp only [P,symmetryControlAverage]
    rw [conjTranspose_smul,conjTranspose_sum]; simp_rw [inv]
    have eq : (∑ x, (U x⁻¹).val) = ∑ x,(U x).val := Equiv.sum_comp (Equiv.inv G) (fun h => (U h).val)
    rw [eq]; simp
  · change (D⁻¹ • ∑ h,(U h).val)*P=P
    rw [Matrix.smul_mul,Matrix.sum_mul]; simp_rw [fixed]
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    simp [D]

theorem partial_state {R S : Type*} [Fintype R] [Fintype S]
    {A : Matrix (R×S) (R×S) ℂ} (hA : IsDensityMatrix A) : IsDensityMatrix (traceLeft A) := by
  have eq : traceLeft A = ∑ i : R,A.submatrix (Prod.mk i) (Prod.mk i) := by
    ext k l; simp [traceLeft,Matrix.sum_apply]
  refine ⟨eq ▸ posSemidef_sum _ (fun i _ => hA.1.submatrix _),?_⟩
  change (∑ k, ∑ j, A (j,k) (j,k)) = 1
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun z : R × S => A z z)]
  exact hA.2

end SymmetryResource
end
noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CopyActions
variable {G I R S P A B : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation:max "M" T:arg => Matrix T T ℂ
theorem left (p : Equiv.Perm I) (Z : M I) (a b : I) : (outcomeMatrix p*Z) a b=Z (p.symm a) b := by
  simp [Matrix.mul_apply,outcomeMatrix,← Equiv.symm_apply_eq p]
theorem right (p : Equiv.Perm I) (Z : M I) (a b : I) : (Z*(outcomeMatrix p)ᴴ) a b=Z a (p.symm b) := by
  simp [Matrix.mul_apply,outcomeMatrix,Matrix.conjTranspose_apply,← Equiv.symm_apply_eq p,apply_ite]
def rep (f : G →* Equiv.Perm I) : G →* unitaryGroup I ℂ where
  toFun g := ⟨outcomeMatrix (f g), by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]; ext a b; rw [right]; simp [outcomeMatrix,Matrix.one_apply]⟩
  map_one' := by apply Subtype.ext; change outcomeMatrix (f 1)=1; rw [map_one]; rfl
  map_mul' g h := by
    apply Subtype.ext; ext a b; change outcomeMatrix (f (g*h)) a b=(outcomeMatrix (f g)*outcomeMatrix (f h)) a b
    rw [map_mul,left]; simp [outcomeMatrix,Equiv.symm_apply_eq] <;> split <;> simp_all
def copyPerm (I B : Type*) (p : Equiv.Perm I) : Equiv.Perm (I → B) where
  toFun x := x ∘ p.symm
  invFun x := x ∘ p
  left_inv x := by ext; simp
  right_inv x := by ext; simp
end CopyActions
end
noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open QAlgorithms.Papers.Independent.Information100.P60 (copies)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace BipartiteMoments
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation:max "M" T:arg => Matrix T T ℂ
def split (k : ℕ) : (Fin k → A×B) ≃ (Fin k → A)×(Fin k → B) where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x := fun i => (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
def action (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin k → A×B) where
  toFun p := ((split k).trans ((Equiv.refl _).prodCongr (CopyActions.copyPerm _ B p))).trans (split k).symm
  map_one' := by apply Equiv.ext; intro x; rfl
  map_mul' _ _ := by apply Equiv.ext; intro x; rfl
theorem family (k : ℕ) (p : Equiv.Perm (Fin k)) : pureBipFamily (A:=A) (B:=B) k p=outcomeMatrix (action k p) := by
  ext y x
  change (if _ ∧ _ then (1:ℂ) else 0)=(if y=action k p x then 1 else 0)
  congr 1; apply propext; constructor
  · rintro ⟨a,b⟩; funext i; exact Prod.ext (a i) (b i)
  · rintro rfl; exact ⟨fun _ => rfl,fun _ => rfl⟩
theorem pmat (k : ℕ) (p : Equiv.Perm (Fin k)) : permutation (S:=B) k p=outcomeMatrix (CopyActions.copyPerm _ B p) := by
  ext x y; unfold permutation Schur.tensorPermutation outcomeMatrix
  simp [Matrix.submatrix_apply,funext_iff,Function.comp_def,CopyActions.copyPerm]
def word (R : M B) {k : ℕ} (p : Fin k → Fin k) : ℂ := ∑ x : Fin k → B, ∏ i, R (x (p i)) (x i)
def moment (R : M B) (k : ℕ) : ℂ := (Fintype.card (Equiv.Perm (Fin k)) : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin k), word R p
theorem marginal_word (Z : M (A×B)) (k : ℕ) (p : Equiv.Perm (Fin k)) :
    (pureBipFamily k p*copies k Z).trace=word (traceLeft Z) p := by
  rw [family]; unfold Matrix.trace Matrix.diag; simp_rw [CopyActions.left]
  let F (x : (Fin k → A)×(Fin k → B)) := ∏ i, Z (x.1 i,x.2 (p i)) (x.1 i,x.2 i)
  change (∑ x : Fin k → A×B, F (split k x))=_
  rw [Equiv.sum_comp, Fintype.sum_prod_type,Finset.sum_comm]
  unfold word
  apply Finset.sum_congr rfl; intro x _
  exact (Fintype.prod_sum (fun i (a:A) => Z (a,x (p i)) (a,x i))).symm
theorem avg_trace {G I : Type*} [Fintype G] [Group G] [Fintype I] (K : G → M I) (Z : M I) :
    (symmetryControlAverage K*Z).trace=(Fintype.card G : ℂ)⁻¹ * ∑ g,(K g*Z).trace := by
  simp [symmetryControlAverage,Matrix.smul_mul,Matrix.sum_mul,trace_smul,trace_sum]
theorem trace_formula (Z : M (A×B)) (k : ℕ) :
    controlReturnProbability (symmetryControlAverage (pureBipFamily k)) (symmetryTensorCopies Z k) =
      (moment (traceLeft Z) k).re := by
  have eq : (fun p => (CopyActions.rep (action (A:=A) (B:=B) k) p).val)=pureBipFamily k := funext (fun p => (family k p).symm)
  obtain ⟨hh,hp⟩ := SymmetryResource.group_projector (CopyActions.rep (action (A:=A) (B:=B) k))
  rw [eq] at hh hp
  rw [controlReturnProbability,hh,hp,effectProb,avg_trace]
  simp only [symmetryTensorCopies,marginal_word,moment]
theorem reduced (R : M B) (k : ℕ) :
    effectProb (tensorSymmetrizer B k) (symmetryTensorCopies R k)=(moment R k).re := by
  rw [effectProb,tensorSymmetrizer,avg_trace]; unfold moment
  congr 2; apply Finset.sum_congr rfl; intro p _
  rw [pmat]; unfold trace diag; simp_rw [CopyActions.left]; rfl
end BipartiteMoments
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
namespace BipartiteMoments
variable {B : Type*} [Fintype B] [DecidableEq B]
local notation "Rho" => Matrix B B ℂ
private theorem unfold_perm {n : ℕ} (f : Equiv.Perm (Fin (n+1)) → ℂ) :
    ∑ p,f p=∑ i,∑ q,f (Equiv.Perm.decomposeFin.symm (i,q)) :=
  (Equiv.sum_comp Equiv.Perm.decomposeFin.symm f).symm.trans (Fintype.sum_prod_type _)
private theorem one_perm (f : Equiv.Perm (Fin 1) → ℂ) : ∑ p,f p=f 1 := by
  rw [Fintype.sum_unique]; congr 1
private def ins {n : ℕ} (i : Fin (n+1)) (q : Equiv.Perm (Fin n)) := Equiv.Perm.decomposeFin.symm (i,q)
private theorem ins_def {n : ℕ} (i : Fin (n+1)) (q : Equiv.Perm (Fin n)) : ins i q=Equiv.Perm.decomposeFin.symm (i,q) := rfl
private theorem ins_zero {n : ℕ} (i : Fin (n+1)) (q : Equiv.Perm (Fin n)) : ins i q 0=i := Equiv.Perm.decomposeFin_symm_apply_zero _ _
private theorem ins_succ {n : ℕ} (i : Fin (n+1)) (q : Equiv.Perm (Fin n)) (j : Fin n) : ins i q j.succ=Equiv.swap 0 i (q j).succ := Equiv.Perm.decomposeFin_symm_apply_succ _ _ _
private theorem tr1 (R : Rho) : R.trace=∑ a0,R a0 a0 := by
  rfl
private theorem tr2 (R : Rho) : (R^2).trace=∑ a0,∑ a1,R a0 a1 * R a1 a0 := by
  simp only [Matrix.trace,Matrix.diag,pow_succ',pow_one,pow_zero,Matrix.mul_one,Matrix.mul_apply,Finset.mul_sum]
private theorem tr3 (R : Rho) : (R^3).trace=∑ a0,∑ a1,∑ a2,R a0 a1 * R a1 a2 * R a2 a0 := by
  simp only [Matrix.trace,Matrix.diag,pow_succ',pow_one,pow_zero,Matrix.mul_one,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; ring
private theorem tr4 (R : Rho) : (R^4).trace=∑ a0,∑ a1,∑ a2,∑ a3,R a0 a1 * R a1 a2 * R a2 a3 * R a3 a0 := by
  simp only [Matrix.trace,Matrix.diag,pow_succ',pow_one,pow_zero,Matrix.mul_one,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _; ring
private theorem w2_0 (R : Rho) : word R (ins 0 (1 : Equiv.Perm (Fin 1)))=R.trace * R.trace := by
  let e : (B×B) ≃ (Fin 2 → B) :=
    { toFun := fun t => ![t.2,t.1], invFun := fun x => (x 1,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_two]
  simp only [tr1 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _
  have h0 : (ins 0 (1 : Equiv.Perm (Fin 1))) 0=(0 : Fin 2) := by decide
  have h1 : (ins 0 (1 : Equiv.Perm (Fin 1))) 1=(1 : Fin 2) := by decide
  simp only [h0,h1]; change R a1 a1 * R a0 a0=_; ring
private theorem w2_1 (R : Rho) : word R (ins 1 (1 : Equiv.Perm (Fin 1)))=(R^2).trace := by
  let e : (B×B) ≃ (Fin 2 → B) :=
    { toFun := fun t => ![t.1,t.2], invFun := fun x => (x 0,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_two]
  simp only [tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _
  have h0 : (ins 1 (1 : Equiv.Perm (Fin 1))) 0=(1 : Fin 2) := by decide
  have h1 : (ins 1 (1 : Equiv.Perm (Fin 1))) 1=(0 : Fin 2) := by decide
  simp only [h0,h1]; change R a1 a0 * R a0 a1=_; ring
theorem moment2 (R : Rho) : moment R 2=(R.trace^2+(R^2).trace)/2 := by
  unfold moment
  simp only [unfold_perm (n:=1),one_perm,Fin.sum_univ_two,← ins_def]
  rw [w2_0 R,w2_1 R]; norm_num [Fintype.card_perm,Nat.factorial] <;> ring
private theorem w3_0 (R : Rho) : word R (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))=R.trace * R.trace * R.trace := by
  let e : (B×B×B) ≃ (Fin 3 → B) :=
    { toFun := fun t => ![t.2.2,t.2.1,t.1], invFun := fun x => (x 2,x 1,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_three]
  simp only [tr1 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _
  have h0 : (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1)))) 0=(0 : Fin 3) := by decide
  have h1 : (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1)))) 1=(1 : Fin 3) := by decide
  have h2 : (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1)))) 2=(2 : Fin 3) := by decide
  simp only [h0,h1,h2]; change R a2 a2 * R a1 a1 * R a0 a0=_; ring
private theorem w3_1 (R : Rho) : word R (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))=R.trace * (R^2).trace := by
  let e : (B×B×B) ≃ (Fin 3 → B) :=
    { toFun := fun t => ![t.2.2,t.1,t.2.1], invFun := fun x => (x 1,x 2,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_three]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _
  have h0 : (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1)))) 0=(0 : Fin 3) := by decide
  have h1 : (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1)))) 1=(2 : Fin 3) := by decide
  have h2 : (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1)))) 2=(1 : Fin 3) := by decide
  simp only [h0,h1,h2]; change R a2 a2 * R a1 a0 * R a0 a1=_; ring
private theorem w3_2 (R : Rho) : word R (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))=(R^2).trace * R.trace := by
  let e : (B×B×B) ≃ (Fin 3 → B) :=
    { toFun := fun t => ![t.2.1,t.2.2,t.1], invFun := fun x => (x 2,x 0,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_three]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _
  have h0 : (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1)))) 0=(1 : Fin 3) := by decide
  have h1 : (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1)))) 1=(0 : Fin 3) := by decide
  have h2 : (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1)))) 2=(2 : Fin 3) := by decide
  simp only [h0,h1,h2]; change R a2 a1 * R a1 a2 * R a0 a0=_; ring
private theorem w3_3 (R : Rho) : word R (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))=(R^3).trace := by
  let e : (B×B×B) ≃ (Fin 3 → B) :=
    { toFun := fun t => ![t.1,t.2.2,t.2.1], invFun := fun x => (x 0,x 2,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_three]
  simp only [tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _
  have h0 : (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1)))) 0=(1 : Fin 3) := by decide
  have h1 : (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1)))) 1=(2 : Fin 3) := by decide
  have h2 : (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1)))) 2=(0 : Fin 3) := by decide
  simp only [h0,h1,h2]; change R a2 a0 * R a1 a2 * R a0 a1=_; ring
private theorem w3_4 (R : Rho) : word R (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))=(R^2).trace * R.trace := by
  let e : (B×B×B) ≃ (Fin 3 → B) :=
    { toFun := fun t => ![t.2.1,t.1,t.2.2], invFun := fun x => (x 1,x 0,x 2),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_three]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _
  have h0 : (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1)))) 0=(2 : Fin 3) := by decide
  have h1 : (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1)))) 1=(1 : Fin 3) := by decide
  have h2 : (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1)))) 2=(0 : Fin 3) := by decide
  simp only [h0,h1,h2]; change R a2 a1 * R a0 a0 * R a1 a2=_; ring
private theorem w3_5 (R : Rho) : word R (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))=(R^3).trace := by
  let e : (B×B×B) ≃ (Fin 3 → B) :=
    { toFun := fun t => ![t.1,t.2.1,t.2.2], invFun := fun x => (x 0,x 1,x 2),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_three]
  simp only [tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _
  have h0 : (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1)))) 0=(2 : Fin 3) := by decide
  have h1 : (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1)))) 1=(0 : Fin 3) := by decide
  have h2 : (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1)))) 2=(1 : Fin 3) := by decide
  simp only [h0,h1,h2]; change R a2 a0 * R a0 a1 * R a1 a2=_; ring
theorem moment3 (R : Rho) : moment R 3=(R.trace^3+3*R.trace*(R^2).trace+2*(R^3).trace)/6 := by
  unfold moment
  simp only [unfold_perm (n:=2), unfold_perm (n:=1),one_perm,Fin.sum_univ_two,Fin.sum_univ_three,← ins_def]
  rw [w3_0 R,w3_1 R,w3_2 R,w3_3 R,w3_4 R,w3_5 R]; norm_num [Fintype.card_perm,Nat.factorial] <;> ring
private theorem w4_0 (R : Rho) : word R (ins 0 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1)))))=R.trace * R.trace * R.trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.2,t.2.2.1,t.2.1,t.1], invFun := fun x => (x 3,x 2,x 1,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 0 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(0 : Fin 4) := by decide
  have h1 : (ins 0 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(1 : Fin 4) := by decide
  have h2 : (ins 0 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(2 : Fin 4) := by decide
  have h3 : (ins 0 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(3 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a3 * R a2 a2 * R a1 a1 * R a0 a0=_; ring
private theorem w4_1 (R : Rho) : word R (ins 0 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1)))))=R.trace * R.trace * (R^2).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.2,t.2.2.1,t.1,t.2.1], invFun := fun x => (x 2,x 3,x 1,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 0 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(0 : Fin 4) := by decide
  have h1 : (ins 0 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(1 : Fin 4) := by decide
  have h2 : (ins 0 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(3 : Fin 4) := by decide
  have h3 : (ins 0 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(2 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a3 * R a2 a2 * R a1 a0 * R a0 a1=_; ring
private theorem w4_2 (R : Rho) : word R (ins 0 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1)))))=R.trace * (R^2).trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.2,t.2.1,t.2.2.1,t.1], invFun := fun x => (x 3,x 1,x 2,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 0 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(0 : Fin 4) := by decide
  have h1 : (ins 0 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(2 : Fin 4) := by decide
  have h2 : (ins 0 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(1 : Fin 4) := by decide
  have h3 : (ins 0 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(3 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a3 * R a2 a1 * R a1 a2 * R a0 a0=_; ring
private theorem w4_3 (R : Rho) : word R (ins 0 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1)))))=R.trace * (R^3).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.2,t.1,t.2.2.1,t.2.1], invFun := fun x => (x 1,x 3,x 2,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 0 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(0 : Fin 4) := by decide
  have h1 : (ins 0 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(2 : Fin 4) := by decide
  have h2 : (ins 0 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(3 : Fin 4) := by decide
  have h3 : (ins 0 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(1 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a3 * R a2 a0 * R a1 a2 * R a0 a1=_; ring
private theorem w4_4 (R : Rho) : word R (ins 0 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1)))))=R.trace * (R^2).trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.2,t.2.1,t.1,t.2.2.1], invFun := fun x => (x 2,x 1,x 3,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 0 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(0 : Fin 4) := by decide
  have h1 : (ins 0 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(3 : Fin 4) := by decide
  have h2 : (ins 0 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(2 : Fin 4) := by decide
  have h3 : (ins 0 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(1 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a3 * R a2 a1 * R a0 a0 * R a1 a2=_; ring
private theorem w4_5 (R : Rho) : word R (ins 0 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1)))))=R.trace * (R^3).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.2,t.1,t.2.1,t.2.2.1], invFun := fun x => (x 1,x 2,x 3,x 0),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 0 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(0 : Fin 4) := by decide
  have h1 : (ins 0 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(3 : Fin 4) := by decide
  have h2 : (ins 0 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(1 : Fin 4) := by decide
  have h3 : (ins 0 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(2 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a3 * R a2 a0 * R a0 a1 * R a1 a2=_; ring
private theorem w4_6 (R : Rho) : word R (ins 1 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^2).trace * R.trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.1,t.2.2.2,t.2.1,t.1], invFun := fun x => (x 3,x 2,x 0,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 1 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(1 : Fin 4) := by decide
  have h1 : (ins 1 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(0 : Fin 4) := by decide
  have h2 : (ins 1 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(2 : Fin 4) := by decide
  have h3 : (ins 1 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(3 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a2 * R a2 a3 * R a1 a1 * R a0 a0=_; ring
private theorem w4_7 (R : Rho) : word R (ins 1 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^2).trace * (R^2).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.1,t.2.2.2,t.1,t.2.1], invFun := fun x => (x 2,x 3,x 0,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 1 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(1 : Fin 4) := by decide
  have h1 : (ins 1 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(0 : Fin 4) := by decide
  have h2 : (ins 1 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(3 : Fin 4) := by decide
  have h3 : (ins 1 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(2 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a2 * R a2 a3 * R a1 a0 * R a0 a1=_; ring
private theorem w4_8 (R : Rho) : word R (ins 1 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^3).trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.1,t.2.2.2,t.2.2.1,t.1], invFun := fun x => (x 3,x 0,x 2,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 1 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(1 : Fin 4) := by decide
  have h1 : (ins 1 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(2 : Fin 4) := by decide
  have h2 : (ins 1 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(0 : Fin 4) := by decide
  have h3 : (ins 1 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(3 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a1 * R a2 a3 * R a1 a2 * R a0 a0=_; ring
private theorem w4_9 (R : Rho) : word R (ins 1 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^4).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.1,t.2.2.2,t.2.2.1,t.2.1], invFun := fun x => (x 0,x 3,x 2,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr4 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 1 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(1 : Fin 4) := by decide
  have h1 : (ins 1 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(2 : Fin 4) := by decide
  have h2 : (ins 1 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(3 : Fin 4) := by decide
  have h3 : (ins 1 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(0 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a0 * R a2 a3 * R a1 a2 * R a0 a1=_; ring
private theorem w4_10 (R : Rho) : word R (ins 1 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^3).trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.1,t.2.2.2,t.1,t.2.2.1], invFun := fun x => (x 2,x 0,x 3,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 1 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(1 : Fin 4) := by decide
  have h1 : (ins 1 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(3 : Fin 4) := by decide
  have h2 : (ins 1 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(2 : Fin 4) := by decide
  have h3 : (ins 1 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(0 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a1 * R a2 a3 * R a0 a0 * R a1 a2=_; ring
private theorem w4_11 (R : Rho) : word R (ins 1 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^4).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.1,t.2.2.2,t.2.1,t.2.2.1], invFun := fun x => (x 0,x 2,x 3,x 1),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr4 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 1 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(1 : Fin 4) := by decide
  have h1 : (ins 1 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(3 : Fin 4) := by decide
  have h2 : (ins 1 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(0 : Fin 4) := by decide
  have h3 : (ins 1 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(2 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a0 * R a2 a3 * R a0 a1 * R a1 a2=_; ring
private theorem w4_12 (R : Rho) : word R (ins 2 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^2).trace * R.trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.1,t.2.1,t.2.2.2,t.1], invFun := fun x => (x 3,x 1,x 0,x 2),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 2 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(2 : Fin 4) := by decide
  have h1 : (ins 2 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(1 : Fin 4) := by decide
  have h2 : (ins 2 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(0 : Fin 4) := by decide
  have h3 : (ins 2 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(3 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a2 * R a1 a1 * R a2 a3 * R a0 a0=_; ring
private theorem w4_13 (R : Rho) : word R (ins 2 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^3).trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.1,t.1,t.2.2.2,t.2.2.1], invFun := fun x => (x 1,x 0,x 3,x 2),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 2 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(2 : Fin 4) := by decide
  have h1 : (ins 2 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(1 : Fin 4) := by decide
  have h2 : (ins 2 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(3 : Fin 4) := by decide
  have h3 : (ins 2 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(0 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a1 * R a0 a0 * R a2 a3 * R a1 a2=_; ring
private theorem w4_14 (R : Rho) : word R (ins 2 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^3).trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.1,t.2.2.1,t.2.2.2,t.1], invFun := fun x => (x 3,x 0,x 1,x 2),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 2 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(2 : Fin 4) := by decide
  have h1 : (ins 2 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(0 : Fin 4) := by decide
  have h2 : (ins 2 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(1 : Fin 4) := by decide
  have h3 : (ins 2 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(3 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a1 * R a1 a2 * R a2 a3 * R a0 a0=_; ring
private theorem w4_15 (R : Rho) : word R (ins 2 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^4).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.1,t.2.1,t.2.2.2,t.2.2.1], invFun := fun x => (x 0,x 1,x 3,x 2),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr4 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 2 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(2 : Fin 4) := by decide
  have h1 : (ins 2 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(0 : Fin 4) := by decide
  have h2 : (ins 2 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(3 : Fin 4) := by decide
  have h3 : (ins 2 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(1 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a0 * R a0 a1 * R a2 a3 * R a1 a2=_; ring
private theorem w4_16 (R : Rho) : word R (ins 2 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^2).trace * (R^2).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.1,t.1,t.2.2.2,t.2.1], invFun := fun x => (x 1,x 3,x 0,x 2),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 2 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(2 : Fin 4) := by decide
  have h1 : (ins 2 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(3 : Fin 4) := by decide
  have h2 : (ins 2 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(0 : Fin 4) := by decide
  have h3 : (ins 2 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(1 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a2 * R a1 a0 * R a2 a3 * R a0 a1=_; ring
private theorem w4_17 (R : Rho) : word R (ins 2 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^4).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.1,t.2.2.1,t.2.2.2,t.2.1], invFun := fun x => (x 0,x 3,x 1,x 2),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr4 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 2 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(2 : Fin 4) := by decide
  have h1 : (ins 2 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(3 : Fin 4) := by decide
  have h2 : (ins 2 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(1 : Fin 4) := by decide
  have h3 : (ins 2 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(0 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a0 * R a1 a2 * R a2 a3 * R a0 a1=_; ring
private theorem w4_18 (R : Rho) : word R (ins 3 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^2).trace * R.trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.1,t.2.1,t.1,t.2.2.2], invFun := fun x => (x 2,x 1,x 0,x 3),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 3 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(3 : Fin 4) := by decide
  have h1 : (ins 3 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(1 : Fin 4) := by decide
  have h2 : (ins 3 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(2 : Fin 4) := by decide
  have h3 : (ins 3 (ins 0 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(0 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a2 * R a1 a1 * R a0 a0 * R a2 a3=_; ring
private theorem w4_19 (R : Rho) : word R (ins 3 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^3).trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.1,t.1,t.2.2.1,t.2.2.2], invFun := fun x => (x 1,x 0,x 2,x 3),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 3 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(3 : Fin 4) := by decide
  have h1 : (ins 3 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(1 : Fin 4) := by decide
  have h2 : (ins 3 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(0 : Fin 4) := by decide
  have h3 : (ins 3 (ins 0 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(2 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a1 * R a0 a0 * R a1 a2 * R a2 a3=_; ring
private theorem w4_20 (R : Rho) : word R (ins 3 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^2).trace * (R^2).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.2.1,t.1,t.2.1,t.2.2.2], invFun := fun x => (x 1,x 2,x 0,x 3),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr2 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 3 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(3 : Fin 4) := by decide
  have h1 : (ins 3 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(2 : Fin 4) := by decide
  have h2 : (ins 3 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(1 : Fin 4) := by decide
  have h3 : (ins 3 (ins 1 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(0 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a2 * R a1 a0 * R a0 a1 * R a2 a3=_; ring
private theorem w4_21 (R : Rho) : word R (ins 3 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^4).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.1,t.2.2.1,t.2.1,t.2.2.2], invFun := fun x => (x 0,x 2,x 1,x 3),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr4 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 3 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(3 : Fin 4) := by decide
  have h1 : (ins 3 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(2 : Fin 4) := by decide
  have h2 : (ins 3 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(0 : Fin 4) := by decide
  have h3 : (ins 3 (ins 1 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(1 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a0 * R a1 a2 * R a0 a1 * R a2 a3=_; ring
private theorem w4_22 (R : Rho) : word R (ins 3 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1)))))=(R^3).trace * R.trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.2.1,t.2.2.1,t.1,t.2.2.2], invFun := fun x => (x 2,x 0,x 1,x 3),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr1 R, tr3 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 3 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 0=(3 : Fin 4) := by decide
  have h1 : (ins 3 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 1=(0 : Fin 4) := by decide
  have h2 : (ins 3 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 2=(2 : Fin 4) := by decide
  have h3 : (ins 3 (ins 2 (ins 0 (1 : Equiv.Perm (Fin 1))))) 3=(1 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a1 * R a1 a2 * R a0 a0 * R a2 a3=_; ring
private theorem w4_23 (R : Rho) : word R (ins 3 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1)))))=(R^4).trace := by
  let e : (B×B×B×B) ≃ (Fin 4 → B) :=
    { toFun := fun t => ![t.1,t.2.1,t.2.2.1,t.2.2.2], invFun := fun x => (x 0,x 1,x 2,x 3),
      left_inv := fun _ => rfl, right_inv := fun x => by funext j; fin_cases j <;> rfl }
  unfold word; rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type,Fin.prod_univ_four]
  simp only [tr4 R,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a0 _; apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro a2 _; apply Finset.sum_congr rfl; intro a3 _
  have h0 : (ins 3 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 0=(3 : Fin 4) := by decide
  have h1 : (ins 3 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 1=(0 : Fin 4) := by decide
  have h2 : (ins 3 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 2=(1 : Fin 4) := by decide
  have h3 : (ins 3 (ins 2 (ins 1 (1 : Equiv.Perm (Fin 1))))) 3=(2 : Fin 4) := by decide
  simp only [h0,h1,h2,h3]; change R a3 a0 * R a0 a1 * R a1 a2 * R a2 a3=_; ring
theorem moment4 (R : Rho) : moment R 4=(R.trace^4+6*R.trace^2*(R^2).trace+3*((R^2).trace)^2+8*R.trace*(R^3).trace+6*(R^4).trace)/24 := by
  unfold moment
  simp only [unfold_perm (n:=3), unfold_perm (n:=2), unfold_perm (n:=1),one_perm,Fin.sum_univ_two,Fin.sum_univ_three,Fin.sum_univ_four,← ins_def]
  rw [w4_0 R,w4_1 R,w4_2 R,w4_3 R,w4_4 R,w4_5 R,w4_6 R,w4_7 R,w4_8 R,w4_9 R,w4_10 R,w4_11 R,w4_12 R,w4_13 R,w4_14 R,w4_15 R,w4_16 R,w4_17 R,w4_18 R,w4_19 R,w4_20 R,w4_21 R,w4_22 R,w4_23 R]; norm_num [Fintype.card_perm,Nat.factorial] <;> ring
end BipartiteMoments
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open QAlgorithms.Papers.Independent.Information100.P60 (copies)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace BipartiteMoments
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation:max "M" T:arg => Matrix T T ℂ
private def liftPerm (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k+1)) where
  toFun p := Equiv.Perm.decomposeFin.symm (0,p)
  map_one' := by simp; rfl
  map_mul' p q := by
    apply Equiv.ext; intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Equiv.Perm.mul_apply]
private def reindex (B : Type*) (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin k → B) where
  toFun := CopyActions.copyPerm _ B
  map_one' := by apply Equiv.ext; intro x; rfl
  map_mul' _ _ := by apply Equiv.ext; intro x; rfl
private theorem copies_pos (R : M B) (hr : R.PosSemidef) (k : ℕ) : (copies k R).PosSemidef := by
  let C := CFC.sqrt R
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).1.eq
  have cc : C*Cᴴ=R := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ hr.nonneg
  have E : copies k C*(copies k C)ᴴ=copies k R := by
    ext x y
    change (∑ z : Fin k → B,(∏ i,C (x i) (z i))*star (∏ i,C (y i) (z i)))=∏ i,R (x i) (y i)
    rw [← cc]; simp only [star_prod,← Finset.prod_mul_distrib,Matrix.mul_apply,conjTranspose_apply,Fintype.prod_sum]
  exact E ▸ posSemidef_self_mul_conjTranspose _
private theorem one_more {k : ℕ} (R : M B) (p : Equiv.Perm (Fin k)) (ht : R.trace=1) :
    word R (liftPerm k p)=word R p := by
  let e : B×(Fin k → B) ≃ (Fin (k+1) → B) :=
    ⟨fun x => Fin.cases x.1 x.2,fun x => (x 0,fun j => x j.succ),fun _ => rfl,fun x => by funext i; exact Fin.cases rfl (fun _ => rfl) i⟩
  unfold word
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [Fin.prod_univ_succ,liftPerm,MonoidHom.coe_mk,OneHom.coe_mk,Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,Equiv.refl_apply]
  change (∑ a,∑ x : Fin k → B,R a a*∏ i,R (x (p i)) (x i))=_
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul,show ∑ a,R a a=1 from ht,one_mul]

theorem moment_antitone (R : M B) (hr : IsDensityMatrix R) : Antitone (fun k => (moment R k).re) := by
  apply antitone_nat_of_succ_le; intro k
  let U := CopyActions.rep (reindex B (k+1))
  let V := U.comp (liftPerm k)
  let P := symmetryControlAverage (fun g => (U g).val)
  let Q := symmetryControlAverage (fun g => (V g).val)
  let Z := copies (k+1) R
  obtain ⟨ph,pp⟩ := SymmetryResource.group_projector U
  obtain ⟨qh,qq⟩ := SymmetryResource.group_projector V
  have fixed (g) : (U g).val*P=P := by
    unfold P symmetryControlAverage; rw [Matrix.mul_smul,Matrix.mul_sum]
    have mult h : (U g).val*(U h).val=(U (g*h)).val := by rw [map_mul]; rfl
    simp_rw [mult]; exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (U h).val))
  have qp : Q*P=P := by
    unfold Q symmetryControlAverage; rw [Matrix.smul_mul,Matrix.sum_mul]
    change _ • (∑ g,(U (liftPerm k g)).val*P)=P
    simp only [fixed,Finset.sum_const,Finset.card_univ]; rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]; simp
  have pq : P*Q=P := by simpa only [conjTranspose_mul,show Pᴴ=P from ph,show Qᴴ=Q from qh] using congrArg Matrix.conjTranspose qp
  have dp : (Q-P)ᴴ*(Q-P)=Q-P := by
    rw [conjTranspose_sub,show Qᴴ=Q from qh,show Pᴴ=P from ph]
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,show Q*Q=Q from qq,qp,pq,show P*P=P from pp]; abel
  have hz := ((copies_pos R hr.1 (k+1)).mul_mul_conjTranspose_same (Q-P)).trace_nonneg
  rw [trace_mul_cycle,dp,Matrix.sub_mul,trace_sub] at hz
  have lo := (Complex.nonneg_iff.mp hz).1
  have entry (p : Equiv.Perm (Fin (k+1))) : ((U p).val*Z).trace=word R p := by
    change (outcomeMatrix (CopyActions.copyPerm _ B p)*Z).trace=_
    unfold trace diag; simp_rw [CopyActions.left]; rfl
  have ep : (P*Z).trace=moment R (k+1) := by
    unfold P moment; rw [avg_trace]; simp only [entry]
  have eq : (Q*Z).trace=moment R k := by
    unfold Q moment; rw [avg_trace]
    change _*(∑ p,((U (liftPerm k p)).val*Z).trace)=_
    simp only [entry,one_more R _ hr.2]
  rw [Complex.sub_re,eq,ep] at lo; exact sub_nonneg.mp lo
end BipartiteMoments
end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace BipartiteMoments
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
private theorem unit_trace {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) (hv : ‖v‖=1) :
    (pureDensity v).trace=1 := by
  have h := PiLp.norm_sq_eq_of_L2 _ v
  rw [hv] at h
  apply Complex.ext
  · simpa [trace,diag,pureDensity,Complex.re_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_pow] using h.symm
  · simp [trace,diag,pureDensity,Complex.im_sum,Complex.mul_conj]

theorem marginal_density (psi : EuclideanSpace ℂ (A×B)) (h : ‖psi‖=1) : IsDensityMatrix (traceLeft (pureDensity psi)) :=
  SymmetryResource.partial_state ⟨Matrix.posSemidef_vecMulVec_self_star (psi : A×B → ℂ),unit_trace psi h⟩
theorem all_copies (psi : EuclideanSpace ℂ (A×B)) (h : ‖psi‖=1) : Antitone (bipartiteAcceptance psi) := by
  intro i j hij; unfold bipartiteAcceptance; rw [trace_formula,trace_formula]
  exact moment_antitone _ (marginal_density psi h) hij

theorem values {R : Matrix B B ℂ} (hr : IsDensityMatrix R) :
    (moment R 2).re=(1+(R^2).trace.re)/2 ∧
    (moment R 3).re=(1+3*(R^2).trace.re+2*(R^3).trace.re)/6 ∧
    (moment R 4).re=(1+6*(R^2).trace.re+3*((R^2).trace.re)^2+8*(R^3).trace.re+6*(R^4).trace.re)/24 := by
  have e (n : ℕ) : (((R^n).trace.re : ℝ):ℂ)=(R^n).trace := by
    refine Complex.ext ?_ ?_
    · rfl
    exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp (CStarAlgebra.pow_nonneg hr.1.nonneg n)).trace_nonneg).2
  rw [moment2,moment3,moment4,hr.2,← e 2,← e 3,← e 4]
  norm_num [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_div]
end BipartiteMoments
end

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

/-- PDF pp.13–14, (81)–(85): the trace formula, all three explicit small-copy
probabilities, and their order. No all-k monotonicity claim is added. -/
theorem _root_.solution [Nonempty A] [Nonempty B] (psi : EuclideanSpace ℂ (A × B)) (hpsi : ‖psi‖ = 1) :
    (∀ k : ℕ, 0 < k → bipartiteAcceptance psi k =
      effectProb (tensorSymmetrizer B k) (symmetryTensorCopies (traceLeft (pureDensity psi)) k)) ∧
    (let rho := traceLeft (pureDensity psi)
     bipartiteAcceptance psi 2 = (1 + (rho ^ 2).trace.re) / 2 ∧
     bipartiteAcceptance psi 3 = (1 + 3 * (rho ^ 2).trace.re +
       2 * (rho ^ 3).trace.re) / 6 ∧
     bipartiteAcceptance psi 4 = (1 + 6 * (rho ^ 2).trace.re +
       3 * ((rho ^ 2).trace.re) ^ 2 + 8 * (rho ^ 3).trace.re +
       6 * (rho ^ 4).trace.re) / 24) ∧
    bipartiteAcceptance psi 3 ≤ bipartiteAcceptance psi 2 ∧
    bipartiteAcceptance psi 4 ≤ bipartiteAcceptance psi 3 := by
  let R := traceLeft (pureDensity psi)
  have val (k) : bipartiteAcceptance psi k=(BipartiteMoments.moment R k).re :=
    BipartiteMoments.trace_formula _ _
  have monotone := BipartiteMoments.all_copies psi hpsi
  refine ⟨fun k _ => (val k).trans (BipartiteMoments.reduced R k).symm,?_,monotone (by decide),monotone (by decide)⟩
  rw [val,val,val]
  exact BipartiteMoments.values (BipartiteMoments.marginal_density psi hpsi)

end QAlgorithms.Papers.Independent.Extend50.P47

end

noncomputable section
open Matrix QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open QAlgorithms.Papers.Independent.Information100.P60 (copies)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace CopyAmplification
open BipartiteMoments
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation:max "M" T:arg => Matrix T T ℂ
private def reindex (B : Type*) (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin k → B) where
  toFun := CopyActions.copyPerm _ B
  map_one' := by apply Equiv.ext; intro x; rfl
  map_mul' _ _ := by apply Equiv.ext; intro x; rfl
private theorem copies_pos (R : M B) (hr : R.PosSemidef) (k : ℕ) : (copies k R).PosSemidef := by
  let C := CFC.sqrt R
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).1.eq
  have cc : C*Cᴴ=R := by rw [ch]; exact CFC.sqrt_mul_sqrt_self _ hr.nonneg
  have E : copies k C*(copies k C)ᴴ=copies k R := by
    ext x y
    change (∑ z : Fin k → B,(∏ i,C (x i) (z i))*star (∏ i,C (y i) (z i)))=∏ i,R (x i) (y i)
    rw [← cc]; simp only [star_prod,← Finset.prod_mul_distrib,Matrix.mul_apply,conjTranspose_apply,Fintype.prod_sum]
  exact E ▸ posSemidef_self_mul_conjTranspose _

private def block (k l : ℕ) :=
  (@finSumFinEquiv k l).permCongrHom.toMonoidHom.comp (Equiv.Perm.sumCongrHom (Fin k) (Fin l))

omit [DecidableEq B] in
private theorem block_word (R : M B) (k l : ℕ) (g : Equiv.Perm (Fin k) × Equiv.Perm (Fin l)) :
    word R (block k l g) = word R g.1 * word R g.2 := by
  have left (i : Fin k) : block k l g (Fin.castAdd l i) = Fin.castAdd l (g.1 i) := by
    change finSumFinEquiv ((g.1.sumCongr g.2) (finSumFinEquiv.symm (Fin.castAdd l i)))=_
    simp
  have right (i : Fin l) : block k l g (Fin.natAdd k i) = Fin.natAdd k (g.2 i) := by
    change finSumFinEquiv ((g.1.sumCongr g.2) (finSumFinEquiv.symm (Fin.natAdd k i)))=_
    simp
  unfold word
  rw [← Equiv.sum_comp (Fin.appendEquiv k l), Fintype.sum_prod_type]
  simp_rw [Fin.prod_univ_add (a:=k) (b:=l),left,right]
  simp [Fin.appendEquiv,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem moment_submul (R : M B) (hr : IsDensityMatrix R) (k l : ℕ) :
    (moment R (k+l)).re ≤ (moment R k * moment R l).re := by
  let U := CopyActions.rep (reindex B (k+l))
  let V := U.comp (block k l)
  let P := symmetryControlAverage (fun g => (U g).val)
  let Q := symmetryControlAverage (fun g => (V g).val)
  let Z := copies (k+l) R
  obtain ⟨ph,pp⟩ := SymmetryResource.group_projector U
  obtain ⟨qh,qq⟩ := SymmetryResource.group_projector V
  have fixed (g) : (U g).val*P=P := by
    unfold P symmetryControlAverage; rw [Matrix.mul_smul,Matrix.mul_sum]
    have mult h : (U g).val*(U h).val=(U (g*h)).val := by rw [map_mul]; rfl
    simp_rw [mult]; exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun h => (U h).val))
  have qp : Q*P=P := by
    unfold Q symmetryControlAverage; rw [Matrix.smul_mul,Matrix.sum_mul]
    change _ • (∑ g,(U (block k l g)).val*P)=P
    simp only [fixed,Finset.sum_const,Finset.card_univ]; rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_smul]
  have pq : P*Q=P := by simpa only [conjTranspose_mul,show Pᴴ=P from ph,show Qᴴ=Q from qh] using congrArg Matrix.conjTranspose qp
  have dp : (Q-P)ᴴ*(Q-P)=Q-P := by
    rw [conjTranspose_sub,show Qᴴ=Q from qh,show Pᴴ=P from ph]
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,show Q*Q=Q from qq,qp,pq,show P*P=P from pp]; abel
  have hz := ((copies_pos R hr.1 (k+l)).mul_mul_conjTranspose_same (Q-P)).trace_nonneg
  rw [trace_mul_cycle,dp,Matrix.sub_mul,trace_sub] at hz
  have lo := (Complex.nonneg_iff.mp hz).1
  have entry (p : Equiv.Perm (Fin (k+l))) : ((U p).val*Z).trace=word R p := by
    change (outcomeMatrix (CopyActions.copyPerm _ B p)*Z).trace=_
    unfold trace diag; simp_rw [CopyActions.left]; rfl
  have ep : (P*Z).trace=moment R (k+l) := by
    unfold P moment; rw [avg_trace]; simp only [entry]

  have eq : (Q*Z).trace=moment R k * moment R l := by
    unfold Q moment; rw [avg_trace]
    change _*(∑ g,((U (block k l g)).val*Z).trace)=_
    simp only [entry,block_word,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,← Finset.sum_mul]
    rw [_root_.mul_inv_rev]; ring
  rw [Complex.sub_re,eq,ep] at lo; exact sub_nonneg.mp lo

private theorem moment_nonneg (R : M B) (hr : IsDensityMatrix R) (k : ℕ) : 0 ≤ moment R k := by
  let U := CopyActions.rep (reindex B k)
  let P := symmetryControlAverage (fun g => (U g).val)
  obtain ⟨ph,pp⟩ := SymmetryResource.group_projector U
  have hz := ((copies_pos R hr.1 k).mul_mul_conjTranspose_same P).trace_nonneg
  rw [trace_mul_cycle,show Pᴴ=P from ph,show P*P=P from pp] at hz
  have entry (g : Equiv.Perm (Fin k)) : ((U g).val*copies k R).trace=word R g := by
    change (outcomeMatrix (CopyActions.copyPerm _ B g)*_).trace=_
    unfold trace diag; simp_rw [CopyActions.left]; rfl
  simpa only [P,avg_trace,entry,moment] using hz

theorem submultiplicative (psi : EuclideanSpace ℂ (A×B)) (h : ‖psi‖=1) (k l : ℕ) :
    bipartiteAcceptance psi (k+l) ≤ bipartiteAcceptance psi k * bipartiteAcceptance psi l := by
  let R := traceLeft (pureDensity psi)
  have hr : IsDensityMatrix R := marginal_density psi h
  unfold bipartiteAcceptance; simp only [trace_formula]
  change (moment R (k+l)).re ≤ (moment R k).re * (moment R l).re
  simpa only [Complex.mul_re,(Complex.nonneg_iff.mp (moment_nonneg R hr k)).2.symm,zero_mul,sub_zero] using moment_submul R hr k l

theorem block_power (psi : EuclideanSpace ℂ (A×B)) (h : ‖psi‖=1) (k m : ℕ) :
    bipartiteAcceptance psi (k*m) ≤ (bipartiteAcceptance psi k)^m := by
  have hk : 0 ≤ bipartiteAcceptance psi k := by
    unfold bipartiteAcceptance; rw [trace_formula]
    exact (Complex.nonneg_iff.mp (moment_nonneg _ (marginal_density psi h) k)).1
  induction m with
  | zero =>
    simp only [Nat.mul_zero,pow_zero]
    unfold bipartiteAcceptance; rw [trace_formula]; simp [moment,word]
  | succ m ih =>
    rw [Nat.mul_succ,pow_succ]
    exact (submultiplicative psi h _ _).trans (mul_le_mul_of_nonneg_right ih hk)

theorem purity_amplification (psi : EuclideanSpace ℂ (A×B)) (h : ‖psi‖=1) (m : ℕ) :
    bipartiteAcceptance psi (2*m) ≤ ((1+((traceLeft (pureDensity psi))^2).trace.re)/2)^m := by
  have v := (values (marginal_density psi h)).1
  have htwo : bipartiteAcceptance psi 2 = _ := (trace_formula _ 2).trans v
  simpa only [htwo] using block_power psi h 2 m

theorem purity_bound (psi : EuclideanSpace ℂ (A×B)) (h : ‖psi‖=1) (n : ℕ) :
    bipartiteAcceptance psi n ≤ ((1+((traceLeft (pureDensity psi))^2).trace.re)/2)^(n/2) :=
  (all_copies psi h (show 2*(n/2) ≤ n by omega)).trans (purity_amplification psi h _)

end CopyAmplification
end
