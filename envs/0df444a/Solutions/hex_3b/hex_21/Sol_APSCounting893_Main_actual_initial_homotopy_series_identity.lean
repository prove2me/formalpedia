-- Prove2me | solution 1 for APSCounting893.Main.actual_initial_homotopy_series_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:41:03.989794+00:00
-- url     : https://prove2.me/submissions/7d2099f3-111d-42c3-995f-b975fc2adfc0

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Basic
import Theorems.hex_5c.hex_74.Thm_APSCounting893_Main_compatible_resultant_product
import Theorems.hex_96.hex_55.Thm_APSCounting893_Main_initial_system_finite_homotopy_lifts
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma eval_dehomogenize_last {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → S) :
    MvPolynomial.eval₂ f (Fin.lastCases 1 x) p=
      MvPolynomial.eval₂ f x
        (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,MvPolynomial.eval₂_add,hp,hq]
  | mul_X p j hp=>
    simp only [map_mul,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,MvPolynomial.aeval_X,hp]
    congr 1
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp
    · simp
lemma eval_dehomogenize_last_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → S) :
    MvPolynomial.eval (Fin.lastCases 1 x) (MvPolynomial.map (algebraMap R S) p)=
      MvPolynomial.aeval x
        (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  rw [MvPolynomial.eval_map]
  exact eval_dehomogenize_last _ p x
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma homogeneous_series_evaluation_map {R K : Type} [CommRing R] [CommRing K]
    (f : PowerSeries R →+* K) {n : ℕ}
    (rho : Fin n → PowerSeries R) (H : MvPolynomial (Fin (n+1)) (Polynomial R)) :
    MvPolynomial.eval (Fin.lastCases 1 (fun j=>f (rho j)))
      (MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) H)=
      f (MvPolynomial.aeval (Fin.lastCases 1 rho) H) := by
  rw [MvPolynomial.eval_map,MvPolynomial.aeval_def,MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun k=>?_) j <;> simp

lemma homogeneous_series_evaluation_dehomogenize {R : Type} [CommRing R] {n : ℕ}
    (rho : Fin n → PowerSeries R) (H : MvPolynomial (Fin (n+1)) (Polynomial R)) :
    MvPolynomial.aeval (Fin.lastCases 1 rho) H=
      MvPolynomial.aeval rho
        (MvPolynomial.aeval (Fin.lastCases 1
          (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R)))) H) :=
  eval_dehomogenize_last _ H rho
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma homogeneousResultant_map_light {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i=>MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hCast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hCast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma compatible_homogeneous_series_product {R K : Type} [CommRing R]
    [Field K] [IsAlgClosed K] [CharZero K]
    (f : PowerSeries R →+* K) (hf : Function.Injective f)
    (d : ℕ → ℕ) (N : ℕ)
    (H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial R))
    (S : (j : ℕ) → Finset (Fin j → PowerSeries R))
    (hd : ∀ i,i ≤ N → 0 < d i)
    (hHom : ∀ j,j ≤ N → ∀ i,(H j i).IsHomogeneous (d i.val))
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (H (j+1) i.castSucc)=H j i)
    (hCard : ∀ j,j < N → (S (j+1)).card=∏ i : Fin (j+1),d i.val)
    (hRoots : ∀ j,j < N → ∀ rho∈S (j+1),∀ i : Fin (j+1),
      MvPolynomial.aeval (Fin.lastCases 1 rho) (H (j+1) i.castSucc)=0) :
    algebraMap (Polynomial R) (PowerSeries R)
      (homogeneousResultant (fun i : Fin (N+1)=>d i.val) (H N))=
      (algebraMap (Polynomial R) (PowerSeries R)
        (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0)))^(∏ k∈Finset.range N,d (k+1))*
      ∏ j∈Finset.range N,
        (∏ rho∈S (j+1),MvPolynomial.aeval (Fin.lastCases 1 rho)
          (H (j+1) (Fin.last (j+1))))^(∏ k∈Finset.Ico (j+2) (N+1),d k) := by
  classical
  let lift (j : ℕ) (rho : Fin j → PowerSeries R) : Fin (j+1) → K:=
    Fin.lastCases 1 (fun i=>f (rho i))
  have hLift (j : ℕ) : Function.Injective (lift j) := by
    intro rho sigma he
    funext i
    apply hf
    simpa only [lift,Fin.lastCases_castSucc] using congrFun he i.castSucc
  let P (j : ℕ):= (S j).image (lift j)
  let H' (j : ℕ) (i : Fin (j+1)) :=
    MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) (H j i)
  have hHom' : ∀ j,j ≤ N → ∀ i,(H' j i).IsHomogeneous (d i.val) :=
    fun j hj i=>(hHom j hj i).map _
  have hRestrict' : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (H' (j+1) i.castSucc)=H' j i := by
    intro j hj i
    simp only [H',MvPolynomial.killCompl_map,hRestrict j hj i]
  have hCard' : ∀ j,j < N → (P (j+1)).card=∏ i : Fin (j+1),d i.val := by
    intro j hj
    dsimp only [P]
    rw [Finset.card_image_of_injective _ (hLift _),hCard j hj]
  have hRoots' : ∀ j,j < N → ∀ p∈P (j+1),
      p (Fin.last (j+1))=1 ∧ ∀ i : Fin (j+1),MvPolynomial.eval p (H' (j+1) i.castSucc)=0 := by
    intro j hj p hp
    obtain ⟨rho,hr,rfl⟩:=Finset.mem_image.mp hp
    refine ⟨by simp [lift],?_⟩
    intro i
    change MvPolynomial.eval (Fin.lastCases 1 (fun i=>f (rho i))) (MvPolynomial.map _ _)=0
    rw [homogeneous_series_evaluation_map,hRoots j hj rho hr i,map_zero]
  have hResult:=compatible_resultant_product d N H' P hd hHom' hRestrict' hCard' hRoots'
  have hProduct (j : ℕ) :
      (∏ p∈P j,MvPolynomial.eval p (H' j (Fin.last j)))=
        f (∏ rho∈S j,MvPolynomial.aeval (Fin.lastCases 1 rho) (H j (Fin.last j))) := by
    rw [map_prod]
    dsimp only [P]
    rw [Finset.prod_image (hLift j).injOn]
    apply Finset.prod_congr rfl
    intro rho hr
    exact homogeneous_series_evaluation_map f rho _
  apply hf
  rw [map_mul,map_pow,map_prod]
  simp_rw [map_pow]
  rw [homogeneousResultant_map_light,homogeneousResultant_map_light]
  simp only [MvPolynomial.map_map]
  change homogeneousResultant (fun i : Fin (N+1)=>d i.val) (H' N)=_
  rw [hResult]
  simp_rw [hProduct]
  congr 2
  change (MvPolynomial.eval (fun _ : Fin 1=>1)
    (MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) (H 0 0)))=_
  rw [MvPolynomial.eval_map]
  change _=(f.comp (algebraMap (Polynomial R) (PowerSeries R)))
    (MvPolynomial.eval₂ (RingHom.id (Polynomial R)) (fun _ : Fin 1=>1) (H 0 0))
  rw [MvPolynomial.eval₂_comp_left]
  simp only [RingHom.comp_id]
  apply congrArg (fun x : Fin 1 → K=>MvPolynomial.eval₂
    (f.comp (algebraMap (Polynomial R) (PowerSeries R))) x (H 0 0))
  funext i
  exact (map_one (f.comp (algebraMap (Polynomial R) (PowerSeries R)))).symm
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def initialHomogeneousPolynomial (n : ℕ) (A : Finset ℚ) :
    MvPolynomial (Fin (n+1)) ℚ :=
  ∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j

lemma initialHomogeneousPolynomial_homogeneous (n : ℕ) (A : Finset ℚ) :
    (initialHomogeneousPolynomial n A).IsHomogeneous A.card := by
  classical
  change (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j).IsHomogeneous _
  have h:=MvPolynomial.IsHomogeneous.prod A
    (fun k=>∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)
    (fun _=>1) (fun k hk=>MvPolynomial.IsHomogeneous.sum Finset.univ _ _
      (fun j hj=>(MvPolynomial.isHomogeneous_X ℚ j).C_mul (k^j.val)))
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using h

lemma initialHomogeneousPolynomial_affine (n : ℕ) (A : Finset ℚ) :
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>MvPolynomial.X j))
      (initialHomogeneousPolynomial n A)=initialAffineSystemEquation A := by
  classical
  simp only [initialHomogeneousPolynomial,initialAffineSystemEquation,map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    Algebra.algebraMap_self,MvPolynomial.algebraMap_eq]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last,mul_one]
  exact add_comm _ _

lemma initialHomogeneousPolynomial_restrict (n : ℕ) (A : Finset ℚ) :
    MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (initialHomogeneousPolynomial (n+1) A)=initialHomogeneousPolynomial n A := by
  classical
  simp only [initialHomogeneousPolynomial,map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [map_sum,map_mul,MvPolynomial.killCompl_C]
  rw [Fin.sum_univ_castSucc]
  have hLast : MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (MvPolynomial.X (Fin.last (n+1)) : MvPolynomial (Fin (n+1+1)) ℚ)=0 := by
    have hn : Fin.last (n+1)∉Set.range (Fin.castSucc : Fin (n+1) → Fin (n+1+1)) := by
      rintro ⟨j,hj⟩
      exact Fin.castSucc_ne_last j hj
    simp only [MvPolynomial.killCompl,MvPolynomial.aeval_X,dif_neg hn]
  rw [hLast,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hh:=MvPolynomial.killCompl_rename_app (Fin.castSucc_injective (n+1))
    (MvPolynomial.X j : MvPolynomial (Fin (n+1)) ℚ)
  rw [MvPolynomial.rename_X] at hh
  rw [hh]
  rfl
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma dehomogenize_last_coefficient_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) :
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) S)))
      (MvPolynomial.map f p)=
    MvPolynomial.map f
      (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p j hp=>
    simp only [map_mul,MvPolynomial.map_X,MvPolynomial.aeval_X,hp]
    congr 1
    refine Fin.lastCases ?_ (fun k=>?_) j <;> simp
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_homotopy_homogeneous {R σ : Type} [CommRing R]
    (G F : MvPolynomial σ R) (d : ℕ)
    (hG : G.IsHomogeneous d) (hF : F.IsHomogeneous d) :
    ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C G+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C F).IsHomogeneous d := by
  have hOne : (1-MvPolynomial.C (Polynomial.X : Polynomial R) : MvPolynomial σ (Polynomial R))=
      MvPolynomial.C (1-Polynomial.X) := by simp
  rw [hOne]
  exact ((hG.map Polynomial.C).C_mul _).add ((hF.map Polynomial.C).C_mul _)
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma actual_initial_homotopy_series_product_proof
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : PowerSeries ℚ →+* K) (hf : Function.Injective f)
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial j (A i.val))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    ∃ S : (j : ℕ) → Finset (Fin j → PowerSeries ℚ),
      (∀ j,(S j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ rho∈S j,∀ i : Fin j,
        MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=0) ∧
      (∀ j,∀ rho∈S j,∃ r : Fin j → ℚ,
        (∀ i,r i∈A i.val) ∧
        ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) ∧
      algebraMap (Polynomial ℚ) (PowerSeries ℚ)
        (homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (H N))=
      (algebraMap (Polynomial ℚ) (PowerSeries ℚ)
        (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0)))^
          (∏ k∈Finset.range N,(A (k+1)).card)*
        ∏ j∈Finset.range N,
          (∏ rho∈S (j+1),MvPolynomial.aeval (Fin.lastCases 1 rho)
            (H (j+1) (Fin.last (j+1))))^
            (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) := by
  classical
  let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
    (1-MvPolynomial.C Polynomial.X)*
      MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial j (A i.val))+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
  let dhR (j : ℕ) : MvPolynomial (Fin (j+1)) ℚ →ₐ[ℚ] MvPolynomial (Fin j) ℚ:=
    MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin j=>(MvPolynomial.X i : MvPolynomial (Fin j) ℚ)))
  let dhP (j : ℕ) : MvPolynomial (Fin (j+1)) (Polynomial ℚ) →ₐ[Polynomial ℚ]
      MvPolynomial (Fin j) (Polynomial ℚ):=
    MvPolynomial.aeval (Fin.lastCases 1
      (fun i : Fin j=>(MvPolynomial.X i : MvPolynomial (Fin j) (Polynomial ℚ))))
  have hDH (j : ℕ) (i : Fin j) : dhP j (H j i.castSucc)=
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i.val))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (dhR j (F j i.castSucc)) := by
    simp only [H,dhP,map_add,map_mul,map_sub,map_one,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq,dehomogenize_last_coefficient_map,
      initialHomogeneousPolynomial_affine,Fin.val_castSucc]
    rfl
  have hExists (j : ℕ):=initial_system_finite_homotopy_lifts
    (fun i : Fin j=>A i.val) (fun i k hik=>hA i.val k.val (fun he=>hik (Fin.ext he)))
    (fun i : Fin j=>dhR j (F j i.castSucc))
  choose S hCard hMember using hExists
  have hRoots : ∀ j,∀ rho∈S j,∀ i : Fin j,
      MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=0 := by
    intro j rho hr i
    rw [homogeneous_series_evaluation_dehomogenize]
    change MvPolynomial.aeval rho (dhP j (H j i.castSucc))=0
    rw [hDH]
    exact ((hMember j rho).mp hr).1 i
  refine ⟨S,hCard,hRoots,?_,?_⟩
  · intro j rho hr
    exact ((hMember j rho).mp hr).2
  apply compatible_homogeneous_series_product f hf (fun i=>(A i).card) N H S hDegree
  · intro j hj i
    exact polynomial_homotopy_homogeneous _ _ _
      (initialHomogeneousPolynomial_homogeneous j (A i.val)) (hF j hj i)
  · intro j hj i
    simp only [H,map_add,map_mul,map_sub,map_one,MvPolynomial.killCompl_C,
      MvPolynomial.killCompl_map,initialHomogeneousPolynomial_restrict,hRestrict j hj i,
      Fin.val_castSucc]
  · intro j hj
    exact hCard (j+1)
  · intro j hj
    exact hRoots (j+1)
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
lemma actual_initial_homotopy_series_identity_proof
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial j (A i.val))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    ∃ S : (j : ℕ) → Finset (Fin j → PowerSeries ℚ),
      (∀ j,(S j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ rho∈S j,∀ i : Fin j,
        MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=0) ∧
      (∀ j,∀ rho∈S j,∃ r : Fin j → ℚ,
        (∀ i,r i∈A i.val) ∧
        ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) ∧
      algebraMap (Polynomial ℚ) (PowerSeries ℚ)
        (homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (H N))=
      (algebraMap (Polynomial ℚ) (PowerSeries ℚ)
        (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0)))^
          (∏ k∈Finset.range N,(A (k+1)).card)*
        ∏ j∈Finset.range N,
          (∏ rho∈S (j+1),MvPolynomial.aeval (Fin.lastCases 1 rho)
            (H (j+1) (Fin.last (j+1))))^
            (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) := by
  letI : CharZero (PowerSeries ℚ):=PowerSeries.constantCoeff.charZero
  letI : CharZero (FractionRing (PowerSeries ℚ)):=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)))
  let K:=AlgebraicClosure (FractionRing (PowerSeries ℚ))
  let f : PowerSeries ℚ →+* K:=
    (algebraMap (FractionRing (PowerSeries ℚ)) K).comp
      (algebraMap (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)))
  have hf : Function.Injective f:=
    (RingHom.injective (algebraMap (FractionRing (PowerSeries ℚ)) K)).comp
      (IsFractionRing.injective (PowerSeries ℚ) (FractionRing (PowerSeries ℚ)))
  exact actual_initial_homotopy_series_product_proof f hf A N F hA hDegree hF hRestrict
end APSCounting893.Main
end Component_8

open APSCounting893.Main
theorem solution
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C ((∏ k∈A i.val,∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    ∃ S : (j : ℕ) → Finset (Fin j → PowerSeries ℚ),
      (∀ j,(S j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ rho∈S j,∀ i : Fin j,
        MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=0) ∧
      (∀ j,∀ rho∈S j,∃ r : Fin j → ℚ,
        (∀ i,r i∈A i.val) ∧
        ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) ∧
      algebraMap (Polynomial ℚ) (PowerSeries ℚ)
        (homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (H N))=
      (algebraMap (Polynomial ℚ) (PowerSeries ℚ)
        (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0)))^
          (∏ k∈Finset.range N,(A (k+1)).card)*
        ∏ j∈Finset.range N,
          (∏ rho∈S (j+1),MvPolynomial.aeval (Fin.lastCases 1 rho)
            (H (j+1) (Fin.last (j+1))))^
            (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) := by
  exact actual_initial_homotopy_series_identity_proof A N F hA hDegree hF hRestrict
