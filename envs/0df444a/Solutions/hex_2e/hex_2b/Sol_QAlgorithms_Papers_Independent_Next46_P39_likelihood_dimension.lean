-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P39.likelihood_dimension
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T17:40:06.034608+00:00
-- url     : https://prove2.me/submissions/5ff94889-663b-4236-9abb-3fdbef21be54

import Definitions.hex_fc.hex_a1.Def_QAlgorithms_Papers_Independent_Next46_P39
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Next46.P39

open MeasureTheory

open scoped ComplexConjugate Matrix ComplexOrder Matrix.Norms.L2Operator Manifold ContDiff

open QAlgorithms.Measurements (DensityPOVM)

open QAlgorithms.Papers.Independent.Information100.P56 (entropy)

attribute [local instance] Classical.propDecidable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixMeasurable

attribute [local instance] QAlgorithms.Papers.Independent.Next46.P39.operatorMatrixBorel

variable {G I S : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype S] [DecidableEq S] [Nonempty S]

namespace OrbitProof
open scoped InnerProductSpace
open Matrix
variable {R : FiniteModel G I S}
abbrev H (A : Type*) := EuclideanSpace ℂ A
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
lemma app (M : Matrix A B ℂ) (N : Matrix B C ℂ) (x : H C) :
    toEuclideanLin (M*N) x = toEuclideanLin M (toEuclideanLin N x) := by
  simp only [toEuclideanLin_apply,WithLp.ofLp_toLp,mulVec_mulVec]
lemma ident (x : H A) : toEuclideanLin (1 : Matrix A A ℂ) x = x := by
  simp [toEuclideanLin_apply]
def inc (A : Type*) [DecidableEq A] (v : H B) : Matrix (A × B) A ℂ :=
  Matrix.of fun p i => if p.1 = i then v p.2 else 0
lemma inc_act (v : H B) (w : H A) :
    toEuclideanLin (inc A v) w = tensorVec w v := by
  ext ⟨i,j⟩
  simp [toEuclideanLin_apply,mulVec,dotProduct,inc,tensorVec,ite_mul,mul_comm]
lemma inc_pair (v w : H B) :
    (inc A v)ᴴ * inc A w = ⟪v,w⟫_ℂ • (1 : Matrix A A ℂ) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [inc,mul_apply,Fintype.sum_prod_type,ite_mul,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct,mul_comm]
  · simp [inc,mul_apply,Fintype.sum_prod_type,ite_mul,one_apply,h,Ne.symm h]
lemma inc_proj (v : H B) :
    inc A v * (inc A v)ᴴ = (1 : Matrix A A ℂ).kronecker (pureDensity v) := by
  ext ⟨i,j⟩ ⟨l,m⟩
  by_cases h : i=l <;> simp [inc,mul_apply,ite_mul,one_apply,kroneckerMap_apply,pureDensity,h,eq_comm]
lemma inc_rep (v : H B) (M : Matrix A A ℂ) :
    (M.kronecker (1 : Matrix B B ℂ)) * inc A v = inc A v * M := by
  ext ⟨i,j⟩ l
  simp [inc,mul_apply,ite_mul,mul_ite,Fintype.sum_prod_type,one_apply,kroneckerMap_apply,mul_comm]

variable (D : SchmidtInput R)
abbrev U (R : FiniteModel G I S) (g : G) := (R.U g : Matrix I I ℂ)
abbrev V (R : FiniteModel G I S) (s : S) (g : G) := (R.rep s g : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ)
def J (s : S) (t : Fin (D.r s)) := R.embed s * inc (Fin (R.d s)) (D.right s t)
def wt (s : S) (t : Fin (D.r s)) := D.c s * (Real.sqrt (D.lam s t) : ℂ)
lemma nz (s : S) (t : Fin (D.r s)) : wt D s t ≠ 0 := by
  have hc : D.c s ≠ 0 := fun h => (Nat.ne_of_gt (Nat.zero_lt_of_lt t.isLt)) ((D.absent s).mpr h)
  exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (D.lam_pos s t)).ne')
lemma jt (s : S) (t : Fin (D.r s)) (g : G) :
    U R g * J D s t = J D s t * V R s g := by
  unfold J U V
  rw [← Matrix.mul_assoc,R.intertwines,Matrix.mul_assoc,inc_rep,Matrix.mul_assoc]
lemma iso (s : S) (t u : Fin (D.r s)) :
    (J D s t)ᴴ * J D s u = (if t=u then (1:ℂ) else 0) • 1 := by
  unfold J
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
    R.embed_isometry,Matrix.one_mul,inc_pair,orthonormal_iff_ite.mp (D.right_orthonormal s)]
lemma different {s b : S} (h : s ≠ b) (t : Fin (D.r s)) (u : Fin (D.r b)) :
    (J D s t)ᴴ * J D b u = 0 := by
  unfold J
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
    R.embed_orthogonal s b h,Matrix.zero_mul,Matrix.mul_zero]
lemma vec :
    D.vector = ∑ s, ∑ t, wt D s t • toEuclideanLin (J D s t) (D.left s t) := by
  unfold SchmidtInput.vector
  refine Finset.sum_congr rfl fun s _ => ?_
  change D.c s • toEuclideanLin (R.embed s) (D.block s) = _
  simp only [SchmidtInput.block,map_sum,map_smul,Finset.smul_sum,smul_smul,J,app,inc_act,wt]
lemma proj :
    D.projector = ∑ s, ∑ t, J D s t * (J D s t)ᴴ := by
  unfold SchmidtInput.projector
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ).kronecker (∑ t, pureDensity (D.right s t)) =
      ∑ t, (1 : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ).kronecker (pureDensity (D.right s t)) := by
    ext; simp [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [e,Matrix.mul_sum]
  erw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [J,conjTranspose_mul,← inc_proj,Matrix.mul_assoc]

lemma dual (s : S) (t : Fin (D.r s)) (g : G) :
    V R s g * (J D s t)ᴴ = (J D s t)ᴴ * U R g := by
  have h := congrArg Matrix.conjTranspose (jt D s t g)
  simp only [conjTranspose_mul] at h
  have e : (U R g)ᴴ * U R g = 1 := (R.U g).property.1
  have f : V R s g * (V R s g)ᴴ = 1 := (R.rep s g).property.2
  calc
    _ = V R s g * ((J D s t)ᴴ * (U R g)ᴴ) * U R g := by simp only [Matrix.mul_assoc,e,Matrix.mul_one]
    _ = _ := by rw [h,← Matrix.mul_assoc,f,Matrix.one_mul]
lemma scalar (R : FiniteModel G I S) (s : S)
    (M : Matrix (Fin (R.d s)) (Fin (R.d s)) ℂ) (ha : ∀ g, V R s g * M = M * V R s g) :
    ∃ z : ℂ, M = z • 1 := by
  have : Nonempty (Fin (R.d s)) := ⟨⟨0,R.d_pos s⟩⟩
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  have hv := R.irreducible s (Module.End.eigenspace (Matrix.toLin' M) z) (by
    intro g v h
    rw [Module.End.mem_eigenspace_iff,Matrix.toLin'_apply] at h ⊢
    change M *ᵥ (V R s g *ᵥ v) = z • (V R s g *ᵥ v)
    rw [Matrix.mulVec_mulVec,← ha,← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul])
  refine ⟨z,Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  have ht : v ∈ Module.End.eigenspace (Matrix.toLin' M) z := by
    rw [hv.resolve_left hz]; trivial
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp ht

lemma diag (X : Matrix I I ℂ) (hc : ∀ g, U R g * X = X * U R g)
    (hx : toEuclideanLin X D.vector = D.vector) (s : S) (t : Fin (D.r s)) :
    (J D s t)ᴴ * X * J D s t = 1 := by
  have inter (b : S) (u : Fin (D.r b)) (g : G) :
      V R s g * ((J D s t)ᴴ * X * J D b u) = (J D s t)ᴴ * X * J D b u * V R b g := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,dual,Matrix.mul_assoc _ (U R g),hc]
    simp only [Matrix.mul_assoc,jt]
  obtain ⟨z,hz⟩ := scalar R s _ (inter s t)
  let test := fun (M : Matrix I I ℂ) =>
    ⟪D.left s t,toEuclideanLin ((J D s t)ᴴ * M) D.vector⟫_ℂ
  have aux (M : Matrix I I ℂ) (c : ℂ)
      (comm : ∀ b u g, V R s g * ((J D s t)ᴴ * M * J D b u) =
        (J D s t)ᴴ * M * J D b u * V R b g)
      (e : (J D s t)ᴴ * M * J D s t = c • 1) : test M = wt D s t * c := by
    unfold test
    rw [vec]
    simp only [map_sum,map_smul,inner_sum,inner_smul_right,← app]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single t]
      · simp [e,ident,(D.left_orthonormal s).1 t]
      · intro u _ hu
        obtain ⟨w,hw⟩ := scalar R s _ (comm s u)
        simp [hw,ident,orthonormal_iff_ite.mp (D.left_orthonormal s),Ne.symm hu]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun u _ => by
        rw [R.inequivalent s b (Ne.symm hb) _ (comm b u)]
        simp
    · simp
  have h1 : test 1 = wt D s t * 1 := by
    refine aux _ _ ?_ ?_
    · intro b u g
      rw [Matrix.mul_one,← Matrix.mul_assoc,dual]
      simp only [Matrix.mul_assoc,jt]
    · simp [iso]
  have e : test X = test 1 := by unfold test; rw [app,hx,app,ident]
  rw [aux X z inter hz,h1] at e
  rw [hz,mul_left_cancel₀ (nz D s t) e,one_smul]

abbrev K := cyclicSpan (R := R) D.vector
lemma gen (g : G) : toEuclideanLin (U R g) D.vector ∈ K D :=
  Submodule.subset_span (Set.mem_range_self g)
lemma inv (g : G) (x : H I) (hx : x ∈ K D) : toEuclideanLin (U R g) x ∈ K D := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,rfl⟩ := h
    have z := gen D (g*a)
    have hn : R.phase g a ≠ 0 := norm_ne_zero_iff.mp (by rw [R.phase_norm]; norm_num)
    have zz := (K D).smul_mem (R.phase g a)⁻¹ z
    rw [show U R (g*a) = R.phase g a • (U R g * U R a) from R.mul_phase g a,
      map_smul,LinearMap.smul_apply,inv_smul_smul₀ hn,app] at zz
    exact zz
  | zero => simp
  | add x y _ _ h k => rw [map_add]; exact (K D).add_mem h k
  | smul a x _ h => rw [map_smul]; exact (K D).smul_mem a h

lemma rev (g : G) (x : H I) (hx : x ∈ K D) : toEuclideanLin (U R g)ᴴ x ∈ K D := by
  have ht : ∀ y ∈ K D, ∃ z ∈ K D, toEuclideanLin (U R g) z = y := by
    let L := (toEuclideanLin (U R g)).restrict (inv D g)
    have hi : Function.Injective L := by
      intro a b h
      apply Subtype.ext
      have e := congrArg (fun v : K D => toEuclideanLin (U R g)ᴴ v.val) h
      change toEuclideanLin (U R g)ᴴ (toEuclideanLin (U R g) a.val) =
        toEuclideanLin (U R g)ᴴ (toEuclideanLin (U R g) b.val) at e
      simpa only [← app,show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,ident] using e
    intro y hy
    obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨y,hy⟩
    exact ⟨z,z.property,congrArg Subtype.val hz⟩
  obtain ⟨z,hz,rfl⟩ := ht x hx
  rw [← app,show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,ident]
  exact hz
lemma self_mem : D.vector ∈ K D := by
  have h := rev D 1 _ (gen D 1)
  rw [← app,show (U R 1)ᴴ * U R 1 = 1 from (R.U 1).property.1,ident] at h
  exact h

def P : Matrix I I ℂ := toEuclideanLin.symm (K D).starProjection.toLinearMap
lemma pact (x : H I) : toEuclideanLin (P D) x = (K D).starProjection x := by
  rw [P,LinearEquiv.apply_symm_apply]; rfl
lemma pc (g : G) : U R g * P D = P D * U R g := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [app,app,pact,pact]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (inv D g _ ((K D).starProjection_apply_mem _))
  intro w hw
  rw [← map_sub,← LinearMap.adjoint_inner_right,← toEuclideanLin_conjTranspose_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero _ _ (rev D g w hw)
lemma inside (s : S) (t : Fin (D.r s)) (x : H (Fin (R.d s))) :
    toEuclideanLin (J D s t) x ∈ K D := by
  have hd := diag D (P D) (pc D) (by rw [pact,Submodule.starProjection_eq_self_iff];exact self_mem D) s t
  let v := toEuclideanLin (J D s t) x
  have hv : (J D s t)ᴴ * J D s t = 1 := by simp [iso]
  have he : ⟪v - (K D).starProjection v,v⟫_ℂ = 0 := by
    change ⟪v - (K D).starProjection v,toEuclideanLin (J D s t) x⟫_ℂ = 0
    rw [← LinearMap.adjoint_inner_left,← toEuclideanLin_conjTranspose_eq_adjoint,map_sub,← pact]
    unfold v
    rw [← app,← app,← app,hv,hd,sub_self,inner_zero_left]
  have hf : ⟪v - (K D).starProjection v,v - (K D).starProjection v⟫_ℂ = 0 := by
    rw [inner_sub_right,he,Submodule.starProjection_inner_eq_zero _ _ ((K D).starProjection_apply_mem _),sub_zero]
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp (inner_self_eq_zero.mp hf)).symm

lemma herm : D.projectorᴴ = D.projector := by
  rw [proj]; simp only [conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]
lemma image (x : H I) : toEuclideanLin D.projector x ∈ K D := by
  rw [proj]
  simp only [map_sum,LinearMap.sum_apply,app]
  exact Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ => inside D s t _
lemma fixJ (s : S) (t : Fin (D.r s)) : D.projector * J D s t = J D s t := by
  rw [proj,Matrix.sum_mul,Finset.sum_eq_single s]
  · rw [Matrix.sum_mul,Finset.sum_eq_single t]
    · rw [Matrix.mul_assoc,iso]; simp
    · intro u _ hu
      rw [Matrix.mul_assoc,iso]; simp [hu]
    · simp
  · intro b _ hb
    rw [Matrix.sum_mul]
    exact Finset.sum_eq_zero fun u _ => by
      rw [Matrix.mul_assoc,different D hb,Matrix.mul_zero]
  · simp
lemma fixes (x : H I) (hx : x ∈ K D) : toEuclideanLin D.projector x = x := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,rfl⟩ := h
    change toEuclideanLin D.projector (toEuclideanLin (U R g) D.vector) = toEuclideanLin (U R g) D.vector
    rw [vec]
    simp only [map_sum,map_smul,← app (U R g),jt,← app D.projector,← Matrix.mul_assoc,fixJ]
  | zero => simp
  | add x y _ _ h k => rw [map_add,h,k]
  | smul a x _ h => rw [map_smul,h]
lemma idemp : D.projector * D.projector = D.projector := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [app,fixes D _ (image D x)]
lemma dim : orbitDimension (R:=R) D.vector = ∑ s, R.d s * D.r s := by
  have hp : LinearMap.IsProj (K D) (toEuclideanLin D.projector) := ⟨image D,fixes D⟩
  have h := hp.trace
  rw [toEuclideanLin_eq_toLin,trace_toLin_eq] at h
  have hd : D.projector.trace = ((∑ s, R.d s * D.r s : ℕ) : ℂ) := by
    rw [proj,trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [trace_sum]
    have e (t : Fin (D.r s)) : (J D s t * (J D s t)ᴴ).trace = (R.d s : ℂ) := by
      rw [trace_mul_comm,iso]; simp
    simp [e,mul_comm]
  exact Nat.cast_injective (R:=ℂ) (h.symm.trans hd)
lemma pos : 0 < ∑ s, R.d s * D.r s := by
  obtain ⟨s,hs⟩ : ∃ s, D.c s ≠ 0 := by
    by_contra! h
    have hw := D.weights
    simp [h] at hw
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨s,Finset.mem_univ _,Nat.mul_pos (R.d_pos s) (Nat.pos_of_ne_zero (mt (D.absent s).mp hs))⟩
end OrbitProof
namespace OrbitProof
open Matrix
open scoped InnerProductSpace MatrixOrder
variable {R : FiniteModel G I S}
variable (D : SchmidtInput R)
abbrev N := orbitDimension (R:=R) D.vector
abbrev rho := pureDensity D.vector
lemma jvec (s : S) (t : Fin (D.r s)) :
    toEuclideanLin (J D s t)ᴴ D.vector = wt D s t • D.left s t := by
  rw [vec]
  simp only [map_sum,map_smul,← app]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp [iso,ident]
    · intro u _ hu; simp [iso,Ne.symm hu]
    · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun u _ => by simp [different D (Ne.symm hb)]
  · simp
lemma coeff (s : S) (t : Fin (D.r s)) :
    Complex.normSq (wt D s t) = Complex.normSq (D.c s) * D.lam s t := by
  rw [wt,map_mul,Complex.normSq_ofReal,← sq,Real.sq_sqrt (D.lam_pos s t).le]
lemma mass (s : S) : (∑ t, Complex.normSq (wt D s t)) = Complex.normSq (D.c s) := by
  simp_rw [coeff,← Finset.mul_sum]
  by_cases hc : D.c s = 0
  · simp [hc]
  · rw [D.lam_sum s hc,mul_one]
lemma vnorm : ⟪D.vector,D.vector⟫_ℂ = 1 := by
  conv_lhs => rhs; rw [vec]
  simp only [inner_sum,inner_smul_right,← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint,jvec,inner_smul_left]
  have e (s : S) (t : Fin (D.r s)) :
      wt D s t * (conj (wt D s t) * ⟪D.left s t,D.left s t⟫_ℂ) = (Complex.normSq (wt D s t):ℂ) := by
    rw [orthonormal_iff_ite.mp (D.left_orthonormal s),if_pos rfl,mul_one,Complex.mul_conj]
  simp_rw [e,← Complex.ofReal_sum,mass,D.weights,Complex.ofReal_one]
lemma pure_trace (X : Matrix I I ℂ) :
    (X * rho D).trace = ⟪D.vector,toEuclideanLin X D.vector⟫_ℂ := by
  change (X * vecMulVec D.vector.ofLp (star D.vector.ofLp)).trace = _
  rw [mul_vecMulVec,trace_vecMulVec]; rfl
lemma pure_mult (X : Matrix I I ℂ) :
    rho D * X * rho D = (X * rho D).trace • rho D := by
  let v := D.vector.ofLp
  change vecMulVec v (star v) * X * vecMulVec v (star v) =
    (X * vecMulVec v (star v)).trace • vecMulVec v (star v)
  rw [Matrix.mul_assoc,mul_vecMulVec,trace_vecMulVec,mul_vecMulVec]
  ext i j
  simp [vecMulVec,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,mul_comm,mul_left_comm,mul_assoc]
lemma rherm : (rho D)ᴴ = rho D := by ext; simp [rho,pureDensity,mul_comm]
lemma rtrace : (rho D).trace = 1 := by simpa only [Matrix.one_mul,ident,vnorm] using pure_trace D 1
lemma rsq : rho D * rho D = rho D := by simpa [rtrace] using pure_mult D 1
lemma qr : D.projector * rho D = rho D := by
  change D.projector * vecMulVec D.vector.ofLp (star D.vector.ofLp) = _
  rw [mul_vecMulVec,show D.projector *ᵥ D.vector.ofLp = D.vector.ofLp from
    congrArg WithLp.ofLp (fixes D _ (self_mem D))]
  rfl
lemma rq : rho D * D.projector = rho D := by
  simpa only [conjTranspose_mul,herm,rherm] using congrArg Matrix.conjTranspose (qr D)
lemma trblock (s : S) (t u : Fin (D.r s)) :
    ((J D s t)ᴴ * rho D * J D s u).trace =
      if t=u then (Complex.normSq (wt D s t):ℂ) else 0 := by
  rw [trace_mul_cycle,pure_trace,app,← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint,jvec,jvec,inner_smul_left,inner_smul_right,
    orthonormal_iff_ite.mp (D.left_orthonormal s)]
  split
  · subst u; simp [mul_comm,Complex.mul_conj]
  · rename_i h; simp [Ne.symm h]
def avg (R : FiniteModel G I S) (X : Matrix I I ℂ) := ∫ g, densityOrbit R X g ∂(R.dg)
lemma intg (R : FiniteModel G I S) (X : Matrix I I ℂ) :
    Integrable (densityOrbit R X) R.dg := by
  letI : IsProbabilityMeasure R.dg := ⟨R.haar_probability⟩
  exact (R.continuous_conjugation X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma commute (R : FiniteModel G I S) (X : Matrix I I ℂ) (g : G) :
    U R g * avg R X = avg R X * U R g := by
  let L : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun Y => U R g * Y * (U R g)ᴴ
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  have e (h : G) : L (densityOrbit R X h) = densityOrbit R X (g*h) := by
    change U R g * (U R h * X * (U R h)ᴴ) * (U R g)ᴴ = U R (g*h) * X * (U R (g*h))ᴴ
    have z : R.phase g h * star (R.phase g h) = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,R.phase_norm];simp
    rw [show U R (g*h) = R.phase g h • (U R g * U R h) from R.mul_phase g h]
    simp only [conjTranspose_smul,conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      z,show star (R.phase g h) * R.phase g h = 1 by rw [mul_comm,z],one_smul,Matrix.mul_assoc]
  have hh : L.toContinuousLinearMap (avg R X) = avg R X := by
    unfold avg
    rw [← L.toContinuousLinearMap.integral_comp_comm (intg R X)]
    change (∫ h, L (densityOrbit R X h) ∂(R.dg)) = _
    simp_rw [e]
    have m : Measurable (fun h => g*h) := (continuous_const.mul continuous_id).measurable
    have a := integral_map (μ:=R.dg) m.aemeasurable (f:=densityOrbit R X)
      (by rw [R.haar_left]; exact (intg R X).aestronglyMeasurable)
    rw [R.haar_left] at a
    exact a.symm
  change U R g * avg R X * (U R g)ᴴ = avg R X at hh
  simpa only [Matrix.mul_assoc,show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,
    Matrix.mul_one] using congrArg (fun M => M * U R g) hh
lemma block_avg (X : Matrix I I ℂ) (s : S) (t u : Fin (D.r s)) :
    ((J D s t)ᴴ * avg R X * J D s u).trace = ((J D s t)ᴴ * X * J D s u).trace := by
  letI : IsProbabilityMeasure R.dg := ⟨R.haar_probability⟩
  let L : Matrix I I ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => ((J D s t)ᴴ * Y * J D s u).trace
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  have e (g : G) : L (densityOrbit R X g) = L X := by
    have h : (U R g)ᴴ * J D s u = J D s u * (V R s g)ᴴ := by
      simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
        congrArg Matrix.conjTranspose (dual D s u g).symm
    change ((J D s t)ᴴ * (U R g * X * (U R g)ᴴ) * J D s u).trace = ((J D s t)ᴴ * X * J D s u).trace
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← dual,Matrix.mul_assoc _ (U R g)ᴴ,h,
      ← Matrix.mul_assoc,trace_mul_cycle]
    simp only [← Matrix.mul_assoc,show (V R s g)ᴴ * V R s g = 1 from (R.rep s g).property.1,Matrix.one_mul]
  change L.toContinuousLinearMap (avg R X) = L X
  rw [avg,← L.toContinuousLinearMap.integral_comp_comm (intg R X)]
  change (∫ g, L (densityOrbit R X g) ∂(R.dg)) = _
  simp_rw [e]
  simp
lemma trace_seed {X : Matrix I I ℂ} (h : IsSeed R X) (s : S) (t : Fin (D.r s)) :
    ((J D s t)ᴴ * X * J D s t).trace = (R.d s:ℂ) := by
  rw [← block_avg,show avg R X = 1 from h.2.2.2]
  simp [iso]
lemma qtrace {X : Matrix I I ℂ} (h : IsSeed R X) :
    (X * D.projector).trace = (N D : ℂ) := by
  rw [proj,Matrix.mul_sum,trace_sum,N,dim]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_sum,trace_sum]
  have e (t : Fin (D.r s)) : (X * (J D s t * (J D s t)ᴴ)).trace = (R.d s:ℂ) := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,trace_seed D h]
  simp [e,mul_comm]

lemma upper {X : Matrix I I ℂ} (h : IsSeed R X) :
    likelihood X (rho D) ≤ (N D:ℝ) ∧
      (likelihood X (rho D) = (N D:ℝ) → D.projector * X * D.projector = (N D:ℂ) • rho D) := by
  let B := D.projector - rho D
  have hb : Bᴴ = B := by simp only [B,conjTranspose_sub,herm,rherm]
  have bb : B * B = B := by simp [B,Matrix.sub_mul,Matrix.mul_sub,idemp,qr,rq,rsq]
  obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.1.nonneg
  change X = Fᴴ * F at hF
  have e : ((F*B)ᴴ * (F*B)).trace = (N D:ℂ) - (X * rho D).trace := by
    rw [conjTranspose_mul,hb,← Matrix.mul_assoc,Matrix.mul_assoc B Fᴴ,← hF,trace_mul_cycle,
      bb,trace_mul_comm]
    unfold B
    rw [Matrix.mul_sub,trace_sub,qtrace D h]
  have hp := (posSemidef_conjTranspose_mul_self (F*B)).trace_nonneg
  rw [e,Complex.nonneg_iff,Complex.sub_re,Complex.natCast_re,Complex.sub_im,Complex.natCast_im] at hp
  refine ⟨sub_nonneg.mp hp.1,fun he => ?_⟩
  change (X * rho D).trace.re = (N D:ℝ) at he
  have ht : (X * rho D).trace = (N D:ℂ) :=
    Complex.ext (by simpa using he) (by simp; linarith [hp.2])
  rw [ht,sub_self,trace_conjTranspose_mul_self_eq_zero_iff] at e
  unfold B at e
  rw [Matrix.mul_sub,sub_eq_zero] at e
  have ee := congrArg Matrix.conjTranspose e
  simp only [conjTranspose_mul,herm,rherm] at ee
  rw [hF,← Matrix.mul_assoc,ee,Matrix.mul_assoc _ F,e,← Matrix.mul_assoc,Matrix.mul_assoc _ Fᴴ,
    ← hF,pure_mult,ht]

lemma weights_iff :
    (∀ s t, (N D : ℝ) * Complex.normSq (wt D s t) = R.d s) ↔ D.Balanced := by
  have hn : 0 < N D := by rw [N,dim];exact pos D
  have nn : (N D:ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hc (s : S) : (N D:ℝ) * Complex.normSq (D.c s) = (R.d s:ℝ) * D.r s := by
      rw [← mass,Finset.mul_sum]
      simp [h,mul_comm]
    constructor
    · intro s
      rw [eq_div_iff nn,mul_comm,Nat.cast_mul]; exact hc s
    · intro s t
      have e := h s t
      rw [coeff,← mul_assoc,hc,mul_assoc] at e
      have hh := mul_left_cancel₀ (show (R.d s:ℝ) ≠ 0 by exact_mod_cast (R.d_pos s).ne')
        (e.trans (mul_one _).symm)
      exact eq_inv_of_mul_eq_one_right hh
  · rintro ⟨hc,hl⟩ s t
    have hr : (D.r s:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt).ne'
    rw [coeff,hl,hc,Nat.cast_mul]
    change (N D:ℝ) * ((R.d s:ℝ) * D.r s / N D * (D.r s:ℝ)⁻¹) = _
    field_simp

lemma necessary {X : Matrix I I ℂ} (h : IsSeed R X) (he : likelihood X (rho D) = N D) :
    D.Balanced := by
  apply (weights_iff D).mp
  intro s t
  have ff : (J D s t)ᴴ * D.projector = (J D s t)ᴴ := by
    simpa [herm] using congrArg Matrix.conjTranspose (fixJ D s t)
  have e := congrArg (fun M => ((J D s t)ᴴ * M * J D s t).trace) ((upper D h).2 he)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ff,Matrix.mul_assoc,fixJ,trace_seed D h,
    Matrix.mul_smul,Matrix.smul_mul,trace_smul,trblock,if_pos rfl,smul_eq_mul] at e
  exact_mod_cast e.symm

lemma qcomm (g : G) : U R g * D.projector = D.projector * U R g := by
  rw [proj]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_assoc,jt,Matrix.mul_assoc,dual,Matrix.mul_assoc]
lemma support (Y : Matrix I I ℂ) (hy : D.projector * Y * D.projector = Y) :
    D.projector * avg R Y * D.projector = avg R Y := by
  let L : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun X => D.projector * X * D.projector
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp }
  change L.toContinuousLinearMap (avg R Y) = _
  rw [avg,← L.toContinuousLinearMap.integral_comp_comm (intg R Y)]
  apply integral_congr_ae
  filter_upwards with g
  have h : (U R g)ᴴ * D.projector = D.projector * (U R g)ᴴ := by
    simpa only [conjTranspose_mul,herm] using congrArg Matrix.conjTranspose (qcomm D g).symm
  change D.projector * (U R g * Y * (U R g)ᴴ) * D.projector = U R g * Y * (U R g)ᴴ
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← qcomm,Matrix.mul_assoc _ (U R g)ᴴ,h,
    ← Matrix.mul_assoc,Matrix.mul_assoc (U R g),Matrix.mul_assoc (U R g),hy]

lemma vanishes (Y : Matrix I I ℂ) (hy : D.projector * Y * D.projector = Y)
    (ht : ∀ s (t u : Fin (D.r s)), ((J D s t)ᴴ * Y * J D s u).trace = 0) :
    avg R Y = 0 := by
  have z (s b : S) (t : Fin (D.r s)) (u : Fin (D.r b)) :
      (J D s t)ᴴ * avg R Y * J D b u = 0 := by
    have he (g : G) : V R s g * ((J D s t)ᴴ * avg R Y * J D b u) =
        (J D s t)ᴴ * avg R Y * J D b u * V R b g := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,dual,Matrix.mul_assoc _ (U R g),commute]
      simp only [Matrix.mul_assoc,jt]
    by_cases hb : s=b
    · subst b
      obtain ⟨c,hc⟩ := scalar R s _ he
      have hh := block_avg D Y s t u
      rw [hc,trace_smul,trace_one,Fintype.card_fin,ht,smul_eq_mul] at hh
      rw [hc,(mul_eq_zero.mp hh).resolve_right (by exact_mod_cast (R.d_pos s).ne'),zero_smul]
    exact R.inequivalent s b hb _ he
  rw [← support D Y hy,proj]
  simp only [Matrix.sum_mul]
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
  simp only [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun u _ => ?_
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (J D s t),Matrix.mul_assoc (J D s t),z,
    Matrix.mul_zero,Matrix.zero_mul]

lemma sufficient (hb : D.Balanced) :
    ∃ X, IsSeed R X ∧ likelihood X (rho D) = N D := by
  let Y := (N D:ℂ) • rho D - D.projector
  have hy : avg R Y = 0 := by
    apply vanishes D
    · simp only [Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,qr,rq,idemp]
    intro s t u
    unfold Y
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,trace_sub,trace_smul,
      trblock,Matrix.mul_assoc,fixJ,iso,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,smul_eq_mul]
    by_cases he : t=u
    · rw [if_pos he,if_pos he,one_mul,sub_eq_zero]
      exact_mod_cast (weights_iff D).mpr hb s t
    · simp [he]
  letI : IsProbabilityMeasure R.dg := ⟨R.haar_probability⟩
  have hi : avg R (1+Y) = 1 := by
    have e : densityOrbit R (1+Y) = fun g => 1 + densityOrbit R Y g := by
      funext g
      simp only [densityOrbit,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
        show (R.U g : Matrix I I ℂ) * (R.U g : Matrix I I ℂ)ᴴ = 1 from (R.U g).property.2]
    rw [avg,e,integral_add (integrable_const _) (intg R Y),show (∫ g, densityOrbit R Y g ∂(R.dg)) = 0 from hy]
    simp
  have hp : (1 + Y).PosSemidef := by
    have a : (1 - D.projector).PosSemidef := by
      have e : (1 - D.projector)ᴴ * (1 - D.projector) = 1 - D.projector := by
        rw [conjTranspose_sub,conjTranspose_one,herm,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
          Matrix.mul_one,idemp,sub_self,sub_zero]
      rw [← e]
      exact posSemidef_conjTranspose_mul_self _
    have b : (rho D).PosSemidef := by
      simpa only [rherm,rsq] using posSemidef_conjTranspose_mul_self (rho D)
    rw [show (1 + Y) = (1 - D.projector) + (N D:ℂ) • rho D by unfold Y; abel]
    exact a.add (b.smul (by simp [Complex.nonneg_iff]))
  refine ⟨1+Y,⟨hp,(R.continuous_conjugation _).measurable,intg R _,hi⟩,?_⟩
  simp only [likelihood,effectProb,Y,Matrix.add_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.smul_mul,
    qr,rsq,trace_add,trace_sub,trace_smul,rtrace,smul_eq_mul]
  simp
end OrbitProof

variable (R : FiniteModel G I S)

variable {R}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G]

/-- PDF pp.9–10, Theorem 2, Eqs.(18)–(19): equality is attainable by a
suitable measurement iff the pure input has the specified balanced form. -/
theorem solution (_finite : FiniteDimensional ℝ E) (_lie : LieGroup 𝓘(ℝ, E) ∞ G)
    (R : FiniteModel G I S) (D : SchmidtInput R) :
    (∀ Xi, IsSeed R Xi → likelihood Xi (QAlgorithms.pureDensity D.vector) ≤
      orbitDimension (R := R) D.vector) ∧
    ((∃ Xi, IsSeed R Xi ∧ likelihood Xi (QAlgorithms.pureDensity D.vector) =
      orbitDimension (R := R) D.vector) ↔ D.Balanced) := by
  refine ⟨fun _ h => (OrbitProof.upper D h).1,?_⟩
  exact ⟨fun ⟨_,h,he⟩ => OrbitProof.necessary D h he,OrbitProof.sufficient D⟩

end
