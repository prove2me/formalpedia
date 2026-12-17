-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P39.external_entanglement_saturation
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T18:45:48.584026+00:00
-- url     : https://prove2.me/submissions/f12e2849-6d05-4e95-98bd-c98c7eb49b4c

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
namespace OrbitProof
open Matrix
open scoped InnerProductSpace MatrixOrder
variable {R : FiniteModel G I S}
lemma basisON {m n : ℕ} (h : m ≤ n) :
    Orthonormal ℂ (fun i : Fin m => ket (Fin.castLE h i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hh : Fin.castLE h i = Fin.castLE h j ↔ i = j := by simp [Fin.ext_iff]
  simp [ket,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,hh,eq_comm]
lemma shape (R : FiniteModel G I S) : ∃ D : SchmidtInput R, D.OptimalShape := by
  let r := fun s => min (R.d s) (R.m s)
  have hr (s : S) : 0 < r s := lt_min (R.d_pos s) (R.m_pos s)
  have hn : 0 < ceilingLikelihood R :=
    Finset.sum_pos (fun s _ => Nat.mul_pos (R.d_pos s) (hr s)) Finset.univ_nonempty
  let c := fun s => (Real.sqrt (((R.d s * r s : ℕ):ℝ) / ceilingLikelihood R) : ℂ)
  have e (s : S) : Complex.normSq (c s) = ((R.d s * r s : ℕ):ℝ) / ceilingLikelihood R := by
    unfold c; rw [Complex.normSq_ofReal,← sq,Real.sq_sqrt (by positivity)]
  have hc (s : S) : c s ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast Nat.mul_pos (R.d_pos s) (hr s))
      (by exact_mod_cast hn))).ne'
  refine ⟨{ c := c
            weights := ?_
            r := r
            absent := fun s => iff_of_false (hr s).ne' (hc s)
            rank_bound := fun _ => le_rfl
            lam := fun s _ => (r s : ℝ)⁻¹
            lam_pos := fun s _ => inv_pos.mpr (by exact_mod_cast hr s)
            lam_sum := ?_
            left := fun s i => ket (Fin.castLE (min_le_left (R.d s) (R.m s)) i)
            right := fun s i => ket (Fin.castLE (min_le_right (R.d s) (R.m s)) i)
            left_orthonormal := fun _ => basisON _
            right_orthonormal := fun _ => basisON _ },fun _ => rfl,?_,e⟩
  · simp_rw [e,← Finset.sum_div,← Nat.cast_sum]
    exact div_self (by exact_mod_cast hn.ne')
  · intro s _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (hr s).ne')
  · intro s t
    change (r s : ℝ)⁻¹ = _
    simp [r]
variable (D : SchmidtInput R)
lemma ceil : N D ≤ ceilingLikelihood R := by
  rw [N,dim,ceilingLikelihood]
  exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (D.rank_bound s)
lemma full (h : D.OptimalShape) : N D = ceilingLikelihood R ∧ D.Balanced := by
  have e : N D = ceilingLikelihood R := by
    rw [N,dim,ceilingLikelihood]
    exact Finset.sum_congr rfl fun s _ => by rw [h.1]
  refine ⟨e,fun s => ?_,fun s t => ?_⟩
  · unfold N at e
    rw [e,h.1];exact h.2.2 s
  · exact (h.2.1 s t).trans (by rw [h.1,Nat.cast_min])
end OrbitProof
namespace OrbitProof
open Matrix
open scoped InnerProductSpace MatrixOrder
variable {R : FiniteModel G I S}
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
lemma swapBound (F : Matrix A B ℂ) {c : ℝ} (hc : 0 < c)
    (hp : Fᴴ * F ≤ c • (1 : Matrix B B ℂ)) : F * Fᴴ ≤ c • (1 : Matrix A A ℂ) := by
  let W := c • (1 : Matrix A A ℂ) - F * Fᴴ
  have he : c • W = Wᴴ * W + F * (c • (1 : Matrix B B ℂ) - Fᴴ * F) * Fᴴ := by
    simp only [W,conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,smul_sub]
    abel
  have h := (posSemidef_conjTranspose_mul_self W).add
    ((sub_nonneg.mpr hp).posSemidef.mul_mul_conjTranspose_same F)
  rw [← he] at h
  have e := h.smul (inv_nonneg.mpr hc.le)
  rw [inv_smul_smul₀ hc.ne'] at e
  exact sub_nonneg.mp e.nonneg

lemma traceBound (X : Matrix A A ℂ) (h : X.PosSemidef) :
    X ≤ X.trace.re • (1 : Matrix A A ℂ) := by
  let V := (h.1.eigenvectorUnitary : Matrix A A ℂ)
  let D := diagonal (RCLike.ofReal ∘ h.1.eigenvalues : A → ℂ)
  have e : X = V * D * Vᴴ := h.1.spectral_theorem
  have hp : (X.trace.re • (1 : Matrix A A ℂ) - D).PosSemidef := by
    have eq : X.trace.re • (1 : Matrix A A ℂ) - D =
        diagonal (fun i => (X.trace.re : ℂ) - (h.1.eigenvalues i:ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [D,one_apply,hij]
    rw [eq]
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ (X.trace.re : ℂ) - (h.1.eigenvalues i:ℂ)
    rw [sub_nonneg,Complex.real_le_real]
    have et : X.trace.re = ∑ j, h.1.eigenvalues j := by
      conv => lhs; rw [h.1.trace_eq_sum_eigenvalues]
      simp
    rw [et]
    exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)
  have q := hp.mul_mul_conjTranspose_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,← e,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    show V * Vᴴ = 1 from h.1.eigenvectorUnitary.property.2] at q
  exact sub_nonneg.mp q.nonneg

def cut {d m : ℕ} (Y : Matrix A (Fin d × Fin m) ℂ) (i : Fin d) : Matrix A (Fin m) ℂ :=
  Matrix.of fun k a => Y k (i,a)

lemma sectorBound {d m : ℕ} (Y : Matrix A (Fin d × Fin m) ℂ) (hd : 0 < d)
    (h : ∑ i, (cut Y i)ᴴ * cut Y i = (d:ℝ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    Y * Yᴴ ≤ ((d * min d m : ℕ):ℝ) • (1 : Matrix A A ℂ) := by
  have splitY : Y * Yᴴ = ∑ i, cut Y i * (cut Y i)ᴴ := by
    ext k l
    simp [mul_apply, Fintype.sum_prod_type,Matrix.sum_apply,cut]
  rcases le_total d m with hdm|hmd
  · rw [min_eq_left hdm,splitY]
    have hh : ((d*d:ℕ):ℝ) • (1 : Matrix A A ℂ) =
        ∑ _i : Fin d, (d:ℝ) • (1 : Matrix A A ℂ) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_mul]
    rw [hh]
    apply Finset.sum_le_sum
    intro i _
    apply swapBound _ (by exact_mod_cast hd)
    rw [← h]
    exact Finset.single_le_sum (fun j _ => (posSemidef_conjTranspose_mul_self (cut Y j)).nonneg) (Finset.mem_univ i)
  · rw [min_eq_right hmd]
    have et : (Y * Yᴴ).trace.re = ((d*m:ℕ):ℝ) := by
      rw [splitY,trace_sum]
      simp_rw [trace_mul_comm (cut Y _)]
      rw [← trace_sum,h,trace_smul,trace_one]
      simp
    rw [← et]
    exact traceBound _ (posSemidef_self_mul_conjTranspose Y)

def tight (R : FiniteModel G I S) (X : Matrix I I ℂ) : Prop :=
  ∀ T : Matrix I I ℂ, (∀ g, U R g * T = T * U R g) → (T * X).trace = T.trace

def slot (R : FiniteModel G I S) (s : S) (a : Fin (R.m s)) :=
  R.embed s * inc (Fin (R.d s)) (ket a)
lemma slotT (R : FiniteModel G I S) (s : S) (a : Fin (R.m s)) (g : G) :
    U R g * slot R s a = slot R s a * V R s g := by
  unfold slot U V
  rw [← Matrix.mul_assoc,R.intertwines,Matrix.mul_assoc,inc_rep,Matrix.mul_assoc]
lemma slotDual (R : FiniteModel G I S) (s : S) (a : Fin (R.m s)) (g : G) :
    V R s g * (slot R s a)ᴴ = (slot R s a)ᴴ * U R g := by
  have h := congrArg Matrix.conjTranspose (slotT R s a g)
  simp only [conjTranspose_mul] at h
  have e : (U R g)ᴴ * U R g = 1 := (R.U g).property.1
  have f : V R s g * (V R s g)ᴴ = 1 := (R.rep s g).property.2
  calc
    _ = V R s g * ((slot R s a)ᴴ * (U R g)ᴴ) * U R g := by simp only [Matrix.mul_assoc,e,Matrix.mul_one]
    _ = _ := by rw [h,← Matrix.mul_assoc,f,Matrix.one_mul]

lemma entries {d m : ℕ} (Y : Matrix A (Fin d × Fin m) ℂ) (a : Fin m) (k : A) (i : Fin d) :
    (Y * inc (Fin d) (ket a)) k i = Y k (i,a) := by
  simp [mul_apply,inc,ket,Fintype.sum_prod_type,EuclideanSpace.single_apply,mul_ite]

lemma marginal (F : Matrix I I ℂ) (h : tight R (Fᴴ * F)) (s : S) :
    ∑ i, (cut (F * R.embed s) i)ᴴ * cut (F * R.embed s) i =
      (R.d s:ℝ) • (1 : Matrix (Fin (R.m s)) (Fin (R.m s)) ℂ) := by
  ext a b
  have ht := h (slot R s b * (slot R s a)ᴴ) (fun g => by
    rw [← Matrix.mul_assoc,slotT,Matrix.mul_assoc,slotDual,Matrix.mul_assoc])
  have e : ((F * slot R s a)ᴴ * (F * slot R s b)).trace =
      ((slot R s a)ᴴ * slot R s b).trace := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (slot R s a)ᴴ,
      trace_mul_cycle,← Matrix.mul_assoc,Matrix.mul_assoc _ Fᴴ F,ht,trace_mul_comm]
  have iso' : (slot R s a)ᴴ * slot R s b =
      (if a=b then (1:ℂ) else 0) • 1 := by
    unfold slot
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
      R.embed_isometry,Matrix.one_mul,inc_pair]
    simp [ket,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,eq_comm]
  rw [iso',trace_smul,trace_one] at e
  have aux (Y : Matrix I (Fin (R.d s) × Fin (R.m s)) ℂ) :
      ((Y * inc (Fin (R.d s)) (ket a))ᴴ * (Y * inc (Fin (R.d s)) (ket b))).trace =
      (∑ i, (cut Y i)ᴴ * cut Y i) a b := by
    simp only [trace,diag_apply,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_apply,mul_apply]
    simp only [cut,of_apply,conjTranspose_apply,entries]
  rw [← aux]
  unfold slot at e
  rw [← Matrix.mul_assoc F,← Matrix.mul_assoc F] at e
  by_cases hab : a=b <;> simpa [hab,one_apply] using e

set_option maxHeartbeats 800000 in
lemma uniformBound (X : Matrix I I ℂ) (hx : X.PosSemidef) (ht : tight R X) :
    X ≤ (ceilingLikelihood R:ℝ) • (1 : Matrix I I ℂ) := by
  obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  change X = Fᴴ * F at hF
  subst X
  have hn : 0 < ceilingLikelihood R :=
    Finset.sum_pos (fun s _ => Nat.mul_pos (R.d_pos s) (lt_min (R.d_pos s) (R.m_pos s))) Finset.univ_nonempty
  have flip := swapBound Fᴴ (c := (ceilingLikelihood R:ℝ)) (by exact_mod_cast hn)
  rw [conjTranspose_conjTranspose] at flip
  apply flip
  have e : F * Fᴴ = ∑ s, (F * R.embed s) * (F * R.embed s)ᴴ := by
    calc
      _ = F * (∑ s, R.embed s * (R.embed s)ᴴ) * Fᴴ := by rw [R.embed_complete,Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
  rw [e,ceilingLikelihood,Nat.cast_sum,Finset.sum_smul]
  exact Finset.sum_le_sum fun s _ => sectorBound (F * R.embed s) (R.d_pos s) (marginal F ht s)

lemma payoff (X Z : Matrix I I ℂ) (hx : X.PosSemidef) (ht : tight R X) (hz : IsDensityMatrix Z) :
    likelihood X Z ≤ ceilingLikelihood R := by
  obtain ⟨F,hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz.1.nonneg
  change Z = Fᴴ * F at hF
  have hp := ((sub_nonneg.mpr (uniformBound X hx ht)).posSemidef.mul_mul_conjTranspose_same F).trace_nonneg
  rw [trace_mul_cycle,← hF,trace_mul_comm,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,
    trace_smul,hz.2,Complex.nonneg_iff] at hp
  simpa [likelihood,effectProb] using hp.1

def pairCL (T : Matrix I I ℂ) : Matrix I I ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (T * Y).trace
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp }
lemma seedTight {X : Matrix I I ℂ} (hx : IsSeed R X) : tight R X := by
  letI : IsProbabilityMeasure R.dg := ⟨R.haar_probability⟩
  intro T h
  have e (g : G) : pairCL T (densityOrbit R X g) = (T * X).trace := by
    change (T * (U R g * X * (U R g)ᴴ)).trace = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← h,trace_mul_cycle,← Matrix.mul_assoc,
      show (U R g)ᴴ * U R g = 1 from (R.U g).property.1,Matrix.one_mul]
  have q := (pairCL T).integral_comp_comm hx.2.2.1
  rw [hx.2.2.2] at q
  simp_rw [e] at q
  simpa [pairCL] using q
end OrbitProof
namespace OrbitProof
open Matrix
open scoped Kronecker
variable {R : FiniteModel G I S}
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

def amp (n : ℕ) (X : Matrix A B ℂ) := X.kronecker (1 : Matrix (Fin n) (Fin n) ℂ)
lemma ampMul (n : ℕ) (X : Matrix A B ℂ) (Y : Matrix B C ℂ) :
    amp n X * amp n Y = amp n (X * Y) := by
  unfold amp Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
lemma ampStar (n : ℕ) (X : Matrix A B ℂ) : (amp n X)ᴴ = amp n Xᴴ := by
  unfold amp Matrix.kronecker
  rw [conjTranspose_kronecker,conjTranspose_one]
lemma ampOne (n : ℕ) : amp n (1 : Matrix A A ℂ) = 1 := one_kronecker_one
def liftU (n : ℕ) (V : Matrix.unitaryGroup A ℂ) : Matrix.unitaryGroup (A × Fin n) ℂ :=
  ⟨amp n (V : Matrix A A ℂ), by
    let X := (V : Matrix A A ℂ)
    change (amp n X)ᴴ * amp n X = 1 ∧ amp n X * (amp n X)ᴴ = 1
    rw [ampStar,ampMul,ampMul,show Xᴴ * X = 1 from V.property.1,show X * Xᴴ = 1 from V.property.2,ampOne]
    exact ⟨rfl,rfl⟩⟩
def relabel (d m n : ℕ) : Fin d × Fin (m*n) ≃ (Fin d × Fin m) × Fin n :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm
def beam (R : FiniteModel G I S) (n : ℕ) (s : S) :=
  (amp n (R.embed s)).submatrix id (relabel (R.d s) (R.m s) n)
lemma isoBeam (R : FiniteModel G I S) (n : ℕ) (s : S) : (beam R n s)ᴴ * beam R n s = 1 := by
  unfold beam
  rw [conjTranspose_submatrix,← submatrix_mul _ _ _ id _ Function.bijective_id,
    ampStar,ampMul,R.embed_isometry,ampOne,submatrix_one_equiv]
lemma orthBeam (R : FiniteModel G I S) (n : ℕ) (s t : S) (hst : s ≠ t) :
    (beam R n s)ᴴ * beam R n t = 0 := by
  unfold beam
  rw [conjTranspose_submatrix,← submatrix_mul _ _ _ id _ Function.bijective_id,
    ampStar,ampMul,R.embed_orthogonal s t hst]
  simp [amp]
lemma beamFull (R : FiniteModel G I S) (n : ℕ) :
    ∑ s, beam R n s * (beam R n s)ᴴ = 1 := by
  simp only [beam,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_id_id,ampStar,ampMul]
  have eq : ∀ f : S → Matrix I I ℂ, ∑ s, amp n (f s) = amp n (∑ s, f s) := by
    intro f
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [amp,Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]
  rw [eq (fun s => R.embed s * (R.embed s)ᴴ),R.embed_complete,ampOne]
lemma ampRep {d m n : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) :
    (amp n (V.kronecker (1 : Matrix (Fin m) (Fin m) ℂ))).submatrix
      (relabel d m n) (relabel d m n) = V.kronecker (1 : Matrix (Fin (m*n)) (Fin (m*n)) ℂ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have e : a=b ↔ (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 ∧
      (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 := by
    rw [← Prod.ext_iff,Equiv.apply_eq_iff_eq]
  simp [amp,submatrix_apply,relabel,kroneckerMap_apply,one_apply,e,ite_and,mul_ite,ite_mul]
  split_ifs <;> rfl
lemma beamAction (R : FiniteModel G I S) (n : ℕ) (g : G) (s : S) :
    amp n (U R g) * beam R n s =
    beam R n s * (V R s g).kronecker (1 : Matrix (Fin (R.m s*n)) (Fin (R.m s*n)) ℂ) := by
  unfold beam U V
  rw [← ampRep,submatrix_mul_equiv,ampMul,← R.intertwines,← ampMul]
  rw [submatrix_mul _ _ id id _ Function.bijective_id,submatrix_id_id]
lemma ampCont (n : ℕ) : Continuous (amp (A:=A) (B:=A) n) := by
  let L : Matrix A A ℂ →ₗ[ℂ] Matrix (A × Fin n) (A × Fin n) ℂ :=
    { toFun := amp n
      map_add' := by intros; unfold amp Matrix.kronecker; rw [add_kronecker]
      map_smul' := by intros; unfold amp Matrix.kronecker; rw [smul_kronecker]; rfl }
  exact L.continuous_of_finiteDimensional
lemma conjCont (R : FiniteModel G I S) (n : ℕ) (X : Matrix (I × Fin n) (I × Fin n) ℂ) :
    Continuous (fun g => amp n (U R g) * X * (amp n (U R g))ᴴ) := by
  apply continuous_matrix
  rintro ⟨i,a⟩ ⟨j,b⟩
  let Y : Matrix I I ℂ := Matrix.of fun k l => X (k,a) (l,b)
  have he (g : G) : (amp n (U R g) * X * (amp n (U R g))ᴴ) (i,a) (j,b) =
      (U R g * Y * (U R g)ᴴ) i j := by
    simp [amp,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,one_apply,mul_ite,ite_mul,Y,apply_ite (starRingEnd ℂ)]
  simp_rw [he]
  exact ((Matrix.entryLinearMap ℂ ℂ i j).continuous_of_finiteDimensional).comp (R.continuous_conjugation Y)

def assist (R : FiniteModel G I S) (n : ℕ) [NeZero n] : FiniteModel G (I × Fin n) S where
  d := R.d
  m := fun s => R.m s * n
  d_pos := R.d_pos
  m_pos := fun s => Nat.mul_pos (R.m_pos s) (Nat.pos_of_ne_zero (NeZero.ne n))
  U := fun g => liftU n (R.U g)
  rep := R.rep
  phase := R.phase
  phase_norm := R.phase_norm
  mul_phase := by
    intro g h
    change amp n (U R (g*h)) = R.phase g h • (amp n (U R g) * amp n (U R h))
    rw [ampMul]
    unfold U
    rw [R.mul_phase]
    unfold amp Matrix.kronecker
    rw [smul_kronecker]
  rep_mul := R.rep_mul
  measurable_U := (ampCont n).measurable.comp R.measurable_U
  continuous_conjugation := conjCont R n
  measurable_rep := R.measurable_rep
  continuous_rep_conjugation := R.continuous_rep_conjugation
  irreducible := R.irreducible
  inequivalent := R.inequivalent
  embed := beam R n
  embed_isometry := isoBeam R n
  embed_orthogonal := orthBeam R n
  embed_complete := beamFull R n
  intertwines := beamAction R n
  dg := R.dg
  haar_probability := R.haar_probability
  haar_left := R.haar_left
  haar_right := R.haar_right

lemma attain (R : FiniteModel G I S) :
    ∃ (psi : H I) (Xi : Matrix I I ℂ), IsState psi ∧ IsSeed R Xi ∧
      likelihood Xi (pureDensity psi) = ceilingLikelihood R := by
  obtain ⟨D,hd⟩ := shape R
  obtain ⟨e,hb⟩ := full D hd
  obtain ⟨X,hx,hl⟩ := sufficient D hb
  refine ⟨D.vector,X,?_,hx,hl.trans (by rw [e])⟩
  have hv := congrArg Complex.re (vnorm D)
  simp at hv
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at hv
  unfold IsState
  nlinarith [norm_nonneg D.vector]
set_option maxHeartbeats 1200000 in
lemma assistedMax (R : FiniteModel G I S) (n : ℕ) (hn : 0 < n) :
    AssistedMaximum R n (assistedCeiling R n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  have e : ceilingLikelihood (assist R n) = assistedCeiling R n := rfl
  rw [← e]
  have seed (X : Matrix (I × Fin n) (I × Fin n) ℂ) : AssistedSeed R n X ↔ IsSeed (assist R n) X := by
    unfold AssistedSeed IsSeed densityOrbit assistedAction
    rfl
  unfold AssistedMaximum
  simp only [seed]
  refine ⟨fun Z X hz hx => ?_,attain (assist R n)⟩
  exact payoff X Z hx.1 (seedTight (R:=assist R n) hx) hz
lemma capEq (R : FiniteModel G I S) (n : ℕ) (h : ∀ s, R.d s ≤ R.m s * n) :
    assistedCeiling R n = ∑ s, (R.d s)^2 := by
  unfold assistedCeiling
  exact Finset.sum_congr rfl fun s _ => by rw [min_eq_left (h s),sq]
end OrbitProof
open OrbitProof
namespace OrbitProof
open Matrix
open scoped InnerProductSpace
variable {R : FiniteModel G I S}

lemma pad {k d : ℕ} (h : k ≤ d) :
    ∃ T : H (Fin k) →ₗ[ℂ] H (Fin d), ∀ x, ‖T x‖ = ‖x‖ := by
  let M : Matrix (Fin d) (Fin k) ℂ := Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0
  have e : Mᴴ * M = 1 := by
    ext i j
    have f : Fin.castLE h i = Fin.castLE h j ↔ i=j := by simp [Fin.ext_iff]
    simp [M,mul_apply,ite_mul,one_apply,f,eq_comm]
  refine ⟨toEuclideanLin M,fun x => ?_⟩
  have hh : ⟪toEuclideanLin M x,toEuclideanLin M x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right,← toEuclideanLin_conjTranspose_eq_adjoint,← app,e,ident]
  have hn := congrArg Complex.re hh
  simp at hn
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hn
  nlinarith [norm_nonneg x,norm_nonneg (toEuclideanLin M x)]

lemma smallSpan {m d : ℕ} (v : Fin d → H (Fin m)) :
    ∃ T : H (Fin m) →ₗ[ℂ] H (Fin d), ∀ x ∈ Submodule.span ℂ (Set.range v), ‖T x‖ = ‖x‖ := by
  let W := Submodule.span ℂ (Set.range v)
  have hk : Module.finrank ℂ W ≤ d :=
    (finrank_range_le_card (R:=ℂ) v).trans (Fintype.card_fin d).le
  obtain ⟨P,hp⟩ := pad hk
  let b := (stdOrthonormalBasis ℂ W).repr
  refine ⟨P.comp (b.toLinearEquiv.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap),?_⟩
  intro x hx
  change ‖P (b (W.orthogonalProjectionOnto x))‖ = ‖x‖
  rw [hp,b.norm_map,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨x,hx⟩ : W)]
  rfl

def rowV (R : FiniteModel G I S) (s : S) (i : Fin (R.d s)) : H I →ₗ[ℂ] H (Fin (R.m s)) where
  toFun x := WithLp.toLp 2 (fun a => toEuclideanLin (R.embed s)ᴴ x (i,a))
  map_add' x y := by ext a; simp
  map_smul' c x := by ext a; simp

lemma component (R : FiniteModel G I S) (s : S) (i : Fin (R.d s)) (a : Fin (R.m s)) (x : H I) :
    rowV R s i x a = toEuclideanLin (slot R s a)ᴴ x i := by
  change toEuclideanLin (R.embed s)ᴴ x (i,a) = _
  simp only [toEuclideanLin_apply,WithLp.ofLp_toLp,mulVec,dotProduct,conjTranspose_apply,slot,entries]

lemma rowAct (R : FiniteModel G I S) (s : S) (i : Fin (R.d s)) (g : G) (x : H I) :
    rowV R s i (toEuclideanLin (U R g) x) =
      ∑ j, V R s g i j • rowV R s j x := by
  ext a
  rw [component,← app,← slotDual,app]
  let L := EuclideanSpace.proj a (𝕜:=ℂ)
  change _ = L (∑ j, V R s g i j • rowV R s j x)
  rw [map_sum]
  change (V R s g *ᵥ (toEuclideanLin (slot R s a)ᴴ x).ofLp) i = _
  unfold mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change _ = _ * rowV R s j x a
  rw [component]

lemma rowStay (R : FiniteModel G I S) (x : H I) (s : S) (i : Fin (R.d s))
    (y : H I) (hy : y ∈ cyclicSpan (R:=R) x) :
    rowV R s i y ∈ Submodule.span ℂ (Set.range (fun j => rowV R s j x)) := by
  let W := Submodule.span ℂ (Set.range (fun j => rowV R s j x))
  induction hy using Submodule.span_induction with
  | mem v h =>
    obtain ⟨g,rfl⟩ := h
    change rowV R s i (toEuclideanLin (U R g) x) ∈ W
    rw [rowAct]
    exact W.sum_mem fun j _ => W.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  | zero => rw [map_zero]; exact W.zero_mem
  | add x y _ _ h k => rw [map_add]; exact W.add_mem h k
  | smul a v _ h => rw [map_smul]; exact W.smul_mem a h

lemma rowsNorm (R : FiniteModel G I S) (x : H I) :
    ‖x‖^2 = ∑ s, ∑ i, ‖rowV R s i x‖^2 := by
  have h : ⟪x,x⟫_ℂ = ∑ s, ⟪toEuclideanLin (R.embed s)ᴴ x,toEuclideanLin (R.embed s)ᴴ x⟫_ℂ := by
    conv_lhs => rhs; rw [← ident x,← R.embed_complete]
    simp only [map_sum,LinearMap.sum_apply,inner_sum,app,LinearMap.adjoint_inner_left,
      ← LinearMap.adjoint_inner_right,← toEuclideanLin_conjTranspose_eq_adjoint,conjTranspose_conjTranspose]
  have h' := congrArg Complex.re h
  simp at h'
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at h'
  rw [h']
  apply Finset.sum_congr rfl
  intro s _
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

def squeeze (R : FiniteModel G I S)
    (T : ∀ s, H (Fin (R.m s)) →ₗ[ℂ] H (Fin (R.d s))) : H I →ₗ[ℂ] H (CanonicalIndex R) where
  toFun x := WithLp.toLp 2 fun p => T p.1 (rowV R p.1 p.2.1 x) p.2.2
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp

lemma compress (R : FiniteModel G I S) (x : H I) :
    ∃ A : Matrix (CanonicalIndex R) I ℂ,
      (∀ y ∈ cyclicSpan (R:=R) x, ‖toEuclideanLin A y‖ = ‖y‖) ∧
      (∀ g y, toEuclideanLin A (toEuclideanLin (U R g) y) = canonicalAction R g (toEuclideanLin A y)) := by
  choose T ht using fun s => smallSpan (fun i => rowV R s i x)
  refine ⟨toEuclideanLin.symm (squeeze R T),?_⟩
  rw [LinearEquiv.apply_symm_apply]
  constructor
  · intro y hy
    have h : ‖squeeze R T y‖^2 = ‖y‖^2 := by
      rw [rowsNorm R y,EuclideanSpace.norm_sq_eq,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [← ht s _ (rowStay R x s i y hy),EuclideanSpace.norm_sq_eq]
      rfl
    nlinarith [norm_nonneg (squeeze R T y),norm_nonneg y]
  · intro g y
    ext ⟨s,i,b⟩
    let L := EuclideanSpace.proj b (𝕜:=ℂ)
    change L (T s (rowV R s i (toEuclideanLin (U R g) y))) =
      ∑ j, V R s g i j * L (T s (rowV R s j y))
    simp only [rowAct,map_sum,map_smul,smul_eq_mul]
def injectMat (R : FiniteModel G I S) (h : ∀ s, R.d s ≤ R.m s) :
    Matrix I (CanonicalIndex R) ℂ :=
  Matrix.of (fun k p => slot R p.1 (Fin.castLE (h p.1) p.2.2) k p.2.1)
lemma isometry (R : FiniteModel G I S) (h : ∀ s, R.d s ≤ R.m s) :
    (injectMat R h)ᴴ * injectMat R h = 1 := by
  ext ⟨s,i,a⟩ ⟨t,j,b⟩
  change ((slot R s (Fin.castLE (h s) a))ᴴ * slot R t (Fin.castLE (h t) b)) i j = _
  by_cases hs : s=t
  · subst t
    have he : Fin.castLE (h s) a = Fin.castLE (h s) b ↔ a=b := by simp [Fin.ext_iff]
    unfold slot
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
      R.embed_isometry,Matrix.one_mul,inc_pair]
    simp [ket,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,one_apply,he,eq_comm]
    split_ifs <;> simp_all
  · have e : (⟨s,i,a⟩ : CanonicalIndex R) ≠ ⟨t,j,b⟩ := by
      intro eq
      exact hs (congrArg Sigma.fst eq)
    unfold slot
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (R.embed s)ᴴ,
      R.embed_orthogonal s t hs,Matrix.zero_mul,Matrix.mul_zero,Matrix.zero_apply,one_apply,if_neg e]

lemma acts (R : FiniteModel G I S) (h : ∀ s, R.d s ≤ R.m s) (g : G) (v : H (CanonicalIndex R)) :
    rectAct (injectMat R h) (canonicalAction R g v) =
      act (U R g) (rectAct (injectMat R h) v) := by
  change toEuclideanLin (injectMat R h) (canonicalAction R g v) =
    toEuclideanLin (U R g) (toEuclideanLin (injectMat R h) v)
  rw [← app]
  ext k
  have e (s : S) (j b : Fin (R.d s)) : (U R g * injectMat R h) k ⟨s,j,b⟩ =
      ∑ i, slot R s (Fin.castLE (h s) b) k i * V R s g i j := by
    change (U R g * slot R s (Fin.castLE (h s) b)) k j = _
    rw [slotT,mul_apply]
  simp only [toEuclideanLin_apply,WithLp.ofLp_toLp,mulVec,dotProduct,Fintype.sum_sigma,Fintype.sum_prod_type,e]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun j b => (∑ i, slot R s (Fin.castLE (h s) b) k i * V R s g i j) * v ⟨s,j,b⟩)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [injectMat,of_apply,canonicalAction,WithLp.ofLp_toLp,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
set_option maxHeartbeats 1400000 in
lemma orbitMap (R : FiniteModel G I S) (n : ℕ) (hn : 0 < n) (x : H (I × Fin n)) :
    CompressesOrbit R n x := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨A,hA,hT⟩ := compress (assist R n) x
  exact ⟨A,hA,fun g y _ => hT g y⟩

set_option maxHeartbeats 1400000 in
lemma intoAssisted (R : FiniteModel G I S) (n : ℕ) (hn : 0 < n) (hs : ∀ s, R.d s ≤ R.m s * n) :
    ∃ J : Matrix (I × Fin n) (CanonicalIndex R) ℂ,
      Jᴴ * J = 1 ∧ ∀ g v,
        rectAct J (canonicalAction R g v) = act (assistedAction R n g) (rectAct J v) := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact ⟨injectMat (assist R n) hs,isometry (assist R n) hs,acts (assist R n) hs⟩
end OrbitProof
open OrbitProof

variable (R : FiniteModel G I S)

variable {R}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E G]

/-- PDF p.12, Theorem 4 and proof. Printed d_mu>=m_mu in the last sentence
is reversed: the correct condition is m_mu>=d_mu. Saturation includes actual
orbit compression into multiplicity d_mu, and an embedding of that canonical
space into any reference size that has already saturated the multiplicities. -/
theorem solution (_finite : FiniteDimensional ℝ E) (_lie : LieGroup 𝓘(ℝ, E) ∞ G)
    (R : FiniteModel G I S) (r : ℕ) (hr : 0 < r)
    (hsat : ∀ s, R.d s ≤ R.m s * r) :
    (∀ n, 0 < n → ∀ psi : EuclideanSpace ℂ (I × Fin n),
      QAlgorithms.IsState psi → CompressesOrbit R n psi) ∧
    (∃ J : Matrix (I × Fin r) (CanonicalIndex R) ℂ,
      Jᴴ * J = 1 ∧ ∀ g v,
        rectAct J (canonicalAction R g v) = QAlgorithms.act (assistedAction R r g) (rectAct J v)) ∧
    (∀ n, r ≤ n → AssistedMaximum R n (∑ s, ((R.d s) ^ 2 : ℕ))) ∧
    ((∀ s, R.d s ≤ R.m s) →
      ∀ n, 0 < n → assistedCeiling R n = ceilingLikelihood R) := by
  refine ⟨fun n hn x _ => orbitMap R n hn x,intoAssisted R r hr hsat,?_,?_⟩
  · intro n h
    have hs (s : S) := (hsat s).trans (Nat.mul_le_mul_left _ h)
    rw [← Nat.cast_sum,← capEq R n hs]
    exact assistedMax R n (hr.trans_le h)
  · intro h n hn
    have hs (s : S) : R.d s ≤ R.m s * n := (h s).trans (Nat.le_mul_of_pos_right _ hn)
    rw [capEq R n hs,ceilingLikelihood]
    exact Finset.sum_congr rfl fun s _ => by rw [min_eq_left (h s),sq]

end
