-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.qubit_asymmetry
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-12T02:32:11.054171+00:00
-- url     : https://prove2.me/submissions/b7ac6e72-f2e8-4380-af61-6f0ee620c946

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
import Theorems.hex_d5.hex_2a.Thm_CerfCloning_Isotropic_no_cloning_inequality
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
open QAlgorithms.Papers.Independent.Support21.P16 (oneMixed)
namespace UpperProof
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
abbrev BMat := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev G := Fin 2 × Fin 2

def pauli (g : G) : QMat :=
  if g.1=0 then (if g.2=0 then 1 else !![1,0;0,-1])
  else (if g.2=0 then !![0,1;1,0] else !![0,-1;1,0])
def pair (g : G) : BMat := Matrix.kronecker (pauli g) (pauli g)
def act (g : G) (A : QMat) : QMat := pauli g * A * (pauli g)ᴴ
def act2 (g : G) (A : BMat) : BMat := pair g * A * (pair g)ᴴ

theorem self_add (g : G) : g+g=0 := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem pauli_unit (g : G) : (pauli g)ᴴ * pauli g=1 ∧ pauli g * (pauli g)ᴴ=1 := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem pair_mul (g h : G) : pair g * pair h=pair (g+h) := by
  rcases g with ⟨a,b⟩
  rcases h with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    ext ⟨i,j⟩ ⟨k,l⟩ <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [pair, pauli, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      show (1:Fin 2)+1=0 by decide, Fin.reduceFinMk]

theorem act_comp (g h : G) (A : QMat) : act g (act h A)=act (g+h) A := by
  rcases g with ⟨a,b⟩
  rcases h with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [act, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, show (1:Fin 2)+1=0 by decide,
      Matrix.vecHead, Matrix.vecTail, Matrix.vecMul, dotProduct]

theorem act2_comp (g h : G) (A : BMat) : act2 g (act2 h A)=act2 (g+h) A := by
  unfold act2
  rw [← pair_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem pair_zero : pair 0=1 := by simp [pair, pauli]
theorem act_zero (A : QMat) : act 0 A=A := by simp [act, pauli]

theorem partial_act (g : G) (A : BMat) :
    traceRight (act2 g A)=act g (traceRight A) ∧ traceLeft (act2 g A)=act g (traceLeft A) := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [traceRight, traceLeft, act, act2, pair, pauli, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail] <;> ring

def twirl (T : QMat → BMat) (A : QMat) : BMat :=
  (1/4:ℂ) • ∑ g : G, act2 g (T (act g A))

theorem twirl_cov (T : QMat → BMat) (h : G) (A : QMat) :
    twirl T (act h A)=act2 h (twirl T A) := by
  unfold twirl
  simp only [act2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  change (1/4:ℂ) • (∑ g, act2 g (T (act g (act h A)))) =
    (1/4:ℂ) • (∑ g, act2 h (act2 g (T (act g A))))
  simp_rw [act_comp, act2_comp]
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight h)
  intro g
  change act2 g (T (act (g+h) A))=act2 (h+(g+h)) (T (act (g+h) A))
  rw [show h+(g+h)=g by rw [add_comm h,add_assoc,self_add,add_zero]]


theorem channel_family {I : Type*} [Fintype I] (K : I → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ)
    (hK : IsKrausFamily K) : IsChannel (krausApply K) := by
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun k => K (e.symm k), ?_, ?_⟩
  · change (∑ k, (K (e.symm k))ᴴ * K (e.symm k))=1
    rw [e.symm.sum_comp (fun j => (K j)ᴴ * K j)]
    exact hK
  intro A
  unfold krausApply
  exact (e.symm.sum_comp (fun j => K j * A * (K j)ᴴ)).symm

theorem pair_unit (g : G) : (pair g)ᴴ * pair g=1 := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> ext ⟨i,j⟩ ⟨k,l⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [pair, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem twirl_channel (T : QMat → BMat) (hT : IsChannel T) : IsChannel (twirl T) := by
  obtain ⟨m,K,hK,hTK⟩ := hT
  let L : G × Fin m → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
    fun p => (1/2:ℂ) • (pair p.1 * K p.2 * pauli p.1)
  have hn (g : G) : ∑ k, (L (g,k))ᴴ * L (g,k)=(1/4:ℂ) • (1 : QMat) := by
    have hh (k : Fin m) : (L (g,k))ᴴ * L (g,k) =
        (1/4:ℂ) • ((pauli g)ᴴ * ((K k)ᴴ * K k) * pauli g) := by
      simp only [L, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      norm_num
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (pair g)ᴴ (pair g), pair_unit, Matrix.one_mul]
    simp_rw [hh]
    rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hK,
      Matrix.mul_one, (pauli_unit g).1]
  have hL : IsKrausFamily L := by
    unfold IsKrausFamily
    rw [Fintype.sum_prod_type]
    simp_rw [hn]
    norm_num [G, Fintype.sum_prod_type, Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.ofNat_apply]
  have he : krausApply L=twirl T := by
    funext A
    unfold krausApply twirl
    rw [Fintype.sum_prod_type]
    simp_rw [hTK]
    simp only [act, act2, krausApply, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro k _
    simp only [L, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    norm_num
    simp only [Matrix.mul_assoc]
  rw [← he]
  exact channel_family L hL

def asLinear (T : QMat → BMat) (hT : IsChannel T) : QMat →ₗ[ℂ] BMat where
  toFun := T
  map_add' := by
    intro A B
    obtain ⟨m,K,hK,hTK⟩ := hT
    simp_rw [hTK]
    simp [krausApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c A
    obtain ⟨m,K,hK,hTK⟩ := hT
    simp_rw [hTK]
    simp [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

def rightLinear : BMat →ₗ[ℂ] QMat where
  toFun := traceRight
  map_add' := by intros; ext i j; simp [traceRight, Finset.sum_add_distrib]
  map_smul' := by intros; ext i j; simp [traceRight]; ring
def leftLinear : BMat →ₗ[ℂ] QMat where
  toFun := traceLeft
  map_add' := by intros; ext i j; simp [traceLeft, Finset.sum_add_distrib]
  map_smul' := by intros; ext i j; simp [traceLeft]; ring


def sample (k : Fin 4) : EuclideanSpace ℂ (Fin 2) :=
  if k=0 then ket 0 else if k=1 then ket 1 else
  WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, if k=2 then (Real.sqrt 2 : ℂ)⁻¹ else Complex.I*(Real.sqrt 2 : ℂ)⁻¹]
def density (k : Fin 4) : QMat :=
  ![!![1,0;0,0], !![0,0;0,1], !![1/2,1/2;1/2,1/2],
    !![1/2,-Complex.I/2;Complex.I/2,1/2]] k
def axis (k : Fin 4) : G := if k=0 ∨ k=1 then (0,1) else if k=2 then (1,0) else (1,1)

theorem sample_norm (k : Fin 4) : ‖sample k‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases k <;> norm_num [sample, ket, Fin.ext_iff, -Fin.val_eq_zero_iff,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.sq_sqrt,
    -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div]

theorem sample_density (k : Fin 4) : pureDensity (sample k)=density k := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹)^2=(1/2:ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sample, density, pureDensity, ket, Fin.ext_iff, -Fin.val_eq_zero_iff,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div]
  all_goals ring_nf
  all_goals simp only [hs, Complex.I_sq]
  all_goals norm_num
  all_goals ring

theorem sample_fixed (k : Fin 4) : act (axis k) (density k)=density k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [axis, density, act, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> ring

/-- A positive trace-one operator fixed by an input Pauli axis is determined by its fidelity. -/
theorem calibrate (k : Fin 4) (R : QMat) (f : ℝ) (hd : R.IsHermitian ∧ R.trace=1)
    (hc : R=act (axis k) R) (hf : pureFidelity (sample k) R=f) :
    R=depol (2*f-1) (density k) := by
  have hi0 := congrArg Complex.im (congrFun (congrFun hd.1.eq 0) 0)
  have hi1 := congrArg Complex.im (congrFun (congrFun hd.1.eq 1) 1)
  have hr01 := congrArg Complex.re (congrFun (congrFun hd.1.eq 0) 1)
  have hi01 := congrArg Complex.im (congrFun (congrFun hd.1.eq 0) 1)
  have ht := congrArg Complex.re hd.2
  have hc0 := congrArg Complex.re (congrFun (congrFun hc 0) 0)
  have hc1r := congrArg Complex.re (congrFun (congrFun hc 0) 1)
  have hc1i := congrArg Complex.im (congrFun (congrFun hc 0) 1)
  unfold pureFidelity effectProb at hf
  rw [sample_density] at hf
  fin_cases k <;>
    simp [Matrix.conjTranspose_apply, Matrix.trace, Fin.sum_univ_two, Complex.mul_re,
      act, axis, pauli, density, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.ext_iff, -Fin.val_eq_zero_iff] at hi0 hi1 hr01 hi01 ht hc0 hc1r hc1i hf <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [depol, density, QAlgorithms.Papers.Independent.Support21.P16.oneMixed,
      Matrix.trace, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> linarith

def depolLinear (eta : ℝ) : QMat →ₗ[ℂ] QMat where
  toFun := depol eta
  map_add' := by intros; ext i j; simp [depol, Matrix.trace_add, mul_add, add_smul, smul_add]; ring
  map_smul' := by intros; ext i j; simp [depol, Matrix.trace_smul, smul_smul]; ring

theorem span_density (M N : QMat →ₗ[ℂ] QMat) (h : ∀ k, M (density k)=N (density k)) : M=N := by
  ext A
  let b := A 0 1+A 1 0
  let c := Complex.I*(A 0 1-A 1 0)
  have he : A=(A 0 0-(b+c)/2) • density 0 + (A 1 1-(b+c)/2) • density 1 + b • density 2 + c • density 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [density, b, c] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [he]
  simp only [map_add, map_smul, h]

theorem isotropy (M : QMat →ₗ[ℂ] QMat) (f : ℝ)
    (hc : ∀ g A, M (act g A)=act g (M A))
    (hd : ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖=1 → (M (pureDensity psi)).IsHermitian ∧ (M (pureDensity psi)).trace=1)
    (hf : ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖=1 → pureFidelity psi (M (pureDensity psi))=f) :
    ∀ A, M A=depol (2*f-1) A := by
  have he : M=depolLinear (2*f-1) := by
    apply span_density
    intro k
    have hh : M (density k)=act (axis k) (M (density k)) := by
      simpa only [sample_fixed] using hc (axis k) (density k)
    have hk : (M (density k)).IsHermitian ∧ (M (density k)).trace=1 := by simpa only [sample_density] using hd (sample k) (sample_norm k)
    have hfk : pureFidelity (sample k) (M (density k))=f := by simpa only [sample_density] using hf (sample k) (sample_norm k)
    exact calibrate k _ f hk hh hfk
  intro A
  exact congrArg (fun L : QMat →ₗ[ℂ] QMat => L A) he

/-- A normalized qubit's two probabilities sum to one in complex coordinates. -/
theorem qubit_normalization (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    psi 0 * conj (psi 0) + psi 1 * conj (psi 1) = 1 := by
  have hn : ‖psi 0‖ ^ 2 + ‖psi 1‖ ^ 2 = 1 := by
    have hn := congrArg (fun r : ℝ => r^2) hpsi
    change ‖psi‖ ^ 2 = (1:ℝ)^2 at hn
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa only [one_pow] using hn
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  rfl




/-- Finite normalized Kraus maps preserve density operators. -/
theorem channel_density (T : QMat → BMat) (hT : IsChannel T)
    (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    IsDensityMatrix (T (pureDensity psi)) := by
  obtain ⟨m, K, hK, hTK⟩ := hT
  have hp : (pureDensity psi).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star (psi : Fin 2 → ℂ)
  have ht : (pureDensity psi).trace = 1 := by
    simpa [Matrix.trace, pureDensity, Fin.sum_univ_two] using qubit_normalization psi hpsi
  rw [hTK]
  refine ⟨?_, ?_⟩
  · exact Matrix.posSemidef_sum _ (fun j _ => hp.mul_mul_conjTranspose_same (K j))
  change (∑ j, K j * pureDensity psi * (K j)ᴴ).trace = 1
  rw [Matrix.trace_sum]
  calc
    _ = ∑ j, ((K j)ᴴ * K j * pureDensity psi).trace := by
      apply Finset.sum_congr rfl
      intro j _
      exact Matrix.trace_mul_cycle (K j) (pureDensity psi) (K j)ᴴ
    _ = 1 := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, hK, Matrix.one_mul, ht]



def vec (g : G) (psi : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ((pauli g).mulVec psi)

theorem vec_norm (g : G) (psi : EuclideanSpace ℂ (Fin 2)) : ‖vec g psi‖=‖psi‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [vec, pauli, dotProduct, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> ring

theorem vec_density (g : G) (psi : EuclideanSpace ℂ (Fin 2)) :
    pureDensity (vec g psi)=act g (pureDensity psi) := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vec, act, pauli, pureDensity, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

theorem trace_act (g : G) (A B : QMat) : (A * act g B).trace=(act g A * B).trace := by
  rcases g with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [act, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

theorem partial_good (R : BMat) (hR : IsDensityMatrix R) :
    ((traceRight R).IsHermitian ∧ (traceRight R).trace=1) ∧
    ((traceLeft R).IsHermitian ∧ (traceLeft R).trace=1) := by
  have hright : traceRight Rᴴ=(traceRight R)ᴴ := by
    ext i j
    simp [traceRight, Matrix.conjTranspose_apply]
  have hleft : traceLeft Rᴴ=(traceLeft R)ᴴ := by
    ext i j
    simp [traceLeft, Matrix.conjTranspose_apply]
  have hr : (traceRight R).IsHermitian := by
    change (traceRight R)ᴴ=traceRight R
    rw [← hright, hR.1.isHermitian.eq]
  have hl : (traceLeft R).IsHermitian := by
    change (traceLeft R)ᴴ=traceLeft R
    rw [← hleft, hR.1.isHermitian.eq]
  refine ⟨⟨hr, ?_⟩, ⟨hl, ?_⟩⟩
  · simpa [Matrix.trace, traceRight, Fintype.sum_prod_type] using hR.2
  · rw [← hR.2]
    simp [Matrix.trace, traceLeft, Matrix.diag, Fintype.sum_prod_type]
    ring

theorem averaged_fidelity (P : BMat →ₗ[ℂ] QMat)
    (hP : ∀ g R, P (act2 g R)=act g (P R)) (T : QMat → BMat) (f : ℝ)
    (hf : ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖=1 → pureFidelity psi (P (T (pureDensity psi)))=f)
    (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖=1) :
    pureFidelity psi (P (twirl T (pureDensity psi)))=f := by
  have he : P (twirl T (pureDensity psi))=
      (1/4:ℂ) • ∑ g, act g (P (T (act g (pureDensity psi)))) := by
    unfold twirl
    rw [map_smul, map_sum]
    simp_rw [hP]
  have hk (g : G) : effectProb (act g (pureDensity psi)) (P (T (act g (pureDensity psi))))=f := by
    rw [← vec_density]
    exact hf (vec g psi) (by rw [vec_norm,hpsi])
  unfold pureFidelity
  rw [he]
  calc
    _ = (1/4:ℝ) * ∑ g, effectProb (act g (pureDensity psi)) (P (T (act g (pureDensity psi)))) := by
      simp [effectProb, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
        trace_act, Complex.mul_re, Complex.re_sum]
    _ = f := by simp_rw [hk]; norm_num [G, Fintype.sum_prod_type, Fin.sum_univ_two]; ring


theorem twirled_marginals (T : QMat → BMat) (fA fB : ℝ) (hT : IsChannel T)
    (hf : ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖=1 →
      pureFidelity psi (traceRight (T (pureDensity psi)))=fA ∧
      pureFidelity psi (traceLeft (T (pureDensity psi)))=fB) :
    (∀ A, traceRight (twirl T A)=depol (2*fA-1) A) ∧
    (∀ A, traceLeft (twirl T A)=depol (2*fB-1) A) := by
  have ht := twirl_channel T hT
  let MA := rightLinear.comp (asLinear (twirl T) ht)
  let MB := leftLinear.comp (asLinear (twirl T) ht)
  constructor
  · apply isotropy MA fA
    · intro g A
      change traceRight (twirl T (act g A))=act g (traceRight (twirl T A))
      rw [twirl_cov, (partial_act g (twirl T A)).1]
    · intro psi hpsi
      exact (partial_good _ (channel_density (twirl T) ht psi hpsi)).1
    · exact averaged_fidelity rightLinear (fun g R => (partial_act g R).1)
        T fA (fun psi hpsi => (hf psi hpsi).1)
  · apply isotropy MB fB
    · intro g A
      change traceLeft (twirl T (act g A))=act g (traceLeft (twirl T A))
      rw [twirl_cov, (partial_act g (twirl T A)).2]
    · intro psi hpsi
      exact (partial_good _ (channel_density (twirl T) ht psi hpsi)).2
    · exact averaged_fidelity leftLinear (fun g R => (partial_act g R).2)
        T fB (fun psi hpsi => (hf psi hpsi).2)

theorem depol_translate (f : ℝ) (A : QMat) :
    depol (2*f-1) A=QuditFidelity.depolarizingMap 2 (by decide) (2*(1-f)) A := by
  ext i j
  simp [depol, oneMixed, QuditFidelity.depolarizingMap, Matrix.add_apply, Matrix.smul_apply]
  ring

theorem errors_nonnegative (T : QMat → BMat) (fA fB : ℝ) (hT : IsChannel T)
    (ha : ∀ A, traceRight (T A)=depol (2*fA-1) A)
    (hb : ∀ A, traceLeft (T A)=depol (2*fB-1) A) : 0 ≤ 1-fA ∧ 0 ≤ 1-fB := by
  have hd := channel_density T hT (sample 0) (sample_norm 0)
  have h00 := (Complex.nonneg_iff.mp (hd.1.diag_nonneg (i := (0,0)))).1
  have h01 := (Complex.nonneg_iff.mp (hd.1.diag_nonneg (i := (0,1)))).1
  have h10 := (Complex.nonneg_iff.mp (hd.1.diag_nonneg (i := (1,0)))).1
  have h11 := (Complex.nonneg_iff.mp (hd.1.diag_nonneg (i := (1,1)))).1
  have hea := congrArg Complex.re (congrFun (congrFun (ha (pureDensity (sample 0))) 1) 1)
  have heb := congrArg Complex.re (congrFun (congrFun (hb (pureDensity (sample 0))) 1) 1)
  simp only [sample_density] at hea heb
  simp [traceRight, density, depol, oneMixed, Matrix.trace, Fin.sum_univ_two] at hea
  simp [traceLeft, density, depol, oneMixed, Matrix.trace, Fin.sum_univ_two] at heb
  simp [sample_density, density] at h00 h01 h10 h11
  norm_num at hea heb
  constructor <;> linarith

theorem upper (T : QMat → BMat) (fA fB : ℝ) (hT : IsChannel T)
    (hf : ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖=1 →
      pureFidelity psi (traceRight (T (pureDensity psi)))=fA ∧
      pureFidelity psi (traceLeft (T (pureDensity psi)))=fB) : QubitTradeoff fA fB := by
  obtain ⟨ha,hb⟩ := twirled_marginals T fA fB hT hf
  have ht := twirl_channel T hT
  have hi : CerfCloning.Isotropic.IsIsotropicCloner 2 (twirl T) (2*(1-fA)) (2*(1-fB)) := by
    refine ⟨ht, ?_, ?_⟩
    · intro A
      change traceRight (twirl T A)=_
      rw [ha, depol_translate]
    · intro A
      change traceLeft (twirl T A)=_
      rw [hb, depol_translate]
  have hh := (CerfCloning.Isotropic.no_cloning_inequality 2 (by decide)).1
    (twirl T) (2*(1-fA)) (2*(1-fB)) hi
  obtain ⟨hna,hnb⟩ := errors_nonnegative (twirl T) fA fB ht ha hb
  have hs : Real.sqrt (2*(1-fA))*Real.sqrt (2*(1-fB)) =
      2*Real.sqrt ((1-fA)*(1-fB)) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 2*(1-fA)*(2*(1-fB))=4*((1-fA)*(1-fB)) by ring]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  norm_num only [Nat.cast_ofNat, div_self (by norm_num : (2:ℝ)≠0), one_mul] at hh
  rw [hs] at hh
  unfold QubitTradeoff
  linarith

end UpperProof
end QAlgorithms.Papers.Independent.Extend50.P40

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
open QAlgorithms.Papers.Independent.Support21.P16 (oneMixed)
namespace AsymProof

theorem half_sq : ((Real.sqrt 2 : ℂ)⁻¹)^2 = (1/2 : ℂ) := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The four controlled gates form a permutation of the eight computational states. -/
theorem processor_isometry : (distributor 2)ᴴ * distributor 2 = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    norm_num [distributor, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> decide

/-- Both programs are propagated by the same fixed processor. -/
theorem processor_output (a b : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) :
    distributorOutput a b psi = asymmetricOutput a b psi := by
  ext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [distributorOutput, asymmetricOutput, distributor, program, tensorVec,
      QAlgorithms.Papers.Independent.Information100.P22.bell, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff, -Fin.val_eq_zero_iff,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;> ring
/-- A normalized qubit's two probabilities sum to one in complex coordinates. -/
theorem qubit_normalization (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    psi 0 * conj (psi 0) + psi 1 * conj (psi 1) = 1 := by
  have hn : ‖psi 0‖ ^ 2 + ‖psi 1‖ ^ 2 = 1 := by
    have hn := congrArg (fun r : ℝ => r^2) hpsi
    change ‖psi‖ ^ 2 = (1:ℝ)^2 at hn
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa only [one_pow] using hn
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  rfl


theorem program_norm (a b : ℝ) (hab : a^2+b^2+a*b=1) : ‖program 2 a b‖ = 1 := by
  have hi : inner ℂ (program 2 a b) (program 2 a b) = ((a^2+b^2+a*b : ℝ) : ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    simp [program, QAlgorithms.Papers.Independent.Information100.P22.bell,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div]
    ring_nf
    rw [half_sq]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    ‖program 2 a b‖^2 = (inner ℂ (program 2 a b) (program 2 a b)).re := norm_sq_eq_re_inner (𝕜:=ℂ) _
    _ = 1^2 := by rw [hi, hab]; norm_num

theorem tensor_norm (psi : EuclideanSpace ℂ (Fin 2)) (chi : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ‖tensorVec psi chi‖ = ‖psi‖ * ‖chi‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp [tensorVec, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    mul_pow]
  ring

theorem processor_norm (a b : ℝ) (hab : a^2+b^2+a*b=1)
    (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖=1) : ‖distributorOutput a b psi‖ = 1 := by
  have hi : inner ℂ (distributorOutput a b psi) (distributorOutput a b psi) =
      inner ℂ (tensorVec psi (program 2 a b)) (tensorVec psi (program 2 a b)) := by
    simp only [distributorOutput, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      processor_isometry, Matrix.vecMul_one, dotProduct_comm]
  have hn : ‖distributorOutput a b psi‖ = ‖tensorVec psi (program 2 a b)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜:=ℂ), norm_sq_eq_re_inner (𝕜:=ℂ), hi]
  rw [hn, tensor_norm, hpsi, program_norm a b hab, one_mul]

theorem marginalA_formula (a b : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) :
    cloneMarginalA (asymmetricOutput a b psi) =
      (((a^2+a*b : ℝ) : ℂ)) • pureDensity psi +
      (((b^2 : ℝ) : ℂ) * (pureDensity psi).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cloneMarginalA, traceRight, pureDensity, asymmetricOutput,
      QAlgorithms.Papers.Independent.Information100.P22.bell, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.trace, -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> rw [half_sq] <;> ring

theorem marginalB_formula (a b : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) :
    cloneMarginalB (asymmetricOutput a b psi) =
      (((b^2+a*b : ℝ) : ℂ)) • pureDensity psi +
      (((a^2 : ℝ) : ℂ) * (pureDensity psi).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cloneMarginalB, traceRight, traceLeft, pureDensity, asymmetricOutput,
      QAlgorithms.Papers.Independent.Information100.P22.bell,
      Fin.sum_univ_two, Matrix.trace, -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> rw [half_sq] <;> ring

theorem marginals (a b : ℝ) (hab : a^2+b^2+a*b=1) (psi : EuclideanSpace ℂ (Fin 2)) :
    cloneMarginalA (distributorOutput a b psi) = depol (1-b^2) (pureDensity psi) ∧
    cloneMarginalB (distributorOutput a b psi) = depol (1-a^2) (pureDensity psi) := by
  have ha : a^2+a*b=1-b^2 := by linarith
  have hb : b^2+a*b=1-a^2 := by linarith
  rw [processor_output, marginalA_formula, marginalB_formula, ha, hb]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [depol, oneMixed, Matrix.trace, pureDensity, Fin.sum_univ_two] <;> ring

theorem fidelity (eta : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖=1) :
    pureFidelity psi (depol eta (pureDensity psi)) = (1+eta)/2 := by
  have hn := qubit_normalization psi hpsi
  unfold pureFidelity effectProb
  have he : (pureDensity psi * depol eta (pureDensity psi)).trace = (((1+eta)/2 : ℝ) : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pureDensity, depol, oneMixed]
    linear_combination ((1+(eta:ℂ))/2 * (psi 0 * conj (psi 0)+psi 1*conj (psi 1)+1)) * hn
  rw [he]
  simp

theorem saturation (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a^2+b^2+a*b=1) :
    Real.sqrt ((b^2/2)*(a^2/2)) = 1/2-b^2/2-a^2/2 := by
  rw [show (b^2/2)*(a^2/2)=(a*b/2)^2 by ring, Real.sqrt_sq (by positivity)]
  linarith

theorem attainment (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (hab : a^2+b^2+a*b=1) :
    (distributor 2)ᴴ * distributor 2 = 1 ∧
    ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖=1 →
      distributorOutput a b psi = asymmetricOutput a b psi ∧ ‖distributorOutput a b psi‖=1 ∧
      cloneMarginalA (distributorOutput a b psi) = depol (1-b^2) (pureDensity psi) ∧
      cloneMarginalB (distributorOutput a b psi) = depol (1-a^2) (pureDensity psi) ∧
      pureFidelity psi (cloneMarginalA (distributorOutput a b psi)) = 1-b^2/2 ∧
      pureFidelity psi (cloneMarginalB (distributorOutput a b psi)) = 1-a^2/2 ∧
      Real.sqrt ((b^2/2)*(a^2/2)) = 1/2-b^2/2-a^2/2 := by
  refine ⟨processor_isometry, ?_⟩
  intro psi hpsi
  refine ⟨processor_output a b psi, processor_norm a b hab psi hpsi,
    (marginals a b hab psi).1, (marginals a b hab psi).2, ?_, ?_, saturation a b ha hb hab⟩
  · rw [(marginals a b hab psi).1, fidelity _ psi hpsi]
    ring
  · rw [(marginals a b hab psi).2, fidelity _ psi hpsi]
    ring

end AsymProof
end QAlgorithms.Papers.Independent.Extend50.P40

noncomputable section

open QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms

open scoped Matrix ComplexOrder ComplexConjugate BigOperators Topology

open MeasureTheory Filter

open scoped Matrix.Norms.Frobenius

open QAlgorithms.Papers.Independent.Dependency50.P12 (sigma)

open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)

attribute [local instance] Classical.propDecidable Classical.decEq

open QAlgorithms.Papers.Independent.Support21.P16
  (CloneMap IsBoseInputChannel coherentTensor tensorWithIdentity canonicalCloner
   HasBoseOutput HasBlackCowCoefficient canonicalCoefficient oneMixed)

open QAlgorithms.Papers.Independent.Renew46.P45
  (TensorMat boseProjector siteObservable)

open QAlgorithms.Papers.Independent.Information100.P58 (Word)

/-- II.C, PDF pp.10–11 Eqs.(23)–(28): all qubit competitors obey the bound;
nonnegative normalized programs attain it, including identity/swap and symmetric points. -/
theorem solution :
    (∀ (T : Superop (Fin 2) (Fin 2 × Fin 2)) (fA fB : ℝ), IsChannel T →
      (∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 →
        pureFidelity psi (traceRight (T (pureDensity psi))) = fA ∧
        pureFidelity psi (traceLeft (T (pureDensity psi))) = fB) → QubitTradeoff fA fB) ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 + b ^ 2 + a * b = 1 →
      (distributor 2)ᴴ * distributor 2 = 1 ∧
      ∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 →
        distributorOutput a b psi = asymmetricOutput a b psi ∧ ‖distributorOutput a b psi‖ = 1 ∧
        cloneMarginalA (distributorOutput a b psi) = depol (1 - b ^ 2) (pureDensity psi) ∧
        cloneMarginalB (distributorOutput a b psi) = depol (1 - a ^ 2) (pureDensity psi) ∧
        pureFidelity psi (cloneMarginalA (distributorOutput a b psi)) = 1 - b ^ 2 / 2 ∧
        pureFidelity psi (cloneMarginalB (distributorOutput a b psi)) = 1 - a ^ 2 / 2 ∧
        Real.sqrt ((b ^ 2 / 2) * (a ^ 2 / 2)) = 1 / 2 - b ^ 2 / 2 - a ^ 2 / 2) := by
  exact ⟨UpperProof.upper, AsymProof.attainment⟩



end

