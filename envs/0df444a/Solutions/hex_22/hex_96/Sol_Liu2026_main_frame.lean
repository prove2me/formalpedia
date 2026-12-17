-- Prove2me | solution 1 for Liu2026.main_frame
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T15:36:37.297474+00:00
-- url     : https://prove2.me/submissions/2c40cd05-0b85-4077-b180-92d61fd9aacc

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

noncomputable section
open Matrix Liu2026
namespace Compression
variable {n m : ℕ}
abbrev FrameSpace (n : ℕ) := Matrix (Fin n) (Fin 2) ℂ
theorem bounded_entry (Q : FrameSpace n) (hQ : IsFrame Q) (i : Fin n) (j : Fin 2) :
    ‖Q i j‖ ≤ 1 := by
  have e := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (X j j).re) hQ
  have f : ∑ k, ‖Q k j‖ ^ 2 = 1 := by
    simpa [Matrix.mul_apply,Complex.re_sum,Complex.sq_norm,Complex.normSq_apply,
      Complex.mul_re] using e
  have h : ‖Q i j‖^2 ≤ 1 := by
    rw [← f]
    exact Finset.single_le_sum (f:=fun k => ‖Q k j‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith
theorem compact (n : ℕ) : IsCompact {Q : FrameSpace n | IsFrame Q} := by
  have f : Continuous (fun Q : FrameSpace n => Qᴴ * Q) :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_id
  have h : IsClosed {Q : FrameSpace n | IsFrame Q} := isClosed_eq f continuous_const
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset h ?_
  intro Q hQ i j
  simpa [Metric.mem_closedBall] using bounded_entry Q hQ i j
theorem minimum (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (hn : 2 ≤ n) :
    ∃ Q : FrameSpace n, IsFrame Q ∧ ∀ R, IsFrame R → loss A Q ≤ loss A R := by
  let v := Fin.castLE hn
  let Q : FrameSpace n := Matrix.of fun i j => if i = v j then 1 else 0
  have hQ : IsFrame Q := by
    unfold IsFrame
    ext i j
    simp [Q,Matrix.mul_apply,Matrix.one_apply,v,eq_comm]
  have c : Continuous (loss A) := by
    unfold loss nsq tl
    apply continuous_finsetSum
    intro j _
    have hf : Continuous (fun Q : FrameSpace n => Qᴴ * A j * Q) :=
      (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id
    have hg : Continuous (fun Q : FrameSpace n => tl (Qᴴ * A j * Q)) :=
      hf.sub ((hf.matrix_trace.div_const 2).smul continuous_const)
    exact Complex.continuous_re.comp (hg.matrix_conjTranspose.matrix_mul hg).matrix_trace
  obtain ⟨P,hP,h⟩ := (compact n).exists_isMinOn ⟨Q,hQ⟩ c.continuousOn
  exact ⟨P,hP,fun _ hr => h hr⟩
end Compression
end

open Matrix Liu2026
namespace Compression
noncomputable section
variable {n m : ℕ}
abbrev TestSpace (m : ℕ) := Matrix (Fin 2) (Fin 2) ℂ × ((Fin m × Fin 4) → ℝ)
def tests (Q : FrameSpace n) (B : Fin m → FrameSpace n) : FrameSpace n →ₗ[ℝ] TestSpace m :=
  { toFun := fun W => (Qᴴ * W, fun a => ip (B a.1 * U4 a.2) W)
    map_add' := by
      intro X Y
      simp [ip,Matrix.mul_add,Pi.add_def]
    map_smul' := by
      intro c X
      simp [ip,Matrix.mul_smul,Pi.smul_def] }
theorem tangent (Q : FrameSpace n) (B : Fin m → FrameSpace n) (hn : m+2 ≤ n)
    (defect : n = m+2 → ∃ a : Fin m × Fin 4 → ℝ, a ≠ 0 ∧
      ∀ W : FrameSpace n, Qᴴ * W = 0 →
        ∑ i, a i * ip (B i.1 * U4 i.2) W = 0) :
    ∃ W : FrameSpace n, W ≠ 0 ∧ Qᴴ * W = 0 ∧
      ∀ j u, ip (B j * U4 u) W = 0 := by
  let T := tests Q B
  have hd : Module.finrank ℝ (FrameSpace n) = n*2*2 := by
    simp [FrameSpace,Module.finrank_matrix,Complex.finrank_real_complex]
  have he : Module.finrank ℝ (TestSpace m) = 2*2*2 + m*4 := by
    simp [TestSpace,Module.finrank_prod,Module.finrank_matrix,Module.finrank_pi,
      Complex.finrank_real_complex]
  have h : ¬ Function.Injective T := by
    intro hinj
    have hle := Submodule.finrank_le (LinearMap.range T)
    rw [LinearMap.finrank_range_of_inj hinj] at hle
    obtain ⟨a,ha,f⟩ := defect (by omega)
    have hs : Function.Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hinj
    obtain ⟨W,hw⟩ := hs (0,a)
    have hw₁ : Qᴴ * W = 0 := congrArg Prod.fst hw
    have hw₂ : (fun i : Fin m × Fin 4 => ip (B i.1 * U4 i.2) W) = a := congrArg Prod.snd hw
    have s := f W hw₁
    simp_rw [show ∀ i, ip (B i.1 * U4 i.2) W = a i from fun i => congrFun hw₂ i,← sq] at s
    apply ha
    ext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (a j))).mp s i (Finset.mem_univ _))
  rw [← LinearMap.ker_eq_bot] at h
  obtain ⟨W,hW,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have e : T W = 0 := hW
  exact ⟨W,hz,congrArg Prod.fst e,fun j u => congrFun (congrArg Prod.snd e) (j,u)⟩
end
end Compression

open Matrix Liu2026
namespace Compression
noncomputable section
set_option maxHeartbeats 1800000
variable {n m : ℕ}
lemma cancel (X : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ u, ((U4 u)ᴴ * (-Complex.I • X)).trace.re = 0) (u : Fin 4) :
    tl ((X * U4 u)ᴴ + X * U4 u) = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  clear h
  simp [U4,σ1,σ2,σ3,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,
    Complex.mul_re,Complex.mul_im] at h0 h1 h2 h3
  ext i j
  apply Complex.ext
  all_goals
    fin_cases u <;> fin_cases i <;> fin_cases j <;>
      simp [U4,σ1,σ2,σ3,tl,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,
        Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;>
      linarith
theorem directions (Q : FrameSpace n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (hn : m+2 ≤ n)
    (defect : n = m+2 → ∃ a : Fin m × Fin 4 → ℝ, a ≠ 0 ∧
      ∀ W : FrameSpace n, Qᴴ * W = 0 →
        ∑ i, a i * ip ((Complex.I • (A i.1 * Q)) * U4 i.2) W = 0) :
    ∃ W : FrameSpace n, W ≠ 0 ∧ Qᴴ * W = 0 ∧
      ∀ j u, tl ((W * U4 u)ᴴ * A j * Q + Qᴴ * A j * (W * U4 u)) = 0 := by
  obtain ⟨W,hw,hq,h⟩ := tangent Q (fun j => Complex.I • (A j * Q)) hn defect
  refine ⟨W,hw,hq,fun j u => ?_⟩
  have e (t) : ((U4 t)ᴴ * (-Complex.I • (Qᴴ * A j * W))).trace.re = 0 := by
    simpa [ip,Matrix.conjTranspose_smul,Matrix.mul_assoc,(hA j).eq] using h j t
  simpa [Matrix.mul_assoc,(hA j).eq] using cancel (Qᴴ * A j * W) e u
end
end Compression

open Matrix Liu2026
namespace Compression
noncomputable section
variable {n m : ℕ}
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def coeff (K : M) : Fin 4 → ℝ := ![0,-(K 0 1).re,(K 0 1).im,-(K 0 0).re]
lemma expansion (K : M) (h : K.IsHermitian) (ht : K.trace = 0) :
    K = ∑ u, coeff K u • (Complex.I • U4 u) := by
  have d : star (K 0 0) = K 0 0 := h.apply 0 0
  have o : star (K 0 1) = K 1 0 := h.apply 1 0
  have z := congrArg Complex.im d
  simp at z
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at ht
  have er := congrArg Complex.re ht
  have ei := congrArg Complex.im ht
  simp at er ei
  ext i j
  apply Complex.ext
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ,U4,coeff,σ1,σ2,σ3,← o,Complex.mul_re,Complex.mul_im] <;> linarith
lemma factor (Y W : FrameSpace n) (K : M) (h : K.IsHermitian) (ht : K.trace = 0) :
    ip (Y * K) W = ∑ u, coeff K u * ip ((Complex.I • Y) * U4 u) W := by
  have e : Y * K = ∑ u, coeff K u • ((Complex.I • Y) * U4 u) := by
    conv => lhs; rw [expansion K h ht,Matrix.mul_sum]
    simp [Matrix.mul_smul,Matrix.smul_mul]
  rw [e]
  simp [ip,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
theorem dependence (Q : FrameSpace n) (Y : Fin m → FrameSpace n) (K : Fin m → M)
    (h : ∀ j, (K j).IsHermitian) (ht : ∀ j, (K j).trace = 0)
    (hnz : ∃ j, K j ≠ 0)
    (hs : ∀ W : FrameSpace n, Qᴴ * W = 0 → ∑ j, ip (Y j * K j) W = 0) :
    ∃ a : Fin m × Fin 4 → ℝ, a ≠ 0 ∧
      ∀ W : FrameSpace n, Qᴴ * W = 0 →
        ∑ i, a i * ip ((Complex.I • Y i.1) * U4 i.2) W = 0 := by
  refine ⟨fun p => coeff (K p.1) p.2,?_,?_⟩
  · intro e
    obtain ⟨j,hj⟩ := hnz
    have g (u) : coeff (K j) u = 0 := congrFun e (j,u)
    apply hj
    exact (expansion _ (h j) (ht j)).trans (by simp [g])
  · intro W hw
    rw [Fintype.sum_prod_type,← hs W hw]
    exact Finset.sum_congr rfl fun j _ => (factor (Y j) W (K j) (h j) (ht j)).symm
end
end Compression

open Matrix Liu2026
namespace Compression
noncomputable section
variable {n m : ℕ}
/-- A non-code satisfying the first-order equations admits four variations
with vanishing traceless first-order compressions, even at equality n = m + 2. -/
theorem flat_directions (Q : FrameSpace n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (hn : m+2 ≤ n)
    (bad : ¬ ∀ j, ScalarOn Q (A j))
    (hs : ∀ W : FrameSpace n, Qᴴ * W = 0 →
      ∑ j, ip (A j * Q * tl (Qᴴ * A j * Q)) W = 0) :
    ∃ W : FrameSpace n, W ≠ 0 ∧ Qᴴ * W = 0 ∧
      ∀ j u, tl ((W * U4 u)ᴴ * A j * Q + Qᴴ * A j * (W * U4 u)) = 0 := by
  let X := fun j => Qᴴ * A j * Q
  have hh (j) : (X j).IsHermitian := by
    simp [X,Matrix.IsHermitian,(hA j).eq,Matrix.mul_assoc]
  have tr (j) : star ((X j).trace / 2) = (X j).trace / 2 := by
    rw [star_div₀,star_ofNat,← Matrix.trace_conjTranspose,(hh j).eq]
  apply directions Q A hA hn
  intro _
  refine dependence Q (fun j => A j * Q) (fun j => tl (X j)) ?_ ?_ ?_ hs
  · intro j
    rw [Matrix.IsHermitian,tl,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one,(hh j).eq,tr]
  · intro j
    simp [tl,Matrix.trace_smul]
  · by_contra! h
    apply bad
    intro j
    have e := sub_eq_zero.mp (show X j - ((X j).trace / 2) • (1 : M) = 0 from h j)
    have z := congrArg Complex.im (tr j)
    let c := (X j).trace / 2
    change (star c).im = c.im at z
    simp at z
    refine ⟨c.re,e.trans ?_⟩
    have hc : c = (c.re:ℂ) := by apply Complex.ext <;> simp <;> linarith
    exact congrArg (fun t : ℂ => t • (1 : M)) hc
end
end Compression

open Matrix Liu2026
namespace Compression
noncomputable section
variable {n m : ℕ}
lemma twirl (K : M) (ht : K.trace = 0) :
    ∑ u, U4 u * K * (U4 u)ᴴ = 0 := by
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at ht
  have h : K 1 1 = -K 0 0 := by rw [← add_eq_zero_iff_neg_eq.mp ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply,Fin.sum_univ_succ,U4,σ1,σ2,σ3,Matrix.mul_apply,Fin.sum_univ_two,h] <;>
    ring_nf <;> try simp [Complex.I_sq] <;> ring
lemma sum_zero (K X : M) (ht : K.trace = 0) :
    ∑ u, (K * (U4 u)ᴴ * X * U4 u).trace.re = 0 := by
  have e (u) : (K * (U4 u)ᴴ * X * U4 u).trace =
      (U4 u * K * (U4 u)ᴴ * X).trace := by
    rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
  simp_rw [e]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,twirl K ht]
  simp
lemma nsq_pos (W : FrameSpace n) (h : W ≠ 0) : 0 < nsq W := by
  have e : nsq W = ∑ j, ∑ i, ‖W i j‖^2 := by
    simp [nsq,Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum,Complex.sq_norm,
      Complex.normSq_apply,Complex.mul_re]
  rw [e]
  have g : ∃ i j, W i j ≠ 0 := by
    by_contra! hf
    exact h (by ext; simp [hf])
  obtain ⟨i,j,hij⟩ := g
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hij)⟩⟩
theorem obstruction (Q : FrameSpace n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (hn : m+2 ≤ n)
    (bad : ¬ ∀ j, ScalarOn Q (A j)) (hp : 0 < loss A Q)
    (hs : ∀ W : FrameSpace n, Qᴴ * W = 0 →
      ∑ j, ip (A j * Q * tl (Qᴴ * A j * Q)) W = 0) :
    ∃ W : FrameSpace n, W ≠ 0 ∧ Qᴴ * W = 0 ∧
      (∀ j u, tl ((W * U4 u)ᴴ * A j * Q + Qᴴ * A j * (W * U4 u)) = 0) ∧
      ∀ X : Fin m → M, ∃ u, 2 * (∑ j, (tl (Qᴴ * A j * Q) * (U4 u)ᴴ * X j * U4 u).trace.re) <
        nsq W * loss A Q := by
  obtain ⟨W,hW,hQ,h⟩ := flat_directions Q A hA hn bad hs
  refine ⟨W,hW,hQ,h,?_⟩
  intro X
  by_contra! he
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun u _ => he u)
  have t (j) : (tl (Qᴴ * A j * Q)).trace = 0 := by simp [tl,Matrix.trace_smul]
  conv_rhs at g => rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [fun j => sum_zero _ (X j) (t j)] at g
  simp at g
  have : 0 < nsq W * loss A Q := mul_pos (nsq_pos W hW) hp
  linarith
end
end Compression

noncomputable section
open Matrix Liu2026 Filter Topology
namespace Compression
variable {n m : ℕ}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
lemma cayley (Q Y : FrameSpace n) (hq : IsFrame Q) (hy : Qᴴ * Y = 0) :
    ∃ S : ℝ → FrameSpace n, ContinuousAt S 0 ∧
      S 0 = (-1/2:ℝ) • (Q * (Yᴴ * Y)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, IsFrame (Q + t • (Y + t • S t)) := by
  let K := Y * Qᴴ - Q * Yᴴ
  have hk : Kᴴ = -K := by simp [K,Matrix.conjTranspose_sub]
  have hy' : Yᴴ * Q = 0 := by simpa using congrArg Matrix.conjTranspose hy
  have kq : K * Q = Y := by
    simp [K,Matrix.sub_mul,Matrix.mul_assoc,hy',show Qᴴ * Q = 1 from hq]
  have ky : K * Y = -(Q * (Yᴴ * Y)) := by simp [K,Matrix.sub_mul,Matrix.mul_assoc,hy]
  let H := fun t : ℝ => (1 : Sq n) - (t/2) • K
  let R := fun t => (H t)⁻¹ * Y
  have h0 : H 0 = 1 := by simp [H]
  have hr : R 0 = Y := by simp [R,h0]
  have c : ContinuousAt H 0 := continuousAt_const.sub
    ((continuousAt_id.div_const 2).smul continuousAt_const)
  have ci : ContinuousAt (fun t => (H t)⁻¹) 0 := by
    apply ContinuousAt.comp (g := Inv.inv) _ c
    apply continuousAt_matrix_inv
    rw [h0,Matrix.det_one]
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have cr : ContinuousAt R 0 :=
    (show Continuous (fun X : Sq n => X * Y) from continuous_id.matrix_mul continuous_const).continuousAt.comp ci
  have ck : ContinuousAt (fun t => K * R t) 0 :=
    (show Continuous (fun X : FrameSpace n => K * X) from continuous_const.matrix_mul continuous_id).continuousAt.comp cr
  refine ⟨fun t => (1/2:ℝ) • (K * R t),?_,?_,?_⟩
  · exact ck.const_smul (1/2:ℝ)
  · simp only [hr,ky]; module
  have cd : ContinuousAt (fun t => (H t).det) 0 := (continuous_id (X:=Sq n)).matrix_det.continuousAt.comp c
  filter_upwards [cd.eventually_ne (show (H 0).det ≠ 0 by simp [h0])] with t ht
  have er : H t * R t = Y := by
    rw [show R t = (H t)⁻¹ * Y from rfl,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),Matrix.one_mul]
  change (1 - (t/2) • K) * R t = Y at er
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul] at er
  have e : Y + t • ((1/2:ℝ) • (K * R t)) = R t := by
    rw [← er]; module
  rw [e]
  let Z := Q + (t/2) • R t
  have ez : K * Z = R t := by
    unfold Z
    rw [Matrix.mul_add,kq,Matrix.mul_smul,← er]; module
  have skew : (R t)ᴴ * Z + Zᴴ * R t = 0 := by
    rw [← ez,Matrix.conjTranspose_mul,hk,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,neg_add_cancel]
  simp only [Z,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul] at skew
  unfold IsFrame
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,show Qᴴ * Q = 1 from hq]
  linear_combination (norm := module) t • skew
end Compression
end

noncomputable section
open Matrix Liu2026 Filter Topology
namespace Compression
variable {n m : ℕ}
lemma ip_flip (X Y : M) : ip X Y = ip Y X := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (Xᴴ * Y))
  simpa [ip] using h.symm
lemma ip_ax (K B E : M) (t : ℝ) :
    ip K (B + t • E) = ip K B + t * ip K E := by
  simp [ip,Matrix.mul_add,Matrix.mul_smul]
lemma ip_proj (C E : M) : ip (tl C) (tl E) = ip (tl C) E := by
  have e : (tl C).trace = 0 := by simp [tl,Matrix.trace_smul]
  change ip (tl C) (E - (E.trace/2) • (1:M)) = _
  simp [ip,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_conjTranspose,e]
lemma norm_ax (K B : M) (t : ℝ) :
    nsq (K + t • B) = nsq K + t * (2 * ip K B) + t^2 * nsq B := by
  change ip (K + t • B) (K + t • B) = ip K K + t * (2 * ip K B) + t^2 * ip B B
  rw [ip_ax,ip_flip _ K,ip_flip (K+t • B) B,ip_ax,ip_ax,ip_flip B K]
  ring
lemma term (C B E : M) (t : ℝ) :
    nsq (tl (C + t • (B + t • E))) = nsq (tl C) + t * (2 * ip (tl C) B) +
      t^2 * (2 * ip (tl C) E + nsq (tl (B + t • E))) := by
  have f (D : M) : tl (C + t • D) = tl C + t • tl D := by
    unfold tl
    rw [Matrix.trace_add,Matrix.trace_smul,add_div,smul_div_assoc,add_smul,smul_assoc]
    module
  rw [f,norm_ax,ip_proj,ip_ax]
  ring
lemma mincoeff (a b : ℝ) (c : ℝ → ℝ) (hc : ContinuousAt c 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, a ≤ a + t * b + t^2 * c t) :
    b = 0 ∧ 0 ≤ c 0 := by
  let f := fun t : ℝ => a + t*b + t^2 * c t
  have hm : IsLocalMin f 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t
    simpa [f] using h
  have hd : HasDerivAt f b 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : ContinuousAt (fun t : ℝ => b + t * c t) 0 :=
      continuousAt_const.add (continuousAt_id.mul hc)
    have ht' : Tendsto (fun t : ℝ => b + t * c t) (𝓝[≠] 0) (𝓝 b) := by
      simpa using ht.continuousWithinAt (s:={0}ᶜ) |>.tendsto
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht0
    have hn : t ≠ 0 := ht0
    simp only [f,zero_add,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,smul_eq_mul]
    field_simp; ring
  have hb := hm.hasDerivAt_eq_zero hd
  refine ⟨hb,ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))) ?_⟩
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with t ht e
  have hn : t ≠ 0 := ht
  rw [hb,mul_zero,add_zero] at e
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t^2 * c t) (sq_pos_of_ne_zero hn)
end Compression
end

noncomputable section
open Matrix Liu2026
namespace Compression
variable {n m : ℕ}
lemma real_trace (C : M) (h : C.IsHermitian) : (C.trace.re:ℂ) = C.trace := by
  have f := congrArg Complex.im (Matrix.trace_conjTranspose C)
  rw [h.eq] at f
  simp at f
  apply Complex.ext <;> simp <;> linarith
lemma hermtl (C : M) (h : C.IsHermitian) : (tl C).IsHermitian := by
  have e : star (C.trace / 2) = C.trace / 2 := by
    rw [star_div₀,star_ofNat,← Matrix.trace_conjTranspose,h.eq]
  rw [Matrix.IsHermitian,tl,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one,h.eq,e]
lemma sqtl (K : M) (h : K.IsHermitian) (ht : K.trace = 0) :
    K * K = ((nsq K / 2 : ℝ) : ℂ) • (1 : M) := by
  have g : (K*K).IsHermitian := by simp [Matrix.IsHermitian,h.eq]
  rw [nsq,h.eq,Complex.ofReal_div,real_trace _ g,Complex.ofReal_ofNat]
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_two] at ht
  have d : K 1 1 = -K 0 0 := by rw [← add_eq_zero_iff_neg_eq.mp ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.trace,Matrix.diag,Fin.sum_univ_two,d] <;> ring
lemma hu (u : Fin 4) : U4 u * (U4 u)ᴴ = 1 := by
  ext i j
  fin_cases u <;> fin_cases i <;> fin_cases j <;>
    simp [U4,σ1,σ2,σ3,Matrix.mul_apply,Fin.sum_univ_two]
lemma same (W : FrameSpace n) (u : Fin 4) : nsq (W * U4 u) = nsq W := by
  rw [nsq,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc,hu,Matrix.one_mul]
  rfl
lemma bad_loss (Q : FrameSpace n) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (bad : ¬ ∀ j, ScalarOn Q (A j)) : 0 < loss A Q := by
  have e : ∃ j, tl (Qᴴ * A j * Q) ≠ 0 := by
    by_contra! h
    apply bad
    intro j
    let C := Qᴴ * A j * Q
    have hh : C.IsHermitian := by simp [C,Matrix.IsHermitian,(hA j).eq,Matrix.mul_assoc]
    refine ⟨C.trace.re/2,?_⟩
    rw [Complex.ofReal_div,real_trace C hh,Complex.ofReal_ofNat]
    exact sub_eq_zero.mp (h j)
  obtain ⟨j,hj⟩ := e
  apply Finset.sum_pos' _ ⟨j,Finset.mem_univ _,nsq_pos _ hj⟩
  intro i _
  by_cases a : tl (Qᴴ * A i * Q) = 0
  · simp [a,nsq]
  · exact (nsq_pos _ a).le
end Compression
end

noncomputable section
open Matrix Liu2026 Filter Topology
namespace Compression
variable {n m : ℕ}
def cross (Q Y : FrameSpace n) (A : Sq n) := Yᴴ * A * Q + Qᴴ * A * Y
def extra (Q Y : FrameSpace n) (A : Sq n) (t : ℝ) (S : FrameSpace n) :=
  cross Q S A + (Y + t • S)ᴴ * A * (Y + t • S)
lemma expand (Q Y S : FrameSpace n) (A : Sq n) (t : ℝ) :
    (Q + t • (Y + t • S))ᴴ * A * (Q + t • (Y + t • S)) =
      Qᴴ * A * Q + t • (cross Q Y A + t • extra Q Y A t S) := by
  simp only [extra,cross,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
    Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul]
  module
lemma cont_rem (Q Y : FrameSpace n) (A : Sq n) :
    Continuous (fun x : ℝ × FrameSpace n =>
      2 * ip (tl (Qᴴ * A * Q)) (extra Q Y A x.1 x.2) +
        nsq (tl (cross Q Y A + x.1 • extra Q Y A x.1 x.2))) := by
  have r : Continuous (fun x : ℝ × FrameSpace n => Y + x.1 • x.2) :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have e : Continuous (fun x : ℝ × FrameSpace n => extra Q Y A x.1 x.2) :=
    ((continuous_snd.matrix_conjTranspose.matrix_mul continuous_const |>.matrix_mul continuous_const).add
      (continuous_const.matrix_mul continuous_snd)).add
        ((r.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul r)
  have b : Continuous (fun x : ℝ × FrameSpace n => cross Q Y A + x.1 • extra Q Y A x.1 x.2) :=
    continuous_const.add (continuous_fst.smul e)
  have c : Continuous (fun x : ℝ × FrameSpace n => tl (cross Q Y A + x.1 • extra Q Y A x.1 x.2)) :=
    b.sub ((b.matrix_trace.div_const 2).smul continuous_const)
  exact (continuous_const.mul (Complex.continuous_re.comp
    (continuous_const.matrix_mul e).matrix_trace)).add
      (Complex.continuous_re.comp (c.matrix_conjTranspose.matrix_mul c).matrix_trace)
set_option maxHeartbeats 600000 in
lemma coeffs (Q Y : FrameSpace n) (A : Fin m → Sq n) (hq : IsFrame Q)
    (hm : ∀ R, IsFrame R → loss A Q ≤ loss A R) (hy : Qᴴ * Y = 0) :
    (∑ j, 2 * ip (tl (Qᴴ * A j * Q)) (cross Q Y (A j))) = 0 ∧
    0 ≤ ∑ j, (2 * ip (tl (Qᴴ * A j * Q))
       (cross Q ((-1/2:ℝ) • (Q * (Yᴴ * Y))) (A j) + Yᴴ * A j * Y) +
       nsq (tl (cross Q Y (A j)))) := by
  obtain ⟨S,cs,hs,h⟩ := cayley Q Y hq hy
  let G := fun x : ℝ × FrameSpace n => ∑ j, (2 * ip (tl (Qᴴ * A j * Q)) (extra Q Y (A j) x.1 x.2) +
        nsq (tl (cross Q Y (A j) + x.1 • extra Q Y (A j) x.1 x.2)))
  let P := fun t : ℝ => (t,S t)
  let c := G ∘ P
  have hp : ContinuousAt P 0 := continuousAt_id.prodMk cs
  have hg : Continuous G := by
    apply continuous_finsetSum
    exact fun j _ => cont_rem Q Y (A j)
  have hc : ContinuousAt c 0 := hg.continuousAt.comp hp
  have hmin := mincoeff (loss A Q)
    (∑ j, 2 * ip (tl (Qᴴ * A j * Q)) (cross Q Y (A j))) c hc
  have b : ∀ᶠ t : ℝ in 𝓝 0, loss A Q ≤ loss A Q +
      t * (∑ j, 2 * ip (tl (Qᴴ * A j * Q)) (cross Q Y (A j))) + t^2 * c t := by
    filter_upwards [h] with t ht
    have f := hm _ ht
    unfold loss at f
    simp_rw [expand,term] at f
    simpa only [loss,c,G,P,Function.comp_apply,Finset.mul_sum,Finset.sum_add_distrib,mul_add] using f
  exact ⟨(hmin b).1,by simpa only [c,G,P,Function.comp_apply,extra,hs,zero_smul,add_zero] using (hmin b).2⟩
end Compression
end

noncomputable section
open Matrix Liu2026
namespace Compression
variable {n m : ℕ}
lemma cross_ip (Q Y : FrameSpace n) (A : Sq n) (h : A.IsHermitian)
    (K : M) (hk : K.IsHermitian) :
    ip K (cross Q Y A) = 2 * ip (A * Q * K) Y := by
  have e := congrArg Complex.re (Matrix.trace_conjTranspose (K * (Yᴴ * A * Q)))
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,h.eq,hk.eq,Matrix.trace_mul_comm _ K] at e
  simp only [ip,cross,Matrix.mul_add,Matrix.trace_add,Matrix.conjTranspose_mul,
    hk.eq,h.eq,Matrix.mul_assoc,Complex.add_re]
  simp only [Matrix.mul_assoc,Complex.star_def,Complex.conj_re] at e
  linarith
lemma curvature (Q Y : FrameSpace n) (A : Sq n) (h : A.IsHermitian) :
    2 * ip (tl (Qᴴ * A * Q)) (cross Q ((-1/2:ℝ) • (Q * (Yᴴ * Y))) A + Yᴴ * A * Y) =
      2 * (tl (Qᴴ * A * Q) * (Yᴴ * (A - ((Qᴴ * A * Q).trace/2) • (1:Sq n)) * Y)).trace.re -
        nsq Y * nsq (tl (Qᴴ * A * Q)) := by
  let C := Qᴴ * A * Q
  let K := tl C
  let D := Yᴴ * Y
  have hc : C.IsHermitian := by simp [C,Matrix.IsHermitian,h.eq,Matrix.mul_assoc]
  have hk : K.IsHermitian := hermtl _ hc
  have ht : K.trace = 0 := by simp [K,tl,Matrix.trace_smul]
  have g : K * C = ((nsq K / 2 : ℝ) : ℂ) • (1:M) + (C.trace / 2) • K := by
    conv => lhs; rhs; rw [show C = K + (C.trace/2) • 1 by simp [K,tl]]
    rw [Matrix.mul_add,sqtl K hk ht,Matrix.mul_smul,Matrix.mul_one]
  have l : ip (A * Q * K) ((-1/2:ℝ) • (Q * D)) =
      (-1/2:ℝ) * ((nsq K/2) * nsq Y + ((C.trace/2) * (K * D).trace).re) := by
    unfold ip
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hk.eq,h.eq,Matrix.mul_smul,
      Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
    rw [← Matrix.mul_assoc _ Q D,← Matrix.mul_assoc K Qᴴ A]
    have eq : K * Qᴴ * A * Q = K * C := by simp [C,Matrix.mul_assoc]
    rw [eq,g,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_add,
      Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul]
    rfl
  have t : ip K (cross Q ((-1/2:ℝ) • (Q * D)) A + Yᴴ * A * Y) =
      2 * ip (A * Q * K) ((-1/2:ℝ) • (Q * D)) + (K * (Yᴴ * A * Y)).trace.re := by
    rw [← cross_ip _ _ A h K hk]
    simp [ip,Matrix.mul_add,hk.eq]
  change 2 * ip K (cross Q ((-1/2:ℝ) • (Q * D)) A + Yᴴ * A * Y) =
      2 * (K * (Yᴴ * (A - (C.trace/2) • (1:Sq n)) * Y)).trace.re - nsq Y * nsq K
  rw [t,l,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Complex.sub_re]
  unfold D; ring
end Compression
end

open Matrix Liu2026 Compression

theorem solution (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (hn : m + 2 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q ∧ ∀ j, ScalarOn Q (A j) := by
  obtain ⟨Q,hq,hm⟩ := minimum A (by omega)
  refine ⟨Q,hq,?_⟩
  by_contra bad
  have hs (Y : FrameSpace n) (hy : Qᴴ * Y = 0) :
      ∑ j, ip (A j * Q * tl (Qᴴ * A j * Q)) Y = 0 := by
    have h := (coeffs Q Y A hq hm hy).1
    have k (j) : (tl (Qᴴ * A j * Q)).IsHermitian :=
      hermtl _ (by simp [Matrix.IsHermitian,(hA j).eq,Matrix.mul_assoc])
    simp_rw [fun j => cross_ip Q Y (A j) (hA j) _ (k j),← Finset.mul_sum] at h
    linarith
  obtain ⟨W,_,hw,flat,f⟩ := obstruction Q A hA hn bad (bad_loss Q A hA bad) hs
  let X := fun j => Wᴴ * (A j - ((Qᴴ * A j * Q).trace/2) • (1 : Sq n)) * W
  obtain ⟨u,hu⟩ := f X
  have h := (coeffs Q (W * U4 u) A hq hm (by rw [← Matrix.mul_assoc,hw,Matrix.zero_mul])).2
  have e (j) : tl (cross Q (W * U4 u) (A j)) = 0 := flat j u
  have z (j) : tl (Qᴴ * A j * Q) *
      ((W * U4 u)ᴴ * (A j - ((Qᴴ * A j * Q).trace/2) • (1 : Sq n)) * (W * U4 u)) =
        tl (Qᴴ * A j * Q) * (U4 u)ᴴ * X j * U4 u := by
    simp [X,Matrix.mul_assoc]
  have ns : nsq (0 : M) = 0 := by simp [nsq]
  simp_rw [e,ns,add_zero,fun j => curvature Q (W * U4 u) (A j) (hA j),z,same,
    Finset.sum_sub_distrib,← Finset.mul_sum] at h
  unfold loss at hu
  exact (not_le.mpr hu) (sub_nonneg.mp h)
