-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.bse_fidelity_monotone
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:52.400596+00:00
-- url     : https://prove2.me/submissions/06686474-d2ae-49eb-9377-000a76bf10f7

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
noncomputable section
open QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PartialTraceFidelity
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
private theorem proj_le {P : Matrix I I ℂ} (hp : Pᴴ=P) (pp : P*P=P) : P≤1 := by
  apply Matrix.le_iff.mpr
  have pos := posSemidef_conjTranspose_mul_self (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,hp,show (1-P)*(1-P)=1-P by noncomm_ring [pp]] at pos

/-- Left polar factor for a rectangular matrix, including singular Gram matrices. -/
theorem left_factor (X : Matrix I J ℂ) :
    let R := CFC.sqrt (X*Xᴴ)
    ∃ W : Matrix I J ℂ, R*W=X ∧ X*Wᴴ=R ∧ W*Wᴴ≤1 ∧ Wᴴ*W≤1 := by
  intro R
  have rr : R*R=X*Xᴴ := CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg
  have H : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let U := H.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℂ _ U
  let d := H.eigenvalues
  let diag (f : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (f i:ℂ))
  let j i := (d i)⁻¹
  let p i : ℝ := if d i=0 then 0 else 1
  let L := T (diag j)
  let P := T (diag p)
  have spec : R=T (diag d) := H.spectral_theorem
  have mult (f g : I → ℝ) : T (diag f)*T (diag g)=T (diag (fun i => f i*g i)) := by
    rw [← map_mul]; simp [diag,diagonal_mul_diagonal]
  have herm (f : I → ℝ) : (T (diag f))ᴴ=T (diag f) := by
    change star (T (diag f))=_
    rw [← map_star]; simp [diag,Matrix.star_eq_conjTranspose]
  have rl : R*L=P := by
    rw [spec]; dsimp only [L,P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,j,h]
  have hl : Lᴴ=L := herm j
  have hp : Pᴴ=P := herm p
  have lr : L*R=P := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose rl
  have act (f : I → ℝ) (hf : ∀ i,d i=0 → f i=0) : P*T (diag f)=T (diag f) := by
    dsimp only [P]; rw [mult]; congr 2; funext i
    by_cases h : d i=0 <;> simp [p,h,hf]
  have pr : P*R=R := by rw [spec]; exact act d (fun _ h => h)
  have pl : P*L=L := act j (fun i hi => by simp [j,hi])
  have pp : P*P=P := act p (fun i hi => by simp [p,hi])
  let W := L*X
  have gram : W*Wᴴ=P := by
    dsimp [W]; rw [conjTranspose_mul,show Lᴴ=L from herm j]
    calc
      _ = L*(X*Xᴴ)*L := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← rr,← Matrix.mul_assoc,lr,pr,rl]
  have px : P*X=X := by
    have h : (1-P)*(X*Xᴴ)=0 := by rw [← rr,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,pr,sub_self,Matrix.zero_mul]
    have h' := (mul_self_mul_conjTranspose_eq_zero X (1-P)).mp h
    rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at h'
  have rwx : R*W=X := by change R*(L*X)=_; rw [← Matrix.mul_assoc,rl,px]
  have pw : P*W=W := by change P*(L*X)=_; rw [← Matrix.mul_assoc,pl]
  have rp : R*P=R := by simpa only [conjTranspose_mul,hl,hp,H.eq] using congrArg Matrix.conjTranspose pr
  refine ⟨W,rwx,?_,by rw [gram]; exact proj_le hp pp,proj_le (by simp) ?_⟩
  · calc
      X*Wᴴ = R*(W*Wᴴ) := by rw [← Matrix.mul_assoc,rwx]
      _ = _ := by rw [gram,rp]
  · calc
      _ = Wᴴ*((W*Wᴴ)*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram,pw]
private lemma trace_positive {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0≤(A*B).trace.re := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hb.mul_mul_conjTranspose_same X).trace_nonneg).1

private lemma trace_bounded {A Z : Matrix I I ℂ} (h : A≤1) (hz : Z.PosSemidef) :
    (A*Z).trace.re ≤ Z.trace.re := by
  have hp := trace_positive (Matrix.le_iff.mp h) hz
  simpa [Matrix.sub_mul] using hp

private lemma trace_cross (W V : Matrix I J ℂ) (hw : W*Wᴴ≤1) (hv : V*Vᴴ≤1)
    {Z : Matrix I I ℂ} (hz : Z.PosSemidef) : (W*Vᴴ*Z).trace.re ≤ Z.trace.re := by
  have pos := trace_positive (posSemidef_self_mul_conjTranspose (W-V)) hz
  have eq : (V*Wᴴ*Z).trace.re = (W*Vᴴ*Z).trace.re := by
    have h := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (W*Vᴴ*Z)ᴴ = Z*V*Wᴴ by simp [hz.1.eq,Matrix.mul_assoc])
    simpa only [Matrix.trace_conjTranspose,RCLike.star_def,Complex.conj_re,
      trace_mul_comm Z (V*Wᴴ),Matrix.mul_assoc] using h.symm
  simp only [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,eq] at pos
  linarith [trace_bounded hw hz,trace_bounded hv hz]

private lemma root_eq {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    rootFidelity A B = (CFC.sqrt (CFC.sqrt A*B*CFC.sqrt A)).trace.re := by
  have h : (CFC.sqrt A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have pos := hb.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [h.eq] at pos
  unfold rootFidelity
  have hA : cfc Real.sqrt A = CFC.sqrt A := by rw [CFC.sqrt_eq_real_sqrt A ha.nonneg,cfcₙ_eq_cfc]
  rw [hA,CFC.sqrt_eq_real_sqrt _ pos.nonneg,cfcₙ_eq_cfc]

/-- Any common purification amplitudes give a lower bound on root fidelity. -/
theorem overlap_le_root (X Y : Matrix I J ℂ) :
    (X*Yᴴ).trace.re ≤ rootFidelity (X*Xᴴ) (Y*Yᴴ) := by
  let R := CFC.sqrt (X*Xᴴ)
  have hR : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  let B := R*Y
  have gram : B*Bᴴ = R*(Y*Yᴴ)*R := by simp [B,conjTranspose_mul,hR.eq,Matrix.mul_assoc]
  obtain ⟨W,hX,_,hW,_⟩ := left_factor X
  obtain ⟨V,hY,_,hV,_⟩ := left_factor B
  let Z := CFC.sqrt (B*Bᴴ)
  have hZ : Z.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have adj : Bᴴ=Vᴴ*Z := by simpa only [conjTranspose_mul,show (CFC.sqrt (B*Bᴴ))ᴴ=Z from hZ.1.eq] using (congrArg Matrix.conjTranspose hY).symm
  have eq : (X*Yᴴ).trace=(W*Vᴴ*Z).trace := by
    calc
      _ = (R*W*Yᴴ).trace := by rw [show R*W=X from hX]
      _ = (W*(Yᴴ*R)).trace := by rw [Matrix.mul_assoc,trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = _ := by rw [show Yᴴ*R=Bᴴ by simp [B,hR.eq],adj,Matrix.mul_assoc]
  rw [root_eq (posSemidef_self_mul_conjTranspose X) (posSemidef_self_mul_conjTranspose Y),eq]
  change _ ≤ (CFC.sqrt (R*(Y*Yᴴ)*R)).trace.re
  rw [← gram]
  exact trace_cross W V hW hV hZ

private lemma root_mono_right {A B C : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hc : C.PosSemidef) (h : B≤C) : rootFidelity A B ≤ rootFidelity A C := by
  let R := CFC.sqrt A
  have hh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hz := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same R
  have order : R*B*R ≤ R*C*R := Matrix.le_iff.mpr (by simpa [hh.eq,Matrix.mul_sub,Matrix.sub_mul] using hz)
  have tr := (Complex.nonneg_iff.mp (Matrix.le_iff.mp (CFC.sqrt_le_sqrt _ _ order)).trace_nonneg).1
  simpa only [root_eq ha hb,root_eq ha hc,trace_sub,Complex.sub_re,sub_nonneg,R] using tr

/-- A pair of subnormalized amplitudes attains the fidelity, with the second
Gram matrix dominated by the specified second argument. -/
theorem overlap_witness {A B : Matrix I I ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    ∃ X Y : Matrix I I ℂ,X*Xᴴ=A ∧ Y*Yᴴ≤B ∧ (X*Yᴴ).trace.re=rootFidelity A B := by
  let X := CFC.sqrt A
  let S := CFC.sqrt B
  have hx : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have xx : X*X=A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have ss : S*S=B := CFC.sqrt_mul_sqrt_self _ hb.nonneg
  let F := X*S
  obtain ⟨W,_,eq,_,bound⟩ := left_factor F
  refine ⟨X,S*Wᴴ,by rw [hx.eq,xx],?_,?_⟩
  · have h := (Matrix.le_iff.mp bound).mul_mul_conjTranspose_same S
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hs.eq,ss,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc] using h
  · have gg : F*Fᴴ=X*B*X := by simp only [F,conjTranspose_mul,hs.eq,hx.eq,Matrix.mul_assoc,← Matrix.mul_assoc S S,ss]
    have tr := congrArg (fun M : Matrix I I ℂ => M.trace.re) eq
    rw [root_eq ha hb]
    rw [gg] at tr
    have cc := congrArg (fun M : Matrix I I ℂ => M.trace.re)
      (show (F*Wᴴ)ᴴ=W*S*X by simp only [F,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,hs.eq,Matrix.mul_assoc])
    simp only [trace_conjTranspose,RCLike.star_def,Complex.conj_re] at cc
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hs.eq]
    rw [trace_mul_comm X (W*S),← cc]
    exact tr

/-- Root fidelity increases under a trace-preserving Kraus map. -/
theorem root_fidelity_kraus {A B K : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype K] [DecidableEq K] (M : K → Matrix B A ℂ) (hm : ∑ k,(M k)ᴴ*M k=1)
    (ρ σ : Matrix A A ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (krausApply M ρ) (krausApply M σ) := by
  obtain ⟨X,Y,hx,hy,he⟩ := overlap_witness hρ hσ
  let L (F : Matrix A A ℂ) : Matrix B (K×A) ℂ := fun i z => (M z.1*F) i z.2
  have gram (F G : Matrix A A ℂ) : L F*(L G)ᴴ = krausApply M (F*Gᴴ) := by
    have h : krausApply M (F*Gᴴ) = ∑ k,(M k*F)*(M k*G)ᴴ := by
      simp only [krausApply,conjTranspose_mul,Matrix.mul_assoc]
    rw [h]; ext i j
    change (∑ z : K×A, (M z.1*F) i z.2 * star ((M z.1*G) j z.2)) = _
    simp only [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have tp (Z : Matrix A A ℂ) : (krausApply M Z).trace=Z.trace := by
    unfold krausApply
    rw [trace_sum]
    simp_rw [trace_mul_cycle (M _) Z _]
    rw [← trace_sum,← Matrix.sum_mul,hm,Matrix.one_mul]
  have h := overlap_le_root (L X) (L Y)
  rw [gram,gram,gram,tp,he,hx] at h
  have pos {C : Matrix A A ℂ} (hC : C.PosSemidef) : (krausApply M C).PosSemidef :=
    posSemidef_sum _ (fun k _ => hC.mul_mul_conjTranspose_same _)
  apply h.trans (root_mono_right (pos hρ) (pos (posSemidef_self_mul_conjTranspose Y)) (pos hσ) ?_)
  have sub : krausApply M (σ-Y*Yᴴ) = krausApply M σ - krausApply M (Y*Yᴴ) := by
    simp only [krausApply,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
  exact Matrix.le_iff.mpr (sub ▸ pos (Matrix.le_iff.mp hy))

end PartialTraceFidelity
end

noncomputable section
open QAlgorithms Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SymmetryResource
variable {O : Type*} [Fintype O] [DecidableEq O]
private lemma density_le_one {O : Type*} [Fintype O] [DecidableEq O] {A : Matrix O O ℂ}
    (hp : A.PosSemidef) (ht : A.trace = 1) : A ≤ 1 := by
  let H := hp.1
  let V := H.eigenvectorUnitary.val
  let e := H.eigenvalues
  have spec : A = V * diagonal (fun i => (e i : ℂ)) * Vᴴ := H.spectral_theorem
  have un : V * Vᴴ = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have he : ∑ i, e i = 1 := by
    simpa [e,H,Complex.re_sum] using congrArg Complex.re (hp.1.trace_eq_sum_eigenvalues.symm.trans ht)
  have cap i : e i ≤ 1 := (Finset.single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq he
  have pd : (diagonal (fun i => ((1-e i : ℝ):ℂ))).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr; intro i; exact_mod_cast sub_nonneg.mpr (cap i)
  have eq : diagonal (fun i => ((1-e i : ℝ):ℂ)) = 1 - diagonal (fun i => (e i:ℂ)) := by
    ext i j; by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have hc := pd.mul_mul_conjTranspose_same V
  rwa [eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,un,← spec] at hc

theorem compact_states : IsCompact {A : Matrix O O ℂ | IsDensityMatrix A} := by
  have closed : IsClosed {A : Matrix O O ℂ | IsDensityMatrix A} := by
    change IsClosed ({A : Matrix O O ℂ | A.PosSemidef} ∩ {A | A.trace=1})
    have pos : {A : Matrix O O ℂ | A.PosSemidef} = Set.Ici 0 := by
      ext; exact Matrix.nonneg_iff_posSemidef.symm
    rw [pos]
    exact isClosed_Ici.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  apply (isCompact_closedBall (0 : Matrix O O ℂ) 1).of_isClosed_subset closed
  intro A hA
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.1.nonneg).mpr (density_le_one hA.1 hA.2)

theorem fidelity_continuous {A : Matrix O O ℂ} (ha : A.PosSemidef) :
    ContinuousOn (fun B : Matrix O O ℂ => rootFidelity A B ^ 2) {B | IsDensityMatrix B} := by
  let R := cfc Real.sqrt A
  have rpos : 0≤R := by
    change 0 ≤ cfc Real.sqrt A
    rw [← cfcₙ_eq_cfc,← CFC.sqrt_eq_real_sqrt A ha.nonneg]
    exact CFC.sqrt_nonneg _
  have rh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp rpos).1
  have pos (B : Matrix O O ℂ) (hb : IsDensityMatrix B) : 0≤R*B*R := by
    simpa only [rh.eq] using (hb.1.mul_mul_conjTranspose_same R).nonneg
  have cont : ContinuousOn (fun B : Matrix O O ℂ => CFC.sqrt (R*B*R)) {B | IsDensityMatrix B} :=
    CFC.continuousOn_sqrt.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      (fun B hB => pos B hB)
  have tr := continuous_id.matrix_trace.continuousOn.comp cont (Set.mapsTo_univ _ _)
  apply ((Complex.continuous_re.comp_continuousOn tr).pow 2).congr
  intro B hb
  unfold rootFidelity
  change (cfc Real.sqrt (R*B*R)).trace.re^2 = (CFC.sqrt (R*B*R)).trace.re^2
  rw [CFC.sqrt_eq_real_sqrt _ (pos B hb),cfcₙ_eq_cfc]

theorem partial_state {R S : Type*} [Fintype R] [Fintype S]
    {A : Matrix (R×S) (R×S) ℂ} (hA : IsDensityMatrix A) : IsDensityMatrix (traceLeft A) := by
  have eq : traceLeft A = ∑ i : R,A.submatrix (Prod.mk i) (Prod.mk i) := by
    ext k l; simp [traceLeft,Matrix.sum_apply]
  refine ⟨eq ▸ posSemidef_sum _ (fun i _ => hA.1.submatrix _),?_⟩
  change (∑ k, ∑ j, A (j,k) (j,k)) = 1
  rw [Finset.sum_comm,← Fintype.sum_prod_type (fun z : R × S => A z z)]
  exact hA.2

theorem channel_state {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] {N : Superop A B}
    (hN : IsChannel N) {X : Matrix A A ℂ} (hx : IsDensityMatrix X) : IsDensityMatrix (N X) := by
  obtain ⟨k,E,he,h⟩ := hN
  rw [h]
  refine ⟨posSemidef_sum _ (fun i _ => hx.1.mul_mul_conjTranspose_same _),?_⟩
  unfold krausApply
  rw [trace_sum]
  simp_rw [trace_mul_cycle (E _) X _]
  rw [← trace_sum, ← Matrix.sum_mul, show ∑ j, (E j)ᴴ * E j = 1 from he, one_mul,hx.2]

theorem channel_fidelity {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {N : Superop A B} (hN : IsChannel N) {X Y : Matrix A A ℂ} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    rootFidelity X Y ^ 2 ≤ rootFidelity (N X) (N Y) ^ 2 := by
  classical
  obtain ⟨k,E,he,h⟩ := hN
  have g := PartialTraceFidelity.root_fidelity_kraus E he X Y hx hy
  rw [h,h]
  apply pow_le_pow_left₀ _ g
  have hR : cfc Real.sqrt X = CFC.sqrt X := by rw [CFC.sqrt_eq_real_sqrt X hx.nonneg,cfcₙ_eq_cfc]
  have hh : (CFC.sqrt X).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hZ := hy.mul_mul_conjTranspose_same (CFC.sqrt X)
  rw [hh.eq] at hZ
  unfold rootFidelity
  rw [hR,← cfcₙ_eq_cfc,← CFC.sqrt_eq_real_sqrt _ hZ.nonneg]
  exact (Complex.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).trace_nonneg).1
end SymmetryResource
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace SymmetryResource
variable {G R S R' S' : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
  [Fintype R'] [Fintype S'] [DecidableEq R'] [DecidableEq S']
  [Nonempty R] [Nonempty S] [Nonempty R'] [Nonempty S']
local notation:max "M" A:arg => Matrix A A ℂ
private theorem compact_ext {Q : M (R×S) → Prop} (hq : IsCompact {X | Q X})
    (hd : ∀ X,Q X → IsDensityMatrix X) : IsCompact {Y | Extension Q Y} := by
  have eq : {Y | Extension Q Y} = traceLeft '' {X | Q X} := by
    ext Y; constructor
    · exact fun ⟨_,h⟩ => h
    · rintro ⟨X,hX,rfl⟩
      exact ⟨partial_state (hd X hX),X,hX,rfl⟩
  rw [eq]
  apply hq.image
  apply continuous_matrix; intro i j
  change Continuous (fun X : M (R×S) => ∑ k,X (k,i) (k,j))
  exact continuous_finsetSum _ (fun k _ => continuous_apply_apply _ _)

private theorem compact_se (U : G → M (R×S)) : IsCompact {Y | SE U Y} := by
  apply compact_ext (hd := fun _ h => h.1)
  have eq : {X | Sym U X} = {X : M (R×S) | IsDensityMatrix X} ∩ ⋂ g, {X | X=U g*X*(U g)ᴴ} := by
    ext; simp [QAlgorithms.Papers.Independent.Extend50.P47.Sym]
  rw [eq]; apply compact_states.inter_right
  exact isClosed_iInter fun g => isClosed_eq continuous_id ((continuous_const.mul continuous_id).mul continuous_const)

theorem compact_bse [Fintype G] (U : G → M (R×S)) : IsCompact {Y | BSE U Y} := by
  apply compact_ext (hd := fun _ h => h.1)
  let P := symmetryControlAverage U
  change IsCompact ({X | IsDensityMatrix X} ∩ {X | X=P*X*P})
  exact compact_states.inter_right (isClosed_eq continuous_id ((continuous_const.mul continuous_id).mul continuous_const))

private theorem se_exists (U : G → Matrix.unitaryGroup (R×S) ℂ) :
    ∃ σ, SE (fun g => (U g).val) σ := by
  let d : ℝ := Fintype.card (R×S)
  let X : M (R×S) := (d⁻¹:ℝ) • 1
  have dx : IsDensityMatrix X := by
    have dp : 0<d := by dsimp [d]; positivity
    refine ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr dp.le),?_⟩
    simp [X,Matrix.trace_smul,d,Complex.real_smul,smul_eq_mul] <;> field_simp
  refine ⟨traceLeft X,partial_state dx,X,⟨dx,?_⟩,rfl⟩
  intro g
  simp [X,Matrix.mul_smul,Matrix.smul_mul,show (U g).val*(U g).valᴴ=1 from Unitary.coe_mul_star_self _]

private theorem greatest {X : Type*} [Fintype X] [DecidableEq X] (A : M X) (ha : IsDensityMatrix A)
    (Q : M X → Prop) (compact : IsCompact {Y | Q Y}) (ne : ∃ Y,Q Y) (dens : ∀ Y,Q Y → IsDensityMatrix Y) :
    ∃ Y, Q Y ∧ IsGreatest (symmetryFidelityValues A Q) (rootFidelity A Y^2) := by
  obtain ⟨Y,hY,hmax⟩ := compact.exists_isMaxOn ne ((fidelity_continuous ha.1).mono (fun Y h => dens Y h))
  refine ⟨Y,hY,⟨⟨Y,hY,rfl⟩,?_⟩⟩
  rintro v ⟨Z,hZ,rfl⟩
  exact hmax hZ

theorem compare_maxima {N : Superop S S'} (hN : IsChannel N) {A : M S} (ha : IsDensityMatrix A)
    (Q : M S → Prop) (T : M S' → Prop) (cq : IsCompact {Y | Q Y}) (ct : IsCompact {Y | T Y})
    (ne : ∃ Y,Q Y) (dq : ∀ Y,Q Y → IsDensityMatrix Y) (dt : ∀ Y,T Y → IsDensityMatrix Y)
    (map : ∀ Y,Q Y → T (N Y)) :
    ∃ v w : ℝ,IsGreatest (symmetryFidelityValues A Q) v ∧ IsGreatest (symmetryFidelityValues (N A) T) w ∧ v≤w := by
  obtain ⟨Y,hY,hg⟩ := greatest A ha Q cq ne dq
  obtain ⟨Z,hZ,hg'⟩ := greatest (N A) (channel_state hN ha) T ct ⟨N Y,map Y hY⟩ dt
  exact ⟨_,_,hg,hg',(channel_fidelity hN ha.1 (dq Y hY).1).trans (hg'.2 ⟨N Y,map Y hY,rfl⟩)⟩

theorem se_maxima (U : G → Matrix.unitaryGroup (R×S) ℂ) (V : G → Matrix.unitaryGroup (R'×S') ℂ)
    (N : Superop S S') (hN : SEChannel (fun g => (U g).val) (fun g => (V g).val) N)
    (A : M S) (ha : IsDensityMatrix A) :
    ∃ v w : ℝ,IsGreatest (symmetryFidelityValues A (SE (fun g => (U g).val))) v ∧
      IsGreatest (symmetryFidelityValues (N A) (SE (fun g => (V g).val))) w ∧ v≤w := by
  obtain ⟨hn,L,⟨hl,marg⟩,cov⟩ := hN
  apply compare_maxima hn ha _ _ (compact_se _) (compact_se _) (se_exists U) (fun _ h => h.1) (fun _ h => h.1)
  rintro Y ⟨hy,X,⟨hx,inv⟩,hxy⟩
  refine ⟨channel_state hn hy,L X,⟨channel_state hl hx,?_⟩,(marg X).trans (congrArg N hxy)⟩
  intro g
  exact (congrArg L (inv g)).trans (cov g X)
end SymmetryResource
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
namespace SymmetryResource
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "M" A => Matrix A A ℂ
private theorem trpos {P X : M A} (hp : P.PosSemidef) (hx : X.PosSemidef) : 0 ≤ (P*X).trace.re := by
  obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  rw [Matrix.mul_assoc,trace_mul_comm]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same C).trace_nonneg).1

private theorem adj_kraus {k : ℕ} (E : Fin k → Matrix B A ℂ) (Q : M B) :
    hsChannelAdjoint (krausApply E) Q = ∑ l,(E l)ᴴ*Q*E l := by
  have unit (l) (a b : B) (i j : A) : (E l*Matrix.single i j (1:ℂ)*(E l)ᴴ) a b = E l a i * star (E l b j) := by
    simp [Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,ite_and,ite_mul,mul_ite]
  ext i j
  simp only [hsChannelAdjoint,Matrix.of_apply,krausApply,Matrix.sum_apply,unit,map_sum,map_mul,
    Complex.conj_conj,Finset.sum_mul,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  change star (E l a i) * star (star (E l b j)) * Q a b = _
  rw [star_star]; ring

theorem adjoint_pair {N : Superop A B} (hn : IsChannel N) (Q : M B) (X : M A) :
    (hsChannelAdjoint N Q*X).trace = (Q*N X).trace := by
  obtain ⟨k,E,_,he⟩ := hn
  have n : N=krausApply E := funext he
  rw [n,adj_kraus]
  simp only [krausApply,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  apply Finset.sum_congr rfl; intro l _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (E l)ᴴ]
  simp only [Matrix.mul_assoc]

theorem acceptance_mono {N : Superop A B} {P : M A} {Q : M B} (hn : BoseChannel P Q N)
    {X : M A} (hx : X.PosSemidef) : effectProb P X ≤ effectProb Q (N X) := by
  have h := trpos hn.2 hx
  simpa [Matrix.sub_mul,trace_sub,adjoint_pair hn.1,effectProb] using h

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

theorem support_of_acceptance {P X : M A} (ph : Pᴴ=P) (pp : P*P=P)
    (hx : IsDensityMatrix X) (h : 1 ≤ effectProb P X) : X=P*X*P := by
  let F := 1-P
  have fh : Fᴴ=F := by simp [F,ph]
  have ff : F*F=F := by dsimp [F]; noncomm_ring [pp]
  let C := CFC.sqrt X
  have ch : Cᴴ=C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1.eq
  have cc : C*C=X := CFC.sqrt_mul_sqrt_self _ hx.1.nonneg
  have pos := hx.1.mul_mul_conjTranspose_same F
  have u : (F*X*Fᴴ).trace.re ≤ 0 := by
    rw [trace_mul_cycle,fh,ff]
    simpa [F,Matrix.sub_mul,hx.2,effectProb] using sub_nonpos.mpr h
  have tc := Complex.nonneg_iff.mp pos.trace_nonneg
  have z := pos.trace_eq_zero_iff.mp (Complex.ext (le_antisymm u tc.1) (by simpa using tc.2.symm))
  have zc : F*C=0 := Matrix.self_mul_conjTranspose_eq_zero.mp (by
    simpa only [conjTranspose_mul,ch,Matrix.mul_assoc,← Matrix.mul_assoc C C,cc] using z)
  have fx : F*X=0 := by rw [← cc,← Matrix.mul_assoc,zc,Matrix.zero_mul]
  have px : P*X=X := by simpa [F,Matrix.sub_mul,sub_eq_zero,eq_comm] using fx
  have xp : X*P=X := by simpa only [conjTranspose_mul,hx.1.1.eq,ph] using congrArg Matrix.conjTranspose px
  rw [px,xp]
end SymmetryResource
end

noncomputable section
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Extend50.P47
namespace SymmetryResource
variable {G R S R' S' : Type*} [Fintype G] [Group G]
  [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
  [Fintype R'] [Fintype S'] [DecidableEq R'] [DecidableEq S']
  [Nonempty R] [Nonempty S] [Nonempty R'] [Nonempty S']

theorem bse_maxima (U : G →* Matrix.unitaryGroup (R×S) ℂ) (V : G →* Matrix.unitaryGroup (R'×S') ℂ)
    (N : Superop S S') (hN : BSEChannel (fun g => (U g).val) (fun g => (V g).val) N)
    (feas : ∃ Y, BSE (fun g => (U g).val) Y) (A : Matrix S S ℂ) (ha : IsDensityMatrix A) :
    ∃ v w : ℝ,IsGreatest (symmetryFidelityValues A (BSE (fun g => (U g).val))) v ∧
      IsGreatest (symmetryFidelityValues (N A) (BSE (fun g => (V g).val))) w ∧ v≤w := by
  obtain ⟨hn,L,⟨hl,marg⟩,adj⟩ := hN
  apply compare_maxima hn ha _ _ (compact_bse _) (compact_bse _) feas (fun _ h => h.1) (fun _ h => h.1)
  rintro Y ⟨hy,X,⟨hx,supp⟩,hxy⟩
  let P := symmetryControlAverage (fun g => (U g).val)
  let Q := symmetryControlAverage (fun g => (V g).val)
  have pp : P*P=P := (group_projector U).2
  have px : P*X=X := calc
    P*X = P*(P*X*P) := congrArg (P*·) supp
    _ = P*X*P := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,pp]
    _ = X := supp.symm
  have ac : effectProb P X = 1 := by simp [effectProb,px,hx.2]
  have grows := acceptance_mono (show BoseChannel P Q L from ⟨hl,adj⟩) hx.1
  have out := channel_state hl hx
  refine ⟨channel_state hn hy,L X,⟨out,?_⟩,(marg X).trans (congrArg N hxy)⟩
  exact support_of_acceptance (group_projector V).1 (group_projector V).2 out (ac ▸ grows)
end SymmetryResource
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

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2BorelSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2BorelSpace

/-- PDF p.36, Corollary 7.4. Source correction: the input comparison set must
be nonempty; rho itself need not be a free state. The output set is then nonempty. -/
theorem _root_.solution [Nonempty S] [Nonempty R] [Nonempty R2] [Nonempty S2] (U : G →* Matrix.unitaryGroup (R × S) ℂ)
    (V : G →* Matrix.unitaryGroup (R2 × S2) ℂ)
    (N : Superop S S2) (hN : BSEChannel (fun g => (U g : Mat (R × S)))
      (fun g => (V g : Mat (R2 × S2))) N)
    (hfeasible : ∃ sigma, BSE (fun g => (U g : Mat (R × S))) sigma)
    (rho : Mat S) (hrho : IsDensityMatrix rho) :
    ∃ v w : ℝ, IsGreatest (symmetryFidelityValues rho (BSE (fun g => (U g : Mat (R × S))))) v ∧
      IsGreatest (symmetryFidelityValues (N rho) (BSE (fun g => (V g : Mat (R2 × S2))))) w ∧ v ≤ w := SymmetryResource.bse_maxima U V N hN hfeasible rho hrho

end QAlgorithms.Papers.Independent.Extend50.P47

end
