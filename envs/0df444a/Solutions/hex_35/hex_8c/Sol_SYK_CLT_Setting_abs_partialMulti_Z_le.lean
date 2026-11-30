-- Prove2me | solution 1 for SYK.CLT.Setting.abs_partialMulti_Z_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:42:15.708208+00:00
-- url     : https://prove2.me/submissions/f3f65794-a998-47c7-906f-ad604e8d057d

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Theorems.hex_00.hex_8b.Thm_SYK_CLT_norm_interactionOperator
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_fb.hex_02.Thm_SYK_CLT_Setting_Z_contDiff_couplings
public import Theorems.hex_a1.hex_69.Thm_SYK_CLT_Setting_Z_contDiff_pi
public import Theorems.hex_2e.hex_14.Thm_SYK_CLT_Setting_Z_eq_traceExp
public import Theorems.hex_c9.hex_20.Thm_SYK_CLT_Setting_disorderMatrix_apply
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_9a.hex_28.Thm_SYK_CLT_Setting_norm_traceExp_disorder
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_dd.hex_ee.Thm_SYK_GaussianChaos_contDiff_coordDeriv
public import Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv
public import Theorems.hex_9c.hex_e0.Thm_SYK_GaussianChaos_multiIndexList_length
public import Theorems.hex_bb.hex_ad.Thm_SYK_GaussianChaos_partialList_append
public import Theorems.hex_a7.hex_d1.Thm_SYK_GaussianChaos_partialList_perm
public import Theorems.hex_7e.hex_34.Thm_SYK_MatrixAnalysis_contDiff_traceExp
public import Theorems.hex_ad.hex_44.Thm_SYK_MatrixAnalysis_iterDirectionalFDeriv_traceExp_bound
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_4b.hex_5d.Thm_SYK_couplingScale_nonneg
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_9d.hex_73.Thm_SYK_normalizedHamiltonian_self_adjoint
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem partialList_cons_perm_append {ι : Type*} (i : ι) (l : List ι) :
    (i :: l).Perm (l ++ [i]) := by
  induction l with
  | nil => simp
  | cons j l ih =>
      exact (List.Perm.swap i j l).symm.trans (List.Perm.cons j ih)
private theorem contDiff_partialList_top
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialList l f) := by
  induction l generalizing f with
  | nil => simpa [partialList] using hf
  | cons i l ih =>
      simpa [partialList] using
        ih (contDiff_coordDeriv i hf)
open MatrixAnalysis.DirectionalDerivative in
private theorem partialList_eq_iterDirectionalFDeriv
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List ι) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) :
    partialList l f =
      iterDirectionalFDeriv f (l.map fun i => Pi.single i 1) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
      have hperm : (i :: l).Perm (l ++ [i]) := by
        exact partialList_cons_perm_append i l
      rw [partialList_perm hperm
        (hf.of_le (by simp)), partialList_append]
      simp only [partialList, List.map_cons,
        iterDirectionalFDeriv]
      have hsmooth : ContDiff ℝ ⊤ (partialList l f) :=
        contDiff_partialList_top l hf
      funext x
      rw [coordDeriv_eq_fderiv i (hsmooth.of_le (by norm_num)),
        ih hf]
open MatrixAnalysis.DirectionalDerivative in
private theorem contDiff_iterDirectionalFDeriv
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ ⊤ f) (dirs : List E) :
    ContDiff ℝ ⊤ (iterDirectionalFDeriv f dirs) := by
  induction dirs generalizing f with
  | nil => simpa [iterDirectionalFDeriv] using hf
  | cons v dirs ih =>
      have htail := ih f hf
      have hfd : ContDiff ℝ ⊤ (fderiv ℝ (iterDirectionalFDeriv f dirs)) :=
        htail.fderiv_right (by simp)
      simpa [iterDirectionalFDeriv] using hfd.clm_apply contDiff_const
open MatrixAnalysis.DirectionalDerivative in
private theorem iterDirectionalFDeriv_comp_right
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → F) (hf : ContDiff ℝ ⊤ f) (L : G →L[ℝ] E)
    (dirs : List G) (x : G) :
    iterDirectionalFDeriv (f ∘ L) dirs x =
      iterDirectionalFDeriv f (dirs.map L) (L x) := by
  induction dirs generalizing f x with
  | nil => rfl
  | cons v dirs ih =>
      simp only [iterDirectionalFDeriv, List.map_cons]
      rw [show (fun y => iterDirectionalFDeriv (f ∘ L) dirs y) =
          (fun y => iterDirectionalFDeriv f (dirs.map L) (L y)) from
        funext fun y => ih f hf y]
      have htail : ContDiff ℝ ⊤ (iterDirectionalFDeriv f (dirs.map L)) :=
        contDiff_iterDirectionalFDeriv f hf (dirs.map L)
      change (fderiv ℝ (iterDirectionalFDeriv f (dirs.map L) ∘ L) x) v = _
      rw [fderiv_comp x (htail.differentiable (by simp) (L x)) L.differentiableAt]
      simp
open MatrixAnalysis.DirectionalDerivative in
private theorem iterDirectionalFDeriv_comp_left
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (f : E → F) (hf : ContDiff ℝ ⊤ f)
    (dirs : List E) (x : E) :
    iterDirectionalFDeriv (L ∘ f) dirs x =
      L (iterDirectionalFDeriv f dirs x) := by
  induction dirs generalizing f x with
  | nil => rfl
  | cons v dirs ih =>
      simp only [iterDirectionalFDeriv]
      rw [show (fun y => iterDirectionalFDeriv (L ∘ f) dirs y) =
          (fun y => L (iterDirectionalFDeriv f dirs y)) from
        funext fun y => ih f hf y]
      have htail : ContDiff ℝ ⊤ (iterDirectionalFDeriv f dirs) :=
        contDiff_iterDirectionalFDeriv f hf dirs
      change (fderiv ℝ (L ∘ iterDirectionalFDeriv f dirs) x) v = _
      rw [fderiv_comp x L.differentiableAt (htail.differentiable (by simp) x)]
      simp
private theorem normalizedHamiltonian_single
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (I : InteractionIndex P.N P.q) :
    normalizedHamiltonian P M (PiLp.single 2 I 1) =
      couplingScale P • M.interactionOperator I := by
  classical
  simp [normalizedHamiltonian, hamiltonian, PiLp.single_apply]
private theorem Setting.disorderMatrix_single {q : ℕ} (S : Setting q) (n : ℕ)
    (I : InteractionIndex (S.N n) q) :
    S.disorderMatrix n (PiLp.single 2 I 1) =
      couplingScale (S.params n) • (S.majorana n).interactionOperator I := by
  rw [S.disorderMatrix_apply]
  exact normalizedHamiltonian_single (S.params n) (S.majorana n) I
private theorem Setting.norm_disorderMatrix_single {q : ℕ} (S : Setting q) (n : ℕ)
    (I : InteractionIndex (S.N n) q) :
    ‖S.disorderMatrix n (PiLp.single 2 I 1)‖ = couplingScale (S.params n) := by
  rw [S.disorderMatrix_single, norm_smul,
    norm_interactionOperator (S.majorana n) S.q_even I]
  simp [abs_of_nonneg (couplingScale_nonneg (S.params n))]
open MatrixAnalysis.DirectionalDerivative in
private theorem Setting.iterDirectionalFDeriv_Z_eq {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (dirs : List (CouplingSpace (S.N n) q))
    (g : CouplingSpace (S.N n) q) :
    iterDirectionalFDeriv (S.Z β n) dirs g =
      (iterDirectionalFDeriv MatrixAnalysis.traceExp
        (dirs.map fun v => (-β) • S.disorderMatrix n v)
        ((-β) • S.disorderMatrix n g)).re := by
  let T : Matrix (S.d n) (S.d n) ℂ → ℂ := MatrixAnalysis.traceExp
  let L : CouplingSpace (S.N n) q →L[ℝ] Matrix (S.d n) (S.d n) ℂ :=
    (-β) • S.disorderMatrix n
  have hT : ContDiff ℝ ⊤ T := MatrixAnalysis.contDiff_traceExp
  have heq : S.Z β n = (Complex.reCLM ∘ T) ∘ L := by
    funext x
    exact S.Z_eq_traceExp β n x
  rw [heq, iterDirectionalFDeriv_comp_right (Complex.reCLM ∘ T)
    (Complex.reCLM.contDiff.comp hT) L,
    iterDirectionalFDeriv_comp_left Complex.reCLM T hT]
  rfl
open MatrixAnalysis.DirectionalDerivative in
private theorem Setting.abs_iterDirectionalFDeriv_Z_le {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (dirs : List (CouplingSpace (S.N n) q))
    (g : CouplingSpace (S.N n) q) :
    |iterDirectionalFDeriv (S.Z β n) dirs g| ≤
      (dirs.map fun v => |β| * ‖S.disorderMatrix n v‖).prod * S.Z β n g := by
  have hprod :
      ((dirs.map fun v => (-β) • S.disorderMatrix n v).map fun B => ‖B‖).prod =
        (dirs.map fun v => |β| * ‖S.disorderMatrix n v‖).prod := by
    induction dirs with
    | nil => rfl
    | cons v dirs ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, ih]
  rw [S.iterDirectionalFDeriv_Z_eq]
  have hA : ((-β) • S.disorderMatrix n g).IsHermitian := by
    change star ((-β) • S.disorderMatrix n g) = (-β) • S.disorderMatrix n g
    simp [S.disorderMatrix_apply]
    exact congrArg (β • ·) (normalizedHamiltonian_self_adjoint (S.params n) (S.majorana n) g)
  have hb := MatrixAnalysis.iterDirectionalFDeriv_traceExp_bound
    ((-β) • S.disorderMatrix n g) hA
    (dirs.map fun v => (-β) • S.disorderMatrix n v)
  calc
    _ ≤ ‖MatrixAnalysis.DirectionalDerivative.iterDirectionalFDeriv
        MatrixAnalysis.traceExp
        (dirs.map fun v => (-β) • S.disorderMatrix n v)
        ((-β) • S.disorderMatrix n g)‖ := Complex.abs_re_le_norm _
    _ ≤ ((dirs.map fun v => (-β) • S.disorderMatrix n v).map fun B => ‖B‖).prod *
        ‖MatrixAnalysis.traceExp ((-β) • S.disorderMatrix n g)‖ := hb
    _ = _ := by
      rw [S.norm_traceExp_disorder, hprod]
private theorem Setting.abs_partialList_Z_le {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (l : List (InteractionIndex (S.N n) q))
    (g : InteractionIndex (S.N n) q → ℝ) :
    |partialList l
        (fun x => S.Z β n (WithLp.toLp 2 x)) g| ≤
      (|β| * couplingScale (S.params n)) ^ l.length *
        S.Z β n (WithLp.toLp 2 g) := by
  let e :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : InteractionIndex (S.N n) q => ℝ)).symm
  have hF : ContDiff ℝ ⊤ (fun x : InteractionIndex (S.N n) q → ℝ =>
      S.Z β n (WithLp.toLp 2 x)) := S.Z_contDiff_pi β n
  rw [partialList_eq_iterDirectionalFDeriv l hF]
  change |MatrixAnalysis.DirectionalDerivative.iterDirectionalFDeriv
      (S.Z β n ∘ e.toContinuousLinearMap) (l.map fun i => Pi.single i 1) g| ≤ _
  rw [iterDirectionalFDeriv_comp_right (S.Z β n)
    (S.Z_contDiff_couplings β n) e.toContinuousLinearMap]
  have hprod :
      ((((l.map fun i => Pi.single i 1).map e.toContinuousLinearMap).map
        fun v => |β| * ‖S.disorderMatrix n v‖).prod) =
        (|β| * couplingScale (S.params n)) ^ l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        have hei : e.toContinuousLinearMap (Pi.single i 1) =
            PiLp.single 2 i 1 := rfl
        rw [hei, S.norm_disorderMatrix_single, ih]
        ring
  have hb := S.abs_iterDirectionalFDeriv_Z_le β n
    ((l.map fun i => Pi.single i 1).map e.toContinuousLinearMap) (e g)
  rw [hprod] at hb
  have heg : e g = WithLp.toLp 2 g := rfl
  rw [heg] at hb
  exact hb
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (α : InteractionIndex (S.N n) q → ℕ)
    (g : InteractionIndex (S.N n) q → ℝ) :
    |partialMulti α
        (fun x => S.Z β n (WithLp.toLp 2 x)) g| ≤
      (|β| * couplingScale (S.params n)) ^ (∑ I, α I) *
        S.Z β n (WithLp.toLp 2 g) := by
  unfold partialMulti
  simpa only [multiIndexList_length] using
    S.abs_partialList_Z_le β n (multiIndexList α) g
end Setting
end SYK.CLT
