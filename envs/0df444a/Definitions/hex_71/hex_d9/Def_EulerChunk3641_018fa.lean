-- Prove2me | Definitions.hex_71.hex_d9.Def_EulerChunk3641_018fa
-- name    : EulerChunk3641_018fa
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:01:38.626889+00:00
-- url     : https://prove2.me/theorems/71d99b55-3477-506f-af19-55f48cd967f1
-- title:
--   EulerChunk3641_018fa
-- statement:
--   EulerChunk3641_018fa is the next chunk of the Euler equation development (POST-SEQUENCE row115, order idx131, pred 018eb row114), importing only the published server module Def_EulerChunk3641_018eb (sole L1 SERVER; PUBLISHED run501 2nd poll, job e1813cc5, tid 8b9b58bc-2cf2-5509-bde0-bed2def168de, server sha b5c2bd2f). It carries the EulerChunkUnit sections verbatim from the canonical chunk_018fa modulo imports (130 canonical imports stripped incl trailing-import trap, body byte-identical from first section; metadata FULL64==disk). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018eb; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate501 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_018fa (4.8s) WALL 6.25s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted, gate-copied pre-build; scoped sandbox-clear), FULL64 recomputed fresh == keeper metadata handoffs/euler/018fa-successor/metadata.json.

import Definitions.hex_8b.hex_9b.Def_EulerChunk3641_018eb

section EulerChunkUnit

/-! Periodic cover Gevrey bounds give actual physical graph bounds.
The L² trace uses one extra angular derivative but no extra factor of
the graph frequency. Only the n physical derivatives cost its n-th power. -/

noncomputable section

namespace EulerCylinderGraphGevrey

open Set MeasureTheory Filter InnerProductSpace EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerCylinderJetGraphTrace EulerGraphPullback EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def graphFactor (k : ℝ) (m : Vector3) : ℝ := 1+|k| * ‖m‖

theorem graphFactor_nonneg (k : ℝ) (m : Vector3) : 0 ≤ graphFactor k m := by
  unfold graphFactor
  positivity

omit [CompleteSpace W] in
theorem norm_graph_derivative_le (f : LiftTangent → W) (hf : ContDiff ℝ ∞ f)
    (k : ℝ) (m : Vector3) (n : ℕ) (x : Vector3) :
    ‖iteratedFDeriv ℝ n (f ∘ graphMap k m) x‖ ≤
      (graphFactor k m)^n*‖iteratedFDeriv ℝ n f (graphMap k m x)‖ := by
  rw [(graphMap k m).iteratedFDeriv_comp_right hf x ENat.LEInfty.out]
  have h := (iteratedFDeriv ℝ n f (graphMap k m x)).norm_compContinuousLinearMap_le
    (fun _ : Fin n => graphMap k m)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  apply h.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (EulerCylinderPhysicalTensor.graphMap_norm_le k m) n)
    (norm_nonneg _)

omit [CompleteSpace W] in
theorem graph_sup_bound (f : LiftTangent → W) (hf : ContDiff ℝ ∞ f)
    (k : ℝ) (m : Vector3) (B R : ℝ)
    (hb : ∀ n z, ‖iteratedFDeriv ℝ n f z‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (x : Vector3) :
    ‖iteratedFDeriv ℝ n (f ∘ graphMap k m) x‖ ≤
      B*(R*graphFactor k m)^n*(n.factorial : ℝ)^2 := by
  apply (norm_graph_derivative_le f hf k m n x).trans
  exact (mul_le_mul_of_nonneg_left (hb n _) (pow_nonneg (graphFactor_nonneg k m) n)).trans_eq
    (by rw [mul_pow]; ring)

variable (P : ℝ) [Fact (0 < P)] (f : LiftTangent → W)
  (hperiod : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)
  (hf : ContDiff ℝ ∞ f)

include hperiod hf in
theorem graph_evaluated_tensor_bound (k : ℝ) (m : Vector3) (C R : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hLp : ∀ n, MemLp (fun q => jetSeries P f q n) 2 (liftMeasure P))
    (hn : ∀ n, (eLpNorm (fun q => jetSeries P f q n) 2 (liftMeasure P)).toReal ≤
      C*R^n*(n.factorial : ℝ)^2) (n : ℕ) :
    MemLp (fun x => iteratedFDeriv ℝ n f (graphMap k m x)) 2 volume ∧
      (eLpNorm (fun x => iteratedFDeriv ℝ n f (graphMap k m x)) 2 volume).toReal ≤
        (Real.sqrt (2/P+2*P)*C*(1+R))*(4*R)^n*(n.factorial : ℝ)^2 := by
  let θ : Vector3 → AddCircle P := fun x => (k*inner ℝ m x : ℝ)
  have hθ : Continuous θ := (AddCircle.continuous_mk' P).comp
    (continuous_const.mul (continuous_const.inner continuous_id))
  obtain ⟨hg,hgNorm⟩ := jet_graph_memLp_and_bound P f hperiod hf n (hLp n) (hLp (n+1))
    θ hθ (C*R^n*(n.factorial : ℝ)^2) (C*R^(n+1)*((n+1).factorial : ℝ)^2)
    (by positivity) (by positivity) (hn n) (hn (n+1))
  have he : (fun x => jetSeries P f (x,θ x) n) =
      fun x => iteratedFDeriv ℝ n f (graphMap k m x) :=
    funext (fun x => jetSeries_cover P f hperiod n (graphMap k m x))
  rw [he] at hg hgNorm
  refine ⟨hg,hgNorm.trans ?_⟩
  have hfirst : C*R^n*(n.factorial : ℝ)^2 ≤ C*majorant (4*R) 0 n := by
    simpa only [majorant,Nat.add_zero,mul_assoc] using mul_le_mul_of_nonneg_left
      (majorant_radius_mono R (4*R) hR (by linarith) 0 n) hC
  have hsecond : C*R^(n+1)*((n+1).factorial : ℝ)^2 ≤ C*R*majorant (4*R) 0 n := by
    simpa only [majorant,mul_assoc] using mul_le_mul_of_nonneg_left
      (majorant_one_le_radius_four R hR n) hC
  exact (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (Real.sqrt_nonneg _)).trans_eq
    (by simp only [majorant,Nat.add_zero]; ring)

include hperiod hf in
theorem graph_Lp_bound (k : ℝ) (m : Vector3) (C R : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hLp : ∀ n, MemLp (fun q => jetSeries P f q n) 2 (liftMeasure P))
    (hn : ∀ n, (eLpNorm (fun q => jetSeries P f q n) 2 (liftMeasure P)).toReal ≤
      C*R^n*(n.factorial : ℝ)^2) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (f ∘ graphMap k m)) 2 volume ∧
      (eLpNorm (iteratedFDeriv ℝ n (f ∘ graphMap k m)) 2 volume).toReal ≤
        (Real.sqrt (2/P+2*P)*C*(1+R))*(4*R*graphFactor k m)^n*(n.factorial : ℝ)^2 := by
  obtain ⟨hg,hgNorm⟩ := graph_evaluated_tensor_bound P f hperiod hf k m C R hC hR hLp hn n
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ n (f ∘ graphMap k m)) volume :=
    ((hf.comp (graphMap k m).contDiff).continuous_iteratedFDeriv (m := n) ENat.LEInfty.out).aestronglyMeasurable
  have hbound := norm_graph_derivative_le f hf k m n
  have hcomp : MemLp (iteratedFDeriv ℝ n (f ∘ graphMap k m)) 2 volume :=
    hg.of_le_mul hm (Eventually.of_forall hbound)
  have hnorm : (eLpNorm (iteratedFDeriv ℝ n (f ∘ graphMap k m)) 2 volume).toReal ≤
      (graphFactor k m)^n*(eLpNorm (fun x => iteratedFDeriv ℝ n f (graphMap k m x)) 2 volume).toReal := by
    have h : ‖hcomp.toLp _‖ ≤ (graphFactor k m)^n*‖hg.toLp _‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hcomp.coeFn_toLp,hg.coeFn_toLp] with x hx hy
      rw [hx,hy]
      exact hbound x
    simpa only [Lp.norm_toLp] using h
  refine ⟨hcomp,hnorm.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hgNorm (pow_nonneg (graphFactor_nonneg k m) n)).trans_eq
    (by rw [mul_pow]; ring)

end EulerCylinderGraphGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! The physical dilation f(x) ↦ ell*f(x/ell), including actual spatial
derivatives and their genuine Banach-valued L² norms. -/

noncomputable section


open scoped ContDiff

namespace EulerPhysicalL2Scaling

open MeasureTheory EulerSmoothLimit EulerMeanHarmonic

variable {V : Type*} [NormedAddCommGroup V]

theorem lpNorm_sq_integral (f : Space → V) (hf : MemLp f 2 volume) :
    (lpNorm f 2 volume)^2 = ∫ x, ‖f x‖^2 := by
  have hn : ‖hf.toLp f‖ = lpNorm f 2 volume := by
    rw [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable]
  rw [← hn, EulerLpConvergence.norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

theorem lpNorm_inv_dilation_sq (f : Space → V) (hf : MemLp f 2 volume)
    (ell : ℝ) (hell : 0 < ell) :
    lpNorm (fun x => f (ell⁻¹ • x)) 2 volume ^ 2 = ell^3 * lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_sq_integral _ (memLp_dilation f hf ell⁻¹ (inv_ne_zero hell.ne')),
    lpNorm_sq_integral f hf]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖f x‖^2) hell.le]
  simp [Space, smul_eq_mul]

theorem lpNorm_inv_dilation (f : Space → V) (hf : MemLp f 2 volume)
    (ell : ℝ) (hell : 0 < ell) :
    lpNorm (fun x => f (ell⁻¹ • x)) 2 volume = Real.sqrt (ell^3)*lpNorm f 2 volume := by
  have he := lpNorm_inv_dilation_sq f hf ell hell
  have hs : (Real.sqrt (ell^3))^2 = ell^3 := Real.sq_sqrt (pow_nonneg hell.le 3)
  have hleft := lpNorm_nonneg (f := fun x => f (ell⁻¹ • x)) (p := 2) (μ := volume)
  have hright : 0 ≤ Real.sqrt (ell^3)*lpNorm f 2 volume :=
    mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg
  nlinarith [sq_nonneg (lpNorm f 2 volume)]

variable [NormedSpace ℝ V]

def scale (ell : ℝ) (f : Space → V) : Space → V := fun x => ell • f (ell⁻¹ • x)

theorem scale_contDiff (ell : ℝ) (f : Space → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scale ell f) :=
  (hf.comp (contDiff_id.const_smul ell⁻¹)).const_smul ell

theorem iteratedFDeriv_scale (ell : ℝ) (f : Space → V) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : Space) :
    iteratedFDeriv ℝ n (scale ell f) x =
      (ell*(ell⁻¹)^n) • iteratedFDeriv ℝ n f (ell⁻¹ • x) := by
  have hc : ContDiff ℝ n (fun y : Space => f (ell⁻¹ • y)) :=
    (hf.comp (contDiff_id.const_smul ell⁻¹)).of_le ENat.LEInfty.out
  change iteratedFDeriv ℝ n (fun y => ell • f (ell⁻¹ • y)) x = _
  rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt,
    iteratedFDeriv_comp_const_smul ell⁻¹ (hf.of_le ENat.LEInfty.out), smul_smul]

theorem scale_jet_memLp (ell : ℝ) (hell : 0 < ell) (f : Space → V) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (hn : MemLp (iteratedFDeriv ℝ n f) 2 volume) :
    MemLp (iteratedFDeriv ℝ n (scale ell f)) 2 volume := by
  have he : iteratedFDeriv ℝ n (scale ell f) =
      fun x => (ell*(ell⁻¹)^n) • iteratedFDeriv ℝ n f (ell⁻¹ • x) :=
    funext (iteratedFDeriv_scale ell f hf n)
  rw [he]
  exact (memLp_dilation _ hn ell⁻¹ (inv_ne_zero hell.ne')).const_smul (ell*(ell⁻¹)^n)

theorem lpNorm_scale_jet (ell : ℝ) (hell : 0 < ell) (f : Space → V) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (hn : MemLp (iteratedFDeriv ℝ n f) 2 volume) :
    lpNorm (iteratedFDeriv ℝ n (scale ell f)) 2 volume =
      (ell*Real.sqrt (ell^3)*(ell⁻¹)^n)*lpNorm (iteratedFDeriv ℝ n f) 2 volume := by
  have he : iteratedFDeriv ℝ n (scale ell f) =
      (ell*(ell⁻¹)^n) • (fun x => iteratedFDeriv ℝ n f (ell⁻¹ • x)) :=
    funext (iteratedFDeriv_scale ell f hf n)
  rw [he, lpNorm_const_smul]
  change ‖ell*(ell⁻¹)^n‖*lpNorm (fun x => iteratedFDeriv ℝ n f (ell⁻¹ • x)) 2 volume = _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hell.le (pow_nonneg (inv_nonneg.mpr hell.le) n))]
  rw [lpNorm_inv_dilation _ hn ell hell]
  ring

theorem lpNorm_scale_jet_le (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (f : Space → V) (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (hn : MemLp (iteratedFDeriv ℝ n f) 2 volume) :
    lpNorm (iteratedFDeriv ℝ n (scale ell f)) 2 volume ≤
      (ell⁻¹)^n*lpNorm (iteratedFDeriv ℝ n f) 2 volume := by
  rw [lpNorm_scale_jet ell hell f hf n hn]
  have hp : ell^3 ≤ (1 : ℝ) := pow_le_one₀ hell.le hell1
  have hs : Real.sqrt (ell^3) ≤ 1 := (Real.sqrt_le_one).mpr hp
  have hfac : ell*Real.sqrt (ell^3) ≤ 1 := by
    exact (mul_le_mul hell1 hs (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact mul_le_mul_of_nonneg_right
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (pow_nonneg (inv_nonneg.mpr hell.le) n))
    lpNorm_nonneg

end EulerPhysicalL2Scaling
end
end EulerChunkUnit

section EulerChunkUnit

/-! Concrete smooth L² fields obtained from the periodic cover, its
oscillating graph, a linear projection and the physical label dilation.
The resulting bounds apply to the literal derivatives of those fields. -/

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory Filter EulerSmoothLimit EulerPhysicalL2Scaling
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_jetLp_map_le (L : V →L[ℝ] W) (A : SmoothL2Field V) (n : ℕ) :
    ‖(mapField L A).jetLp n‖ ≤ ‖L‖*‖A.jetLp n‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(mapField L A).jetLp_ae n,A.jetLp_ae n] with x hx hy
  rw [hx,hy]
  exact L.norm_iteratedFDeriv_comp_left A.smooth.contDiffAt ENat.LEInfty.out

theorem HasJetBound.map_contracting {A : SmoothL2Field V} {C R : ℝ}
    (h : A.HasJetBound C R) (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) :
    (mapField L A).HasJetBound C R := by
  intro n
  exact (norm_jetLp_map_le L A n).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    (by simpa only [one_mul] using h n))

def scaleField (ell : ℝ) (hell : 0 < ell) (A : SmoothL2Field V) : SmoothL2Field V where
  field := scale ell A.field
  smooth := scale_contDiff ell A.field A.smooth
  integrable n := scale_jet_memLp ell hell A.field A.smooth n (A.integrable n)

@[simp] theorem scaleField_apply (ell : ℝ) (hell : 0 < ell) (A : SmoothL2Field V) (x : Space) :
    (scaleField ell hell A).field x = ell • A.field (ell⁻¹ • x) := rfl

theorem norm_jetLp_scale_le (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (A : SmoothL2Field V) (n : ℕ) :
    ‖(scaleField ell hell A).jetLp n‖ ≤ (ell⁻¹)^n*‖A.jetLp n‖ := by
  rw [norm_jetLp,norm_jetLp,
    toReal_eLpNorm ((scaleField ell hell A).integrable n).aestronglyMeasurable,
    toReal_eLpNorm (A.integrable n).aestronglyMeasurable]
  exact lpNorm_scale_jet_le ell hell hell1 A.field A.smooth n (A.integrable n)

theorem HasJetBound.scale {A : SmoothL2Field V} {C R : ℝ}
    (h : A.HasJetBound C R) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1) :
    (scaleField ell hell A).HasJetBound C (ell⁻¹*R) := by
  intro n
  exact (norm_jetLp_scale_le ell hell hell1 A n).trans
    ((mul_le_mul_of_nonneg_left (h n) (pow_nonneg (inv_nonneg.mpr hell.le) n)).trans_eq
      (by rw [mul_pow]; ring))

theorem scale_sup_bound (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (f : Space → V) (hf : ContDiff ℝ ∞ f) (B R : ℝ)
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (scale ell f) x‖ ≤ B*(ell⁻¹*R)^n*(n.factorial : ℝ)^2 := by
  rw [iteratedFDeriv_scale ell f hf,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ell*(ell⁻¹)^n)]
  have hscale : ell*(ell⁻¹)^n ≤ (ell⁻¹)^n := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hell1 (pow_nonneg (inv_nonneg.mpr hell.le) n)
  calc
    _ ≤ (ell⁻¹)^n*‖iteratedFDeriv ℝ n f (ell⁻¹ • x)‖ :=
      mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ ≤ (ell⁻¹)^n*(B*R^n*(n.factorial : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (hb n _) (pow_nonneg (inv_nonneg.mpr hell.le) n)
    _ = _ := by rw [mul_pow]; ring

end EulerLpTranslation.SmoothL2Field

namespace EulerPhysicalGraphGevrey

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerGraphPullback EulerCylinderGraphGevrey EulerLpTranslation EulerLpTranslation.SmoothL2Field
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (P : ℝ) [Fact (0 < P)] (f : LiftTangent → V)
  (hperiod : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)
  (hf : ContDiff ℝ ∞ f) (k : ℝ) (m : Vector3) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
  (hLp : ∀ n, MemLp (fun q => jetSeries P f q n) 2 (liftMeasure P))
  (hn : ∀ n, (eLpNorm (fun q => jetSeries P f q n) 2 (liftMeasure P)).toReal ≤
    C*R^n*(n.factorial : ℝ)^2)

def graphField : SmoothL2Field V where
  field := f ∘ graphMap k m
  smooth := hf.comp (graphMap k m).contDiff
  integrable n := (graph_Lp_bound P f hperiod hf k m C R hC hR hLp hn n).1

theorem graphField_bound :
    (graphField P f hperiod hf k m C R hC hR hLp hn).HasJetBound
      (Real.sqrt (2/P+2*P)*C*(1+R)) (4*R*graphFactor k m) := by
  intro n
  rw [norm_jetLp]
  exact (graph_Lp_bound P f hperiod hf k m C R hC hR hLp hn n).2

def physicalField (ell : ℝ) (hell : 0 < ell) (L : V →L[ℝ] W) : SmoothL2Field W :=
  scaleField ell hell (mapField L (graphField P f hperiod hf k m C R hC hR hLp hn))

@[simp] theorem physicalField_apply (ell : ℝ) (hell : 0 < ell) (L : V →L[ℝ] W) (x : Vector3) :
    (physicalField P f hperiod hf k m C R hC hR hLp hn ell hell L).field x =
      ell • L (f (graphMap k m (ell⁻¹ • x))) := rfl

theorem physicalField_bound (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) :
    (physicalField P f hperiod hf k m C R hC hR hLp hn ell hell L).HasJetBound
      (Real.sqrt (2/P+2*P)*C*(1+R)) (ell⁻¹*(4*R*graphFactor k m)) :=
  ((graphField_bound P f hperiod hf k m C R hC hR hLp hn).map_contracting L hL).scale
    ell hell hell1

theorem physicalField_sup_bound (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (B S : ℝ)
    (hb : ∀ n z, ‖iteratedFDeriv ℝ n f z‖ ≤ B*S^n*(n.factorial : ℝ)^2)
    (n : ℕ) (x : Vector3) :
    ‖iteratedFDeriv ℝ n (physicalField P f hperiod hf k m C R hC hR hLp hn ell hell L).field x‖ ≤
      B*(ell⁻¹*(S*graphFactor k m))^n*(n.factorial : ℝ)^2 := by
  apply scale_sup_bound ell hell hell1 (L ∘ (f ∘ graphMap k m))
    (L.contDiff.comp (hf.comp (graphMap k m).contDiff)) B (S*graphFactor k m)
  intro j y
  have hp := L.norm_iteratedFDeriv_comp_left ((hf.comp (graphMap k m).contDiff).contDiffAt (x := y))
    (ENat.LEInfty.out : (j : WithTop ℕ∞) ≤ (∞ : ℕ∞ω))
  exact hp.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans
    (by simpa only [one_mul] using graph_sup_bound f hf k m B S hb j y))

end EulerPhysicalGraphGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# An actual global flow for a bounded, uniformly Lipschitz velocity

Existence is the proved global Picard theorem in `EulerPacketExistence`.
Uniqueness gives the two-time composition and inverse identities.  The
bounded velocity and Grönwall estimate will give joint continuity in both
times and the initial point.
-/

noncomputable section

open Set Function Metric
open scoped Topology NNReal

namespace EulerBoundedLipschitzFlow

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Data where
  velocity : ℝ → E → E
  continuous : Continuous (Function.uncurry velocity)
  lipschitzConstant : ℝ≥0
  lipschitz : ∀ t, LipschitzWith lipschitzConstant (velocity t)
  speedBound : ℝ≥0
  speed : ∀ t x, ‖velocity t x‖ ≤ speedBound

namespace Data

variable {E} [CompleteSpace E] (V : Data E)

theorem curve_exists (s : ℝ) (x : E) :
    ∃ α : ℝ → E, α s = x ∧ ∀ t, HasDerivAt α (V.velocity t (α t)) t := by
  have hc : Continuous (Function.uncurry (fun (t : ℝ) (y : E) => V.velocity (t+s) y)) :=
    V.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  obtain ⟨α, hα0, hα⟩ := EulerPacketExistence.exists_global_solution hc
    (fun t => V.lipschitz (t+s)) x
  refine ⟨fun t => α (t-s), by simpa using hα0, ?_⟩
  intro t
  have h := (hα (t-s)).scomp t ((hasDerivAt_id t).sub_const s)
  simpa only [Function.comp_def, id_eq, sub_add_cancel, one_smul] using h

def flow (s t : ℝ) (x : E) : E := (V.curve_exists s x).choose t

@[simp] theorem flow_initial (s : ℝ) (x : E) : V.flow s s x = x :=
  (V.curve_exists s x).choose_spec.1

theorem flow_hasDerivAt (s t : ℝ) (x : E) :
    HasDerivAt (fun r => V.flow s r x) (V.velocity t (V.flow s t x)) t :=
  (V.curve_exists s x).choose_spec.2 t

theorem flow_continuous_time (s : ℝ) (x : E) : Continuous (fun t => V.flow s t x) :=
  continuous_iff_continuousAt.mpr (fun t => (V.flow_hasDerivAt s t x).continuousAt)

theorem flow_unique (s : ℝ) (x : E) (α : ℝ → E)
    (hα : ∀ t, HasDerivAt α (V.velocity t (α t)) t) (hαs : α s = x) :
    α = fun t => V.flow s t x := by
  apply ODE_solution_unique_univ (v := V.velocity) (s := fun _ => Set.univ)
    (t₀ := s) (fun t => (V.lipschitz t).lipschitzOnWith)
    (fun t => ⟨hα t, Set.mem_univ _⟩)
    (fun t => ⟨V.flow_hasDerivAt s t x, Set.mem_univ _⟩)
  simpa only [V.flow_initial] using hαs

theorem flow_cocycle (r s t : ℝ) (x : E) :
    V.flow s t (V.flow r s x) = V.flow r t x := by
  have h := V.flow_unique s (V.flow r s x) (fun t => V.flow r t x)
    (fun t => V.flow_hasDerivAt r t x) rfl
  exact (congrFun h t).symm

@[simp] theorem flow_inverse (s t : ℝ) (x : E) :
    V.flow t s (V.flow s t x) = x := by
  rw [V.flow_cocycle, V.flow_initial]

theorem flow_lipschitz_time (s : ℝ) (x : E) :
    LipschitzWith V.speedBound (fun t => V.flow s t x) := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun t => (V.flow_hasDerivAt s t x).differentiableAt)
  intro t
  rw [(V.flow_hasDerivAt s t x).deriv]
  exact_mod_cast V.speed t (V.flow s t x)

omit [CompleteSpace E] in
/-- A two-sided Grönwall estimate for actual global trajectories. -/
theorem trajectory_distance (α β : ℝ → E)
    (hα : ∀ t, HasDerivAt α (V.velocity t (α t)) t)
    (hβ : ∀ t, HasDerivAt β (V.velocity t (β t)) t) (a b : ℝ) :
    dist (α b) (β b) ≤ dist (α a) (β a) * Real.exp (V.lipschitzConstant * |b-a|) := by
  have hαc : Continuous α := continuous_iff_continuousAt.mpr (fun t => (hα t).continuousAt)
  have hβc : Continuous β := continuous_iff_continuousAt.mpr (fun t => (hβ t).continuousAt)
  by_cases hab : a ≤ b
  · have h := dist_le_of_trajectories_ODE V.lipschitz hαc.continuousOn
      (fun t _ => (hα t).hasDerivWithinAt) hβc.continuousOn
      (fun t _ => (hβ t).hasDerivWithinAt) (le_refl (dist (α a) (β a))) b ⟨hab, le_rfl⟩
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using h
  · have hba : b ≤ a := le_of_not_ge hab
    have hlip (t : ℝ) : LipschitzWith V.lipschitzConstant
        (fun x => -V.velocity (-t) x) := (V.lipschitz (-t)).neg
    have hαr (t : ℝ) :
        HasDerivAt (fun r => α (-r)) (-V.velocity (-t) (α (-t))) t := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hα (-t)).scomp t (hasDerivAt_neg t)
    have hβr (t : ℝ) :
        HasDerivAt (fun r => β (-r)) (-V.velocity (-t) (β (-t))) t := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hβ (-t)).scomp t (hasDerivAt_neg t)
    have h := dist_le_of_trajectories_ODE hlip
      (hαc.comp continuous_neg).continuousOn (fun t _ => (hαr t).hasDerivWithinAt)
      (hβc.comp continuous_neg).continuousOn (fun t _ => (hβr t).hasDerivWithinAt)
      (le_refl (dist (α (-(-a))) (β (-(-a))))) (-b) ⟨by linarith, le_rfl⟩
    have he : -b - (-a) = |b-a| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hba)]
      ring
    simpa only [Function.comp_apply, neg_neg, he] using h

theorem flow_distance_initial (s t : ℝ) (x y : E) :
    dist (V.flow s t x) (V.flow s t y) ≤
      dist x y * Real.exp (V.lipschitzConstant * |t-s|) := by
  simpa only [V.flow_initial] using V.trajectory_distance
    (fun t => V.flow s t x) (fun t => V.flow s t y)
    (fun t => V.flow_hasDerivAt s t x) (fun t => V.flow_hasDerivAt s t y) s t

end Data

end EulerBoundedLipschitzFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual bounded Lipschitz flow is jointly continuous in both times
and the initial point. Reversing its two time arguments gives its genuine
continuous inverse, so each fixed-time map is a homeomorphism. -/

noncomputable section

open Set Function Metric
open scoped Topology NNReal

namespace EulerBoundedLipschitzFlow.Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : EulerBoundedLipschitzFlow.Data E)

theorem flow_distance (s t s₀ t₀ : ℝ) (x x₀ : E) :
    dist (V.flow s t x) (V.flow s₀ t₀ x₀) ≤
      (dist x x₀ + V.speedBound*|s-s₀|) *
        Real.exp (V.lipschitzConstant*|t-s|) + V.speedBound*|t-t₀| := by
  have hs : dist x₀ (V.flow s₀ s x₀) ≤ V.speedBound*|s-s₀| := by
    simpa only [V.flow_initial, Real.dist_eq, abs_sub_comm s₀ s] using
      (V.flow_lipschitz_time s₀ x₀).dist_le_mul s₀ s
  have hx : dist x (V.flow s₀ s x₀) ≤ dist x x₀ + V.speedBound*|s-s₀| :=
    (dist_triangle x x₀ (V.flow s₀ s x₀)).trans (add_le_add (le_refl _) hs)
  have hspace := V.flow_distance_initial s t x (V.flow s₀ s x₀)
  rw [V.flow_cocycle] at hspace
  have ht : dist (V.flow s₀ t x₀) (V.flow s₀ t₀ x₀) ≤ V.speedBound*|t-t₀| := by
    simpa only [Real.dist_eq] using (V.flow_lipschitz_time s₀ x₀).dist_le_mul t t₀
  calc
    _ ≤ dist (V.flow s t x) (V.flow s₀ t x₀) + dist (V.flow s₀ t x₀) (V.flow s₀ t₀ x₀) :=
      dist_triangle _ _ _
    _ ≤ dist x (V.flow s₀ s x₀) * Real.exp (V.lipschitzConstant*|t-s|) +
        V.speedBound*|t-t₀| := add_le_add hspace ht
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le) (le_refl _)

theorem flow_joint_continuous :
    Continuous (fun p : ℝ × (ℝ × E) => V.flow p.1 p.2.1 p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  apply tendsto_iff_dist_tendsto_zero.2
  have hc : Continuous (fun p : ℝ × (ℝ × E) =>
      (dist p.2.2 p₀.2.2 + V.speedBound*|p.1-p₀.1|) *
        Real.exp (V.lipschitzConstant*|p.2.1-p.1|) + V.speedBound*|p.2.1-p₀.2.1|) := by
    fun_prop
  apply squeeze_zero
    (f := fun p : ℝ × (ℝ × E) => dist (V.flow p.1 p.2.1 p.2.2)
      (V.flow p₀.1 p₀.2.1 p₀.2.2))
    (g := fun p : ℝ × (ℝ × E) =>
      (dist p.2.2 p₀.2.2 + V.speedBound*|p.1-p₀.1|) *
        Real.exp (V.lipschitzConstant*|p.2.1-p.1|) + V.speedBound*|p.2.1-p₀.2.1|)
    (fun _ => dist_nonneg)
    (fun p => V.flow_distance p.1 p.2.1 p₀.1 p₀.2.1 p.2.2 p₀.2.2)
  simpa only [dist_self, sub_self, abs_zero, mul_zero, add_zero, zero_mul] using
    hc.tendsto p₀

def flowHomeomorph (s t : ℝ) : E ≃ₜ E where
  toFun := V.flow s t
  invFun := V.flow t s
  left_inv := V.flow_inverse s t
  right_inv := V.flow_inverse t s
  continuous_toFun := V.flow_joint_continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  continuous_invFun := V.flow_joint_continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

def forward (t : ℝ) (x : E) : E := V.flow 0 t x

def backward (t : ℝ) (x : E) : E := V.flow t 0 x

@[simp] theorem backward_forward (t : ℝ) (x : E) :
    V.backward t (V.forward t x) = x := V.flow_inverse 0 t x

@[simp] theorem forward_backward (t : ℝ) (x : E) :
    V.forward t (V.backward t x) = x := V.flow_inverse t 0 x

@[simp] theorem forward_zero (x : E) : V.forward 0 x = x := V.flow_initial 0 x

@[simp] theorem backward_zero (x : E) : V.backward 0 x = x := V.flow_initial 0 x

theorem forward_hasDerivAt (t : ℝ) (x : E) :
    HasDerivAt (fun s => V.forward s x) (V.velocity t (V.forward t x)) t :=
  V.flow_hasDerivAt 0 t x

theorem forward_joint_continuous : Continuous (Function.uncurry V.forward) :=
  V.flow_joint_continuous.comp (continuous_const.prodMk continuous_id)

theorem backward_joint_continuous : Continuous (Function.uncurry V.backward) :=
  V.flow_joint_continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

theorem forward_displacement (t : ℝ) (x : E) :
    dist (V.forward t x) x ≤ V.speedBound*|t| := by
  simpa only [forward, V.flow_initial, Real.dist_eq, sub_zero] using
    (V.flow_lipschitz_time 0 x).dist_le_mul t 0

end EulerBoundedLipschitzFlow.Data
end
end EulerChunkUnit

section EulerChunkUnit

/-! A lifted flow tangent to the oscillating graph gives an actual
three-dimensional flow, with inverse and the projected differential
equation. Graph invariance follows from a conserved linear functional. -/

noncomputable section

namespace EulerGraphInvariantFlow

open Set InnerProductSpace ContinuousLinearMap EulerLiftedGradientSpace EulerMetricTransport

def graphLinear (k : ℝ) (m : Vector3) : Vector3 →L[ℝ] LiftTangent :=
  (ContinuousLinearMap.id ℝ Vector3).prod (k • toDual ℝ Vector3 m)

@[simp] theorem graphLinear_apply (k : ℝ) (m x : Vector3) :
    graphLinear k m x = (x,k*inner ℝ m x) := rfl

def graphConstraint (k : ℝ) (m : Vector3) : LiftTangent →L[ℝ] ℝ :=
  snd ℝ Vector3 ℝ - k • (toDual ℝ Vector3 m).comp (fst ℝ Vector3 ℝ)

@[simp] theorem graphConstraint_apply (k : ℝ) (m : Vector3) (z : LiftTangent) :
    graphConstraint k m z = z.2-k*inner ℝ m z.1 := rfl

@[simp] theorem graphConstraint_graph (k : ℝ) (m x : Vector3) :
    graphConstraint k m (graphLinear k m x)=0 := by simp

theorem graphConstraint_transport (k κ : ℝ) (hk : k*κ=1) (m v : Vector3) :
    graphConstraint k m (transportDirection κ m v)=0 := by
  change inner ℝ m v-k*inner ℝ m (κ • v)=0
  rw [inner_smul_right]
  simp only [← mul_assoc,hk,one_mul,sub_self]

variable (k : ℝ) (m : Vector3) (V : EulerBoundedLipschitzFlow.Data LiftTangent)
  (hV : ∀ t z, graphConstraint k m (V.velocity t z)=0)

include hV in
theorem graphConstraint_flow (s t : ℝ) (z : LiftTangent) :
    graphConstraint k m (V.flow s t z)=graphConstraint k m z := by
  have hd (r : ℝ) : HasDerivAt (fun q => graphConstraint k m (V.flow s q z)) 0 r := by
    have h := (graphConstraint k m).hasFDerivAt.comp_hasDerivAt r (V.flow_hasDerivAt s r z)
    rw [hV] at h
    convert! h using 1
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t s
  simpa only [V.flow_initial] using he

def graphFlow (s t : ℝ) (x : Vector3) : Vector3 := (V.flow s t (graphLinear k m x)).1

include hV in
theorem graphFlow_invariant (s t : ℝ) (x : Vector3) :
    V.flow s t (graphLinear k m x)=graphLinear k m (graphFlow k m V s t x) := by
  have he := graphConstraint_flow k m V hV s t (graphLinear k m x)
  rw [graphConstraint_graph,graphConstraint_apply,sub_eq_zero] at he
  apply Prod.ext
  · rfl
  · exact he

@[simp] theorem graphFlow_initial (s : ℝ) (x : Vector3) : graphFlow k m V s s x=x := by
  simp [graphFlow]

include hV in
theorem graphFlow_inverse (s t : ℝ) (x : Vector3) :
    graphFlow k m V t s (graphFlow k m V s t x)=x := by
  change (V.flow t s (graphLinear k m (graphFlow k m V s t x))).1=x
  rw [← graphFlow_invariant k m V hV,V.flow_inverse]
  rfl

include hV in
theorem graphFlow_hasDerivAt (s t : ℝ) (x : Vector3) :
    HasDerivAt (fun r => graphFlow k m V s r x)
      (V.velocity t (graphLinear k m (graphFlow k m V s t x))).1 t := by
  have hd := (V.flow_hasDerivAt s t (graphLinear k m x)).fst
  rwa [graphFlow_invariant k m V hV] at hd

theorem graphFlow_continuous (s t : ℝ) : Continuous (graphFlow k m V s t) :=
  continuous_fst.comp ((V.flowHomeomorph s t).continuous.comp (graphLinear k m).continuous)

theorem graphFlow_forward_joint_continuous :
    Continuous (fun r : ℝ × Vector3 => graphFlow k m V 0 r.1 r.2) :=
  continuous_fst.comp (V.forward_joint_continuous.comp
    (continuous_fst.prodMk ((graphLinear k m).continuous.comp continuous_snd)))

theorem graphFlow_backward_joint_continuous :
    Continuous (fun r : ℝ × Vector3 => graphFlow k m V r.1 0 r.2) :=
  continuous_fst.comp (V.backward_joint_continuous.comp
    (continuous_fst.prodMk ((graphLinear k m).continuous.comp continuous_snd)))

end EulerGraphInvariantFlow
end
end EulerChunkUnit


