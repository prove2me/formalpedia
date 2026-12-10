-- Prove2me | Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
-- name    : EulerChunk3641_004
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T02:58:00.237632+00:00
-- url     : https://prove2.me/theorems/4e05e4eb-49a0-5a9b-b09c-7a510b1a9567
-- title:
--   Euler blowup chunk 4 (#3641)
-- statement:
--   Chunk 4 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend

section EulerChunkUnit

/-! Closed graphs of the genuine strong cylinder translation derivatives. -/

noncomputable section

namespace EulerClosedTranslationGraph

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderMollifier
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- A covering-space direction gives an additive one-parameter cylinder translation. -/
theorem translationPath_add (a : LiftTangent) (s t : ℝ) :
    translationPath period a (s + t) = translationPath period a s + translationPath period a t := by
  ext <;> simp [translationPath, coveringMap, add_smul]

/-- Strong differentiation of a translation orbit at zero determines its derivative everywhere. -/
theorem translation_hasDerivAt_all (a : LiftTangent) (f g : LiftL2 period)
    (h : HasDerivAt (fun s => translation period (translationPath period a s) f) g 0) (t : ℝ) :
    HasDerivAt (fun s => translation period (translationPath period a s) f)
      (translation period (translationPath period a t) g) t := by
  have hshift : HasDerivAt
      (fun s => translation period (translationPath period a t)
        (translation period (translationPath period a s) f))
      (translation period (translationPath period a t) g) 0 :=
    (translation period (translationPath period a t)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  have hd := hshift.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
  have hshape : (fun s => translation period (translationPath period a t)
      (translation period (translationPath period a (s - t)) f)) =
      fun s => translation period (translationPath period a s) f := by
    funext s
    rw [translation_add, ← translationPath_add]
    rw [show t + (s - t) = s by ring]
  simpa only [Function.comp_def, id_eq, hshape, one_smul] using hd

/-- Convergence of L² fields gives uniform convergence of their entire isometric translation orbits. -/
theorem translation_orbits_tendstoUniformly {ι : Type*} {l : Filter ι}
    (a : LiftTangent) (f : ι → LiftL2 period) (g : LiftL2 period)
    (hf : Filter.Tendsto f l (𝓝 g)) :
    TendstoUniformly (fun n t => translation period (translationPath period a t) (f n))
      (fun t => translation period (translationPath period a t) g) l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have he := hf.eventually (Metric.ball_mem_nhds g hε)
  filter_upwards [he] with n hn t
  rw [(translation period (translationPath period a t)).dist_map]
  simpa only [Metric.mem_ball, dist_comm] using hn

/-- The graph of one genuine strong L² translation derivative, as a linear subspace. -/
def translationDerivativeGraph (a : LiftTangent) : Submodule ℝ (LiftL2 period × LiftL2 period) where
  carrier := {p | HasDerivAt (fun t => translation period (translationPath period a t) p.1) p.2 0}
  zero_mem' := by
    change HasDerivAt (fun t => translation period (translationPath period a t) 0) 0 0
    simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : LiftL2 period)
  add_mem' := by
    intro p q hp hq
    change HasDerivAt (fun t => translation period (translationPath period a t) (p.1 + q.1)) (p.2 + q.2) 0
    simpa only [map_add] using hp.fun_add hq
  smul_mem' := by
    intro r p hp
    change HasDerivAt (fun t => translation period (translationPath period a t) (r • p.1)) (r • p.2) 0
    simpa only [map_smul, Pi.smul_def] using hp.const_smul r

/-- The strong translation derivative is a closed operator on the actual cylinder L² space. -/
theorem translationDerivativeGraph_closed (a : LiftTangent) :
    IsClosed (translationDerivativeGraph period a : Set (LiftL2 period × LiftL2 period)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro v p hv hvp
  have hfst : Filter.Tendsto (fun n => (v n).1) Filter.atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hvp
  have hsnd : Filter.Tendsto (fun n => (v n).2) Filter.atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hvp
  have hder : ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℝ,
      HasDerivAt (fun s => translation period (translationPath period a s) (v n).1)
        (translation period (translationPath period a t) (v n).2) t :=
    Filter.Eventually.of_forall (fun n t => translation_hasDerivAt_all period a (v n).1 (v n).2 (hv n) t)
  have hlim := hasDerivAt_of_tendstoUniformly
    (translation_orbits_tendstoUniformly period a (fun n => (v n).2) p.2 hsnd) hder
    (fun t => (translation period (translationPath period a t)).continuous.continuousAt.tendsto.comp hfst) 0
  change HasDerivAt (fun t => translation period (translationPath period a t) p.1) p.2 0
  simpa only [translationPath_zero, translation_zero] using hlim

end EulerClosedTranslationGraph
end
end EulerChunkUnit

section EulerChunkUnit

/-! A complete cylinder Sobolev space constructed from closed graphs of actual L² derivatives. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerClosedTranslationGraph
open scoped Topology

/-- A coordinate derivative word of length at most the Sobolev order. -/
abbrev SobolevWord (q : ℕ) := Σ n : Fin (q + 1), Fin n.val → Fin 4

/-- An edge joining a derivative word to one further coordinate derivative. -/
abbrev SobolevEdge (q : ℕ) := Σ n : Fin q, (Fin n.val → Fin 4) × Fin 4

/-- The empty derivative word. -/
def emptyWord (q : ℕ) : SobolevWord q := ⟨⟨0, Nat.zero_lt_succ q⟩, Fin.elim0⟩

/-- The lower endpoint of a derivative edge. -/
def edgeParent {q : ℕ} (e : SobolevEdge q) : SobolevWord q :=
  ⟨⟨e.1.val, Nat.lt_succ_of_lt e.1.isLt⟩, e.2.1⟩

/-- The upper endpoint obtained by prepending one derivative direction. -/
def edgeChild {q : ℕ} (e : SobolevEdge q) : SobolevWord q :=
  ⟨⟨e.1.val + 1, Nat.succ_lt_succ e.1.isLt⟩, Fin.cons e.2.2 e.2.1⟩

variable (period : ℝ) [Fact (0 < period)]

/-- The closed graph of the actual strong translation derivative. -/
def closedDerivativeGraph (a : LiftTangent) : ClosedSubmodule ℝ (LiftL2 period × LiftL2 period) where
  toSubmodule := translationDerivativeGraph period a
  isClosed' := translationDerivativeGraph_closed period a

/-- Evaluation of the two endpoints of a derivative edge is continuous linear. -/
def edgeEvaluation {q : ℕ} (e : SobolevEdge q) :
    (SobolevWord q → LiftL2 period) →L[ℝ] (LiftL2 period × LiftL2 period) :=
  (ContinuousLinearMap.proj (edgeParent e)).prod (ContinuousLinearMap.proj (edgeChild e))

/-- The closed linear space of finite arrays satisfying every genuine derivative compatibility. -/
def sobolevSubspace (q : ℕ) : ClosedSubmodule ℝ (SobolevWord q → LiftL2 period) :=
  ⨅ e : SobolevEdge q,
    (closedDerivativeGraph period (standardDirection e.2.2)).comap (edgeEvaluation period e)

/-- The actual cylinder Sobolev space, with the complete finite-array norm. -/
abbrev SobolevSpace (q : ℕ) := sobolevSubspace period q

/-- The Sobolev norm is the norm inherited from the underlying submodule of derivative arrays. -/
instance sobolevNormedAddCommGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) :=
  inferInstanceAs (NormedAddCommGroup (sobolevSubspace period q).toSubmodule)

/-- Scalar multiplication uses the same inherited norm as the derivative array. -/
instance sobolevNormedSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) :=
  inferInstanceAs (NormedSpace ℝ (sobolevSubspace period q).toSubmodule)

/-- Completeness follows from closedness of the derivative graphs in a finite product of L² spaces. -/
theorem sobolev_complete (q : ℕ) : CompleteSpace (SobolevSpace period q) := inferInstance

/-- The underlying L² field of a Sobolev derivative array. -/
def value {q : ℕ} (u : SobolevSpace period q) : LiftL2 period := u.val (emptyWord q)

/-- A valid derivative word in the array. -/
def word {q n : ℕ} (u : SobolevSpace period q) (hn : n ≤ q) (w : Fin n → Fin 4) : LiftL2 period :=
  u.val ⟨⟨n, Nat.lt_succ_of_le hn⟩, w⟩

/-- The defining compatibility is a genuine strong derivative of an L² translation orbit. -/
theorem word_hasDerivAt {q n : ℕ} (u : SobolevSpace period q) (hn : n < q)
    (w : Fin n → Fin 4) (i : Fin 4) :
    HasDerivAt (fun t => translation period (translationPath period (standardDirection i) t)
      (word period u hn.le w)) (word period u (Nat.succ_le_of_lt hn) (Fin.cons i w)) 0 := by
  have h := (ClosedSubmodule.mem_iInf.mp u.property) (⟨⟨n, hn⟩, w, i⟩ : SobolevEdge q)
  exact h

/-- Every finite strong derivative jet defines an element of the complete Sobolev space. -/
def ofJet {q : ℕ} {f : LiftL2 period} (J : SpatialJet period standardDirection q f) :
    SobolevSpace period q := by
  refine ⟨fun w => J.word w.2, ?_⟩
  apply ClosedSubmodule.mem_iInf.mpr
  intro e
  exact J.word_hasDerivAt e.1.isLt e.2.1 e.2.2

/-- The underlying field of the array constructed from a jet is unchanged. -/
@[simp]
theorem value_ofJet {q : ℕ} {f : LiftL2 period} (J : SpatialJet period standardDirection q f) :
    value period (ofJet period J) = f := by simp [value, ofJet, emptyWord]

/-- Every compatible array has a genuine jet of any remaining depth at every word. -/
theorem word_has_jet {q : ℕ} (u : SobolevSpace period q) (r n : ℕ)
    (h : n + r ≤ q) (w : Fin n → Fin 4) :
    Nonempty (SpatialJet period standardDirection r (word period u (by omega) w)) := by
  induction r generalizing n with
  | zero => exact ⟨.zero _⟩
  | succ r ih =>
    have hn : n < q := by omega
    refine ⟨.succ (fun i => word period u (by omega) (Fin.cons i w))
      (fun i => Classical.choice (ih (n + 1) (by omega) (Fin.cons i w))) ?_⟩
    intro i
    exact word_hasDerivAt period u hn w i

/-- A genuine full-depth strong derivative jet reconstructed from a Sobolev array. -/
def toJet {q : ℕ} (u : SobolevSpace period q) : SpatialJet period standardDirection q (value period u) :=
  Classical.choice (word_has_jet period u q 0 (by omega) Fin.elim0)

/-- Any genuine jet with the correct underlying field agrees with every array coordinate. -/
theorem jet_word_eq {q n : ℕ} (u : SobolevSpace period q)
    (J : SpatialJet period standardDirection q (value period u))
    (hn : n ≤ q) (w : Fin n → Fin 4) : J.word w = word period u hn w := by
  induction n with
  | zero =>
    rw [SpatialJet.word_zero]
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    rfl
  | succ n ih =>
    have hJ := J.word_hasDerivAt (by omega : n < q) (Fin.tail w) (w 0)
    have hu := word_hasDerivAt period u (by omega : n < q) (Fin.tail w) (w 0)
    rw [ih (by omega) (Fin.tail w)] at hJ
    simpa only [Fin.cons_self_tail] using hJ.unique hu

/-- Reconstructing a jet preserves each genuine derivative coordinate. -/
theorem toJet_word {q n : ℕ} (u : SobolevSpace period q) (hn : n ≤ q) (w : Fin n → Fin 4) :
    (toJet period u).word w = word period u hn w := jet_word_eq period u _ hn w

/-- A Sobolev array is uniquely determined by its underlying L² field. -/
theorem value_injective {q : ℕ} : Function.Injective (value period : SobolevSpace period q → LiftL2 period) := by
  intro u v huv
  apply Subtype.ext
  funext w
  have h := EulerPressureJetIdentities.SpatialJet.word_unique
    (toJet period u) (toJet period v) huv (Nat.le_of_lt_succ w.1.isLt)
      (Nat.le_of_lt_succ w.1.isLt) w.2
  rw [toJet_word period u (Nat.le_of_lt_succ w.1.isLt),
    toJet_word period v (Nat.le_of_lt_succ w.1.isLt)] at h
  exact h

/-- Reconstructing a jet and then its array is the identity. -/
@[simp]
theorem ofJet_toJet {q : ℕ} (u : SobolevSpace period q) : ofJet period (toJet period u) = u := by
  apply value_injective period
  exact value_ofJet period (toJet period u)

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Continuous operators and exact norm comparisons on the actual complete cylinder Sobolev spaces. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderMollifier
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The continuous inclusion of the Sobolev space into its finite derivative array. -/
def arrayOperator (q : ℕ) : SobolevSpace period q →L[ℝ] (SobolevWord q → LiftL2 period) :=
  (sobolevSubspace period q).toSubmodule.subtypeL

/-- Continuous evaluation of the underlying L² field. -/
def valueOperator (q : ℕ) : SobolevSpace period q →L[ℝ] LiftL2 period :=
  (ContinuousLinearMap.proj (emptyWord q)).comp (arrayOperator period q)

/-- Continuous evaluation of one actual derivative coordinate. -/
def wordOperator {q : ℕ} (w : SobolevWord q) : SobolevSpace period q →L[ℝ] LiftL2 period :=
  (ContinuousLinearMap.proj w).comp (arrayOperator period q)

/-- The L² norm of each genuine derivative is bounded by the complete Sobolev norm. -/
theorem word_norm_le {q : ℕ} (u : SobolevSpace period q) (w : SobolevWord q) : ‖u.val w‖ ≤ ‖u‖ :=
  norm_le_pi_norm u.val w

/-- The underlying L² evaluation is contractive. -/
theorem value_norm_le {q : ℕ} (u : SobolevSpace period q) : ‖value period u‖ ≤ ‖u‖ :=
  word_norm_le period u (emptyWord q)

/-- The sum of actual derivative norms, in the source's Sobolev convention. -/
def sumNorm {q : ℕ} (u : SobolevSpace period q) : ℝ := ∑ w : SobolevWord q, ‖u.val w‖

/-- The complete-array norm is bounded by the source's derivative sum. -/
theorem norm_le_sumNorm {q : ℕ} (u : SobolevSpace period q) : ‖u‖ ≤ sumNorm period u := by
  change ‖u.val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
  intro w
  exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ w)

/-- The source's derivative sum is bounded by a fixed Sobolev-order multiple of the complete norm. -/
theorem sumNorm_le_card_norm {q : ℕ} (u : SobolevSpace period q) :
    sumNorm period u ≤ (Fintype.card (SobolevWord q) : ℝ) * ‖u‖ := by
  change (∑ w : SobolevWord q, ‖u.val w‖) ≤
    (Fintype.card (SobolevWord q) : ℝ) * ‖u.val‖
  simpa only [nsmul_eq_mul] using Pi.sum_norm_apply_le_norm u.val

/-- The derivative sum is exactly the norm of the reconstructed genuine strong jet. -/
theorem sumNorm_eq_jet {q : ℕ} (u : SobolevSpace period q) :
    sumNorm period u = (toJet period u).sobolevNorm := by
  rw [SpatialJet.sobolevNorm_eq_sum_words]
  unfold sumNorm
  simp only [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range
    (fun n => ∑ w : Fin n → Fin 4, ‖(toJet period u).word w‖) (q + 1)]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro w _
  rw [toJet_word period u (Nat.le_of_lt_succ n.isLt)]
  rfl

/-- A translation-commuting L² operator acts on every actual derivative coordinate. -/
def liftOperator (q : ℕ) (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f)) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  ((ContinuousLinearMap.pi (fun w : SobolevWord q => A.comp (ContinuousLinearMap.proj w))).comp
    (arrayOperator period q)).codRestrict (sobolevSubspace period q).toSubmodule (by
      intro u
      apply ClosedSubmodule.mem_iInf.mpr
      intro e
      have hd := A.hasFDerivAt.comp_hasDerivAt 0
        (word_hasDerivAt period u e.1.isLt e.2.1 e.2.2)
      change HasDerivAt (fun t => translation period
        (translationPath period (standardDirection e.2.2) t) (A (u.val (edgeParent e))))
        (A (u.val (edgeChild e))) 0
      simpa only [Function.comp_def, hA, word, edgeParent, edgeChild] using hd)

/-- A lifted operator applies the same L² operator to each derivative coordinate. -/
@[simp]
theorem liftOperator_apply {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) (w : SobolevWord q) :
    (liftOperator period q A hA u).val w = A (u.val w) := rfl

/-- The lifted Sobolev operator has the same uniform bound as its L² action. -/
theorem liftOperator_bound {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) : ‖liftOperator period q A hA u‖ ≤ ‖A‖ * ‖u‖ := by
  change ‖(liftOperator period q A hA u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
  intro w
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (word_norm_le period u w) (norm_nonneg A))

/-- The operator norm bound for an operator lifted to the complete Sobolev space. -/
theorem norm_liftOperator_le (q : ℕ) (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f)) :
    ‖liftOperator period q A hA‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (liftOperator_bound period A hA)

/-- The action on the underlying field is exactly the original L² operator. -/
@[simp]
theorem value_liftOperator {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) : value period (liftOperator period q A hA u) = A (value period u) := rfl

/-- Translations commute in the cylinder's additive group. -/
theorem translations_commute (a b : LiftDomain period) (f : LiftL2 period) :
    translation period a (translation period b f) = translation period b (translation period a f) := by
  rw [translation_add, translation_add, add_comm a b]

/-- Actual cylinder translation as a bounded operator on the complete Sobolev space. -/
def sobolevTranslation (q : ℕ) (a : LiftDomain period) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (translation period a).toContinuousLinearMap (translations_commute period a)

/-- Cylinder translation preserves the complete Sobolev norm exactly. -/
theorem sobolevTranslation_norm {q : ℕ} (a : LiftDomain period) (u : SobolevSpace period q) :
    ‖sobolevTranslation period q a u‖ = ‖u‖ := by
  apply le_antisymm
  · change ‖(sobolevTranslation period q a u).val‖ ≤ ‖u.val‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg u.val)).mpr
    intro w
    change ‖translation period a (u.val w)‖ ≤ ‖u.val‖
    rw [(translation period a).norm_map]
    exact norm_le_pi_norm u.val w
  · change ‖u.val‖ ≤ ‖(sobolevTranslation period q a u).val‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro w
    have h := norm_le_pi_norm (sobolevTranslation period q a u).val w
    change ‖translation period a (u.val w)‖ ≤ _ at h
    simpa only [(translation period a).norm_map] using h

/-- The translation action is strongly continuous in the complete Sobolev topology. -/
theorem sobolevTranslation_continuous {q : ℕ} (u : SobolevSpace period q) :
    Continuous (fun a => sobolevTranslation period q a u) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  exact translation_continuous period (u.val w)

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Smooth mollifications are dense in every actual complete cylinder Sobolev space. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open MeasureTheory EulerLiftedGradientSpace EulerMetricTransport EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderMollifier EulerMollifierRepresentative
open scoped Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Actual smooth convolution lifted to the complete Sobolev space. -/
def sobolevMollifier (q n : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (mollifierOperator period n)
    (fun a f => (mollify_translation period n a f).symm)

/-- Every derivative coordinate is mollified by the same actual convolution. -/
@[simp]
theorem sobolevMollifier_apply {q : ℕ} (n : ℕ) (u : SobolevSpace period q) (w : SobolevWord q) :
    (sobolevMollifier period q n u).val w = mollify period n (u.val w) := rfl

/-- The smooth convolution is contractive in every complete Sobolev norm. -/
theorem sobolevMollifier_bound {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    ‖sobolevMollifier period q n u‖ ≤ ‖u‖ := by
  exact (liftOperator_bound period (mollifierOperator period n) _ u).trans
    ((mul_le_mul_of_nonneg_right (mollifierOperator_norm_le period n) (norm_nonneg u)).trans_eq (one_mul _))

/-- The same genuine smooth convolutions converge in the complete Sobolev topology. -/
theorem sobolevMollifier_tendsto {q : ℕ} (u : SobolevSpace period q) :
    Filter.Tendsto (fun n => sobolevMollifier period q n u) Filter.atTop (𝓝 u) := by
  rw [tendsto_subtype_rng]
  apply tendsto_pi_nhds.mpr
  intro w
  exact mollify_tendsto period (u.val w)

/-- Every Sobolev mollification has the concrete smooth convolution as an almost-everywhere representative. -/
theorem sobolevMollifier_representative {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    (value period (sobolevMollifier period q n u) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      smoothMollifier period n (value period u) :=
  mollify_ae_smoothMollifier period n (value period u)

/-- The smooth representative of a Sobolev mollifier has exactly the expected classical derivative coordinates. -/
theorem sobolevMollifier_word_ae {q k : ℕ} (hk : k ≤ q) (n : ℕ) (u : SobolevSpace period q)
    (w : Fin k → Fin 4) :
    (word period (sobolevMollifier period q n u) hk w : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      iteratedFieldDerivative period w (smoothMollifier period n (value period u)) := by
  have h := smoothMollifier_word_ae period hk (value period u) (toJet period u) n w
  rw [toJet_word period u hk] at h
  exact h

/-- Fields with actual smooth cylinder representatives are dense in the complete Sobolev space. -/
theorem smooth_representatives_dense (q : ℕ) :
    Dense {u : SobolevSpace period q | ∃ g : LiftDomain period → Vector3,
      (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g ∧
        ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)} := by
  intro u
  apply mem_closure_of_tendsto (sobolevMollifier_tendsto period u)
  exact Filter.Eventually.of_forall fun n =>
    ⟨smoothMollifier period n (value period u), sobolevMollifier_representative period n u,
      smoothMollifier_smooth period n (value period u)⟩

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine L∞ control of finite-order cylinder Sobolev fields, obtained by smooth density. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open MeasureTheory EulerLiftedGradientSpace EulerMetricTransport EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderMollifier EulerMollifierRepresentative EulerStrongSmoothJet
  EulerVectorCylinder
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A fixed-order embedding constant for the complete finite-array Sobolev norm. -/
def sobolevEmbeddingConstant (q : ℕ) : ℝ :=
  (3 * cylinderEmbeddingConstant period) * (Fintype.card (SobolevWord q) : ℝ)

theorem sobolevEmbeddingConstant_nonneg (q : ℕ) : 0 ≤ sobolevEmbeddingConstant period q :=
  mul_nonneg (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)) (Nat.cast_nonneg _)

/-- Every actual smooth mollification has the same uniform pointwise Sobolev bound. -/
theorem mollifier_pointwise_bound {q : ℕ} (hq : 3 ≤ q) (n : ℕ) (u : SobolevSpace period q)
    (x : LiftDomain period) :
    ‖smoothMollifier period n (value period u) x‖ ≤ sobolevEmbeddingConstant period q * ‖u‖ := by
  let un := sobolevMollifier period q n u
  let f := smoothMollifier period n (value period u)
  have hf := smoothMollifier_smooth period n (value period u)
  have hrep : (value period un : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f :=
    sobolevMollifier_representative period n u
  have hL2 : ∀ j ≤ 3, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period) :=
    fun j hj w => jet_classical_memLp period (by omega) (value period un) (toJet period un) w f hrep hf
  have hnorm : liftSobolevNorm period q f = sumNorm period un := by
    rw [sumNorm_eq_jet]
    exact (jet_sobolevNorm_eq period (value period un) (toJet period un) f hrep hf).symm
  calc
    _ ≤ (3 * cylinderEmbeddingConstant period) * liftSobolevNorm period 3 f := by
      simpa only [Nat.cast_ofNat] using vector_cylinder_pointwise_le_H3 period 3 f hf hL2 x
    _ ≤ (3 * cylinderEmbeddingConstant period) * liftSobolevNorm period q f :=
      mul_le_mul_of_nonneg_left (liftSobolevNorm_mono period hq f)
        (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
    _ = (3 * cylinderEmbeddingConstant period) * sumNorm period un := by rw [hnorm]
    _ ≤ (3 * cylinderEmbeddingConstant period) * ((Fintype.card (SobolevWord q) : ℝ) * ‖un‖) :=
      mul_le_mul_of_nonneg_left (sumNorm_le_card_norm period un)
        (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
    _ ≤ (3 * cylinderEmbeddingConstant period) * ((Fintype.card (SobolevWord q) : ℝ) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sobolevMollifier_bound period n u) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
    _ = _ := (mul_assoc ..).symm

/-- Every actual Hq field, q≥3, has an almost-everywhere bounded L² representative. -/
theorem value_ae_bound {q : ℕ} (hq : 3 ≤ q) (u : SobolevSpace period q) :
    ∀ᵐ x ∂liftMeasure period, ‖value period u x‖ ≤ sobolevEmbeddingConstant period q * ‖u‖ := by
  obtain ⟨ns, _hns, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (mollify_tendsto period (value period u))).exists_seq_tendsto_ae'
  have hreps : ∀ᵐ x ∂liftMeasure period, ∀ n : ℕ,
      mollify period (ns n) (value period u) x = smoothMollifier period (ns n) (value period u) x :=
    ae_all_iff.mpr (fun n => mollify_ae_smoothMollifier period (ns n) (value period u))
  filter_upwards [hlim, hreps] with x hx hrep
  apply le_of_tendsto hx.norm
  exact Filter.Eventually.of_forall (fun n => by
    rw [hrep n]
    exact mollifier_pointwise_bound period hq (ns n) u x)

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual coordinate derivatives and truncations between the complete cylinder Sobolev spaces. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
open scoped Topology

/-- An old word viewed in the next Sobolev order. -/
def truncateIndex {q : ℕ} (w : SobolevWord q) : SobolevWord (q + 1) :=
  ⟨⟨w.1.val, Nat.lt_succ_of_lt w.1.isLt⟩, w.2⟩

/-- Appending a direction indexes a derivative of the corresponding underlying derivative field. -/
def derivativeIndex {q : ℕ} (i : Fin 4) (w : SobolevWord q) : SobolevWord (q + 1) :=
  ⟨⟨w.1.val + 1, Nat.succ_lt_succ w.1.isLt⟩, Fin.snoc w.2 i⟩

variable (period : ℝ) [Fact (0 < period)]

/-- Continuous truncation forgets the highest derivative level. -/
def truncateOperator (q : ℕ) : SobolevSpace period (q + 1) →L[ℝ] SobolevSpace period q :=
  ((ContinuousLinearMap.pi (fun w : SobolevWord q =>
    ContinuousLinearMap.proj (truncateIndex w))).comp (arrayOperator period (q + 1))).codRestrict
    (sobolevSubspace period q).toSubmodule (by
      intro u
      apply ClosedSubmodule.mem_iInf.mpr
      intro e
      exact word_hasDerivAt period u (Nat.lt_succ_of_lt e.1.isLt) e.2.1 e.2.2)

/-- A coordinate derivative is a bounded map from H^(q+1) to H^q. -/
def derivativeOperator (q : ℕ) (i : Fin 4) :
    SobolevSpace period (q + 1) →L[ℝ] SobolevSpace period q :=
  ((ContinuousLinearMap.pi (fun w : SobolevWord q =>
    ContinuousLinearMap.proj (derivativeIndex i w))).comp (arrayOperator period (q + 1))).codRestrict
    (sobolevSubspace period q).toSubmodule (by
      intro u
      apply ClosedSubmodule.mem_iInf.mpr
      intro e
      have hd := word_hasDerivAt period u (Nat.succ_lt_succ e.1.isLt) (Fin.snoc e.2.1 i) e.2.2
      change HasDerivAt (fun t => translation period
        (translationPath period (standardDirection e.2.2) t)
        (u.val (derivativeIndex i (edgeParent e))))
        (u.val (derivativeIndex i (edgeChild e))) 0
      simpa only [word, derivativeIndex, edgeParent, edgeChild, Fin.cons_snoc_eq_snoc_cons] using hd)

/-- Truncation acts by the literal inclusion of derivative-word coordinates. -/
@[simp]
theorem truncateOperator_apply {q : ℕ} (u : SobolevSpace period (q + 1)) (w : SobolevWord q) :
    (truncateOperator period q u).val w = u.val (truncateIndex w) := rfl

/-- A derivative acts by appending its direction to each word. -/
@[simp]
theorem derivativeOperator_apply {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1))
    (w : SobolevWord q) :
    (derivativeOperator period q i u).val w = u.val (derivativeIndex i w) := rfl

/-- Truncation is contractive in the complete derivative-array norm. -/
theorem truncateOperator_bound {q : ℕ} (u : SobolevSpace period (q + 1)) :
    ‖truncateOperator period q u‖ ≤ ‖u‖ := by
  change ‖(truncateOperator period q u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro w
  exact word_norm_le period u (truncateIndex w)

/-- One coordinate derivative has operator bound one between successive Sobolev levels. -/
theorem derivativeOperator_bound {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1)) :
    ‖derivativeOperator period q i u‖ ≤ ‖u‖ := by
  change ‖(derivativeOperator period q i u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro w
  exact word_norm_le period u (derivativeIndex i w)

/-- Truncation leaves the underlying L² field unchanged. -/
@[simp]
theorem value_truncateOperator {q : ℕ} (u : SobolevSpace period (q + 1)) :
    value period (truncateOperator period q u) = value period u := rfl

/-- The derivative operator really differentiates the underlying L² translation orbit. -/
theorem derivativeOperator_hasDerivAt {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q + 1)) :
    HasDerivAt (fun t => translation period (translationPath period (standardDirection i) t)
      (value period u)) (value period (derivativeOperator period q i u)) 0 := by
  have hd := word_hasDerivAt period u (Nat.zero_lt_succ q) Fin.elim0 i
  have hw : Fin.cons i (Fin.elim0 : Fin 0 → Fin 4) =
      Fin.snoc (α := fun _ : Fin 1 => Fin 4) (Fin.elim0 : Fin 0 → Fin 4) i := by
    funext j
    fin_cases j
    rfl
  change HasDerivAt (fun t => translation period (translationPath period (standardDirection i) t)
    (u.val (emptyWord (q + 1)))) (u.val (derivativeIndex i (emptyWord q))) 0
  simpa only [word, emptyWord, derivativeIndex, hw] using hd

/-- Coordinate differentiation commutes with actual Sobolev translation. -/
theorem derivativeOperator_translation {q : ℕ} (i : Fin 4) (a : LiftDomain period)
    (u : SobolevSpace period (q + 1)) :
    derivativeOperator period q i (sobolevTranslation period (q + 1) a u) =
      sobolevTranslation period q a (derivativeOperator period q i u) := by
  apply Subtype.ext
  funext w
  rfl

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Translation is strongly differentiable in the actual Sobolev topology with one more derivative. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Differentiating cylinder translation in Hq costs precisely one Sobolev derivative. -/
theorem sobolevTranslation_hasDerivAt {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q+1)) :
    HasDerivAt (fun t => sobolevTranslation period q (translationPath period (standardDirection i) t)
      (truncateOperator period q u)) (derivativeOperator period q i u) 0 := by
  let f : ℝ → SobolevSpace period q := fun t =>
    sobolevTranslation period q (translationPath period (standardDirection i) t) (truncateOperator period q u)
  let d : SobolevWord q → LiftL2 period := fun w =>
    u.val ⟨⟨w.1.val+1, Nat.succ_lt_succ w.1.isLt⟩, Fin.cons i w.2⟩
  have hd : HasDerivAt (fun t => (f t).val) d 0 := by
    apply hasDerivAt_pi.mpr
    intro w
    exact word_hasDerivAt period u w.1.isLt w.2 i
  have hdmem : d ∈ sobolevSubspace period q := by
    apply (sobolevSubspace period q).isClosed.mem_of_tendsto hd.tendsto_slope
    apply Filter.Eventually.of_forall
    intro t
    change (t-0)⁻¹ • ((f t).val - (f 0).val) ∈ sobolevSubspace period q
    exact (sobolevSubspace period q).smul_mem _ ((sobolevSubspace period q).sub_mem (f t).property (f 0).property)
  let v : SobolevSpace period q := ⟨d, hdmem⟩
  have hv : HasDerivAt f v 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    rw [tendsto_subtype_rng]
    exact hd.tendsto_slope
  have hval : HasDerivAt (fun t => value period (f t)) (value period v) 0 :=
    (valueOperator period q).hasFDerivAt.comp_hasDerivAt 0 hv
  have he : v = derivativeOperator period q i u := by
    apply value_injective period
    exact hval.unique (derivativeOperator_hasDerivAt period i u)
  rw [he] at hv
  exact hv

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual pointwise multiplication as a bounded bilinear map Hq × L² → L². -/

noncomputable section

namespace EulerSobolevL2Product

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
  EulerCylinderSobolevSpace
open scoped Topology ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The actual scalar-vector product belongs to L² by the proved Sobolev embedding. -/
theorem scalarProduct_memLp {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (v : LiftL2 period) :
    MemLp (fun x => L (value period u x) • v x) 2 (liftMeasure period) := by
  apply (Lp.memLp v).of_le_mul (c := ‖L‖ * sobolevEmbeddingConstant period q * ‖u‖)
  · exact (L.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (value period u))).smul
      (Lp.aestronglyMeasurable v)
  · filter_upwards [value_ae_bound period hq u] with x hx
    rw [norm_smul]
    have hL := (L.le_opNorm (value period u x)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg L))
    exact (mul_le_mul_of_nonneg_right hL (norm_nonneg (v x))).trans_eq (by ring)

/-- The actual almost-everywhere scalar-vector product represented in cylinder L². -/
def scalarProduct {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (v : LiftL2 period) : LiftL2 period :=
  (scalarProduct_memLp period hq L u v).toLp (fun x => L (value period u x) • v x)

theorem scalarProduct_ae {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (v : LiftL2 period) :
    (scalarProduct period hq L u v : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      (fun x => L (value period u x) • v x) := (scalarProduct_memLp period hq L u v).coeFn_toLp

/-- The actual L² product has the quantitative bilinear bound. -/
theorem scalarProduct_norm {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (v : LiftL2 period) :
    ‖scalarProduct period hq L u v‖ ≤ (‖L‖ * sobolevEmbeddingConstant period q) * ‖u‖ * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarProduct_ae period hq L u v, value_ae_bound period hq u] with x hp hu
  rw [hp, norm_smul]
  exact (mul_le_mul_of_nonneg_right
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg L))) (norm_nonneg _)).trans_eq (by ring)

theorem scalarProduct_add_right {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (v w : LiftL2 period) :
    scalarProduct period hq L u (v+w) = scalarProduct period hq L u v + scalarProduct period hq L u w := by
  apply Lp.ext
  filter_upwards [scalarProduct_ae period hq L u (v+w), scalarProduct_ae period hq L u v,
    scalarProduct_ae period hq L u w, Lp.coeFn_add v w,
    Lp.coeFn_add (scalarProduct period hq L u v) (scalarProduct period hq L u w)] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1, h5, h2, h3, h4, smul_add]

theorem scalarProduct_smul_right {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (r : ℝ) (v : LiftL2 period) :
    scalarProduct period hq L u (r • v) = r • scalarProduct period hq L u v := by
  apply Lp.ext
  filter_upwards [scalarProduct_ae period hq L u (r • v), scalarProduct_ae period hq L u v,
    Lp.coeFn_smul r v, Lp.coeFn_smul r (scalarProduct period hq L u v)] with x h1 h2 h3 h4
  simp only [Pi.smul_apply] at h3 h4
  rw [h1, h4, h2, h3, smul_comm]

theorem scalarProduct_add_left {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u w : SobolevSpace period q) (v : LiftL2 period) :
    scalarProduct period hq L (u+w) v = scalarProduct period hq L u v + scalarProduct period hq L w v := by
  apply Lp.ext
  filter_upwards [scalarProduct_ae period hq L (u+w) v, scalarProduct_ae period hq L u v,
    scalarProduct_ae period hq L w v, Lp.coeFn_add (value period u) (value period w),
    Lp.coeFn_add (scalarProduct period hq L u v) (scalarProduct period hq L w v)] with x h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  change (value period (u+w)) x = value period u x + value period w x at h4
  rw [h1, h5, h2, h3, h4, map_add, add_smul]

theorem scalarProduct_smul_left {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (r : ℝ) (u : SobolevSpace period q) (v : LiftL2 period) :
    scalarProduct period hq L (r • u) v = r • scalarProduct period hq L u v := by
  apply Lp.ext
  filter_upwards [scalarProduct_ae period hq L (r • u) v, scalarProduct_ae period hq L u v,
    Lp.coeFn_smul r (value period u), Lp.coeFn_smul r (scalarProduct period hq L u v)] with x h1 h2 h3 h4
  simp only [Pi.smul_apply] at h3 h4
  change value period (r • u) x = r • value period u x at h3
  rw [h1, h4, h2, h3, map_smul, smul_assoc]

/-- Pointwise multiplication by an Hq scalar component is a bounded linear L² operator. -/
def scalarProductRight {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := scalarProduct period hq L u
      map_add' := scalarProduct_add_right period hq L u
      map_smul' := scalarProduct_smul_right period hq L u }
    ((‖L‖ * sobolevEmbeddingConstant period q) * ‖u‖)
    (scalarProduct_norm period hq L u)

theorem scalarProductRight_norm {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) :
    ‖scalarProductRight period hq L u‖ ≤ (‖L‖ * sobolevEmbeddingConstant period q) * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (norm_nonneg _) (sobolevEmbeddingConstant_nonneg period q)) (norm_nonneg _))
    (scalarProduct_norm period hq L u)

/-- Actual scalar-vector multiplication, as a continuous bilinear map on the complete spaces. -/
def scalarProductBilinear {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ) :
    SobolevSpace period q →L[ℝ] LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := scalarProductRight period hq L
      map_add' := by
        intro u w
        apply ContinuousLinearMap.ext
        intro v
        exact scalarProduct_add_left period hq L u w v
      map_smul' := by
        intro r u
        apply ContinuousLinearMap.ext
        intro v
        exact scalarProduct_smul_left period hq L r u v }
    (‖L‖ * sobolevEmbeddingConstant period q) (scalarProductRight_norm period hq L)

@[simp] theorem scalarProductBilinear_apply {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (v : LiftL2 period) :
    scalarProductBilinear period hq L u v = scalarProduct period hq L u v := rfl

/-- The actual product is equivariant under simultaneous cylinder translation. -/
theorem scalarProduct_translation {q : ℕ} (hq : 3 ≤ q) (L : Vector3 →L[ℝ] ℝ)
    (a : LiftDomain period) (u : SobolevSpace period q) (v : LiftL2 period) :
    scalarProduct period hq L (sobolevTranslation period q a u) (translation period a v) =
      translation period a (scalarProduct period hq L u v) := by
  apply Lp.ext
  have hp := (measurePreserving_translation period a).quasiMeasurePreserving.ae (scalarProduct_ae period hq L u v)
  filter_upwards [scalarProduct_ae period hq L (sobolevTranslation period q a u) (translation period a v),
    translation_ae period a (value period u), translation_ae period a v,
    translation_ae period a (scalarProduct period hq L u v), hp] with x h1 h2 h3 h4 h5
  change value period (sobolevTranslation period q a u) x = value period u (x+a) at h2
  rw [h1, h2, h3, h4, h5]

end EulerSobolevL2Product
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine restrictions between any two finite cylinder Sobolev orders. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
open scoped Topology

/-- The same derivative word at a larger Sobolev order. -/
def restrictIndex {p q : ℕ} (h : q ≤ p) (w : SobolevWord q) : SobolevWord p :=
  ⟨⟨w.1.val, Nat.lt_of_lt_of_le w.1.isLt (Nat.succ_le_succ h)⟩, w.2⟩

variable (period : ℝ) [Fact (0 < period)]

/-- Restriction is a bounded linear map between the actual complete Sobolev spaces. -/
def restrictOperator {p q : ℕ} (h : q ≤ p) : SobolevSpace period p →L[ℝ] SobolevSpace period q :=
  ((ContinuousLinearMap.pi (fun w : SobolevWord q =>
    ContinuousLinearMap.proj (restrictIndex h w))).comp (arrayOperator period p)).codRestrict
    (sobolevSubspace period q).toSubmodule (by
      intro u
      apply ClosedSubmodule.mem_iInf.mpr
      intro e
      exact word_hasDerivAt period u (Nat.lt_of_lt_of_le e.1.isLt h) e.2.1 e.2.2)

@[simp] theorem restrictOperator_apply {p q : ℕ} (h : q ≤ p) (u : SobolevSpace period p) (w : SobolevWord q) :
    (restrictOperator period h u).val w = u.val (restrictIndex h w) := rfl

@[simp] theorem value_restrictOperator {p q : ℕ} (h : q ≤ p) (u : SobolevSpace period p) :
    value period (restrictOperator period h u) = value period u := rfl

theorem restrictOperator_bound {p q : ℕ} (h : q ≤ p) (u : SobolevSpace period p) :
    ‖restrictOperator period h u‖ ≤ ‖u‖ := by
  change ‖(restrictOperator period h u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro w
  exact word_norm_le period u (restrictIndex h w)

@[simp] theorem restrictOperator_self {q : ℕ} (u : SobolevSpace period q) :
    restrictOperator period (le_refl q) u = u := by
  apply value_injective period
  rfl

@[simp] theorem restrictOperator_comp {p q r : ℕ} (hqp : q ≤ p) (hrq : r ≤ q) (u : SobolevSpace period p) :
    restrictOperator period hrq (restrictOperator period hqp u) = restrictOperator period (hrq.trans hqp) u := by
  apply value_injective period
  rfl

@[simp] theorem restrictOperator_truncate {p q : ℕ} (h : q ≤ p) (u : SobolevSpace period (p+1)) :
    restrictOperator period h (truncateOperator period p u) = restrictOperator period (by omega : q ≤ p+1) u := by
  apply value_injective period
  rfl

@[simp] theorem truncate_restrictOperator {p q : ℕ} (h : q+1 ≤ p) (u : SobolevSpace period p) :
    truncateOperator period q (restrictOperator period h u) = restrictOperator period (by omega : q ≤ p) u := by
  apply value_injective period
  rfl

/-- Actual restriction and spatial differentiation commute. -/
theorem restrictOperator_derivative {p q : ℕ} (h : q ≤ p) (i : Fin 4) (u : SobolevSpace period (p+1)) :
    restrictOperator period h (derivativeOperator period p i u) =
      derivativeOperator period q i (restrictOperator period (Nat.succ_le_succ h) u) := by
  apply value_injective period
  rfl

/-- Restriction commutes with every genuine cylinder translation. -/
theorem restrictOperator_translation {p q : ℕ} (h : q ≤ p) (a : LiftDomain period) (u : SobolevSpace period p) :
    restrictOperator period h (sobolevTranslation period p a u) =
      sobolevTranslation period q a (restrictOperator period h u) := by
  apply value_injective period
  rfl

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual strong product jets from the genuine Sobolev-to-L² bilinear multiplication. -/

noncomputable section

namespace EulerSobolevL2Product

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSpatialSobolevInverse
open scoped Topology ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Genuine L² differentiation of a pointwise product, with one Sobolev derivative on its coefficient. -/
theorem scalarProduct_hasDerivAt (L : Vector3 →L[ℝ] ℝ) (i : Fin 4)
    (u : SobolevSpace period 4) (v v' : LiftL2 period)
    (hv : HasDerivAt (fun t => translation period (translationPath period (standardDirection i) t) v) v' 0) :
    HasDerivAt (fun t => translation period (translationPath period (standardDirection i) t)
      (scalarProduct period (le_refl 3) L (truncateOperator period 3 u) v))
      (scalarProduct period (le_refl 3) L (truncateOperator period 3 u) v' +
        scalarProduct period (le_refl 3) L (derivativeOperator period 3 i u) v) 0 := by
  let B := scalarProductBilinear period (le_refl 3) L
  have hU := sobolevTranslation_hasDerivAt period i u
  have h := B.hasDerivAt_of_bilinear (fun _ => hU) (fun _ => hv)
  have hzero : sobolevTranslation period 3 (translationPath period (standardDirection i) 0)
      (truncateOperator period 3 u) = truncateOperator period 3 u := by
    apply value_injective period
    change translation period (translationPath period (standardDirection i) 0) (value period u) = value period u
    rw [translationPath_zero, translation_zero]
  have he : (fun t => B (sobolevTranslation period 3 (translationPath period (standardDirection i) t)
      (truncateOperator period 3 u)) (translation period (translationPath period (standardDirection i) t) v)) =
      fun t => translation period (translationPath period (standardDirection i) t)
        (scalarProduct period (le_refl 3) L (truncateOperator period 3 u) v) := by
    funext t
    exact scalarProduct_translation period (le_refl 3) L _ _ _
  change HasDerivAt (fun t => B (sobolevTranslation period 3 (translationPath period (standardDirection i) t)
      (truncateOperator period 3 u)) (translation period (translationPath period (standardDirection i) t) v))
      (B (sobolevTranslation period 3 (translationPath period (standardDirection i) 0) (truncateOperator period 3 u)) v' +
        B (derivativeOperator period 3 i u) (translation period (translationPath period (standardDirection i) 0) v)) 0 at h
  rw [he, hzero, translationPath_zero, translation_zero] at h
  exact h

/-- Pointwise multiplication with q+3 coefficient derivatives produces a genuine q-jet. -/
def productJet (L : Vector3 →L[ℝ] ℝ) {q : ℕ} (u : SobolevSpace period (q+3))
    {v : LiftL2 period} (J : SpatialJet period standardDirection q v) :
    SpatialJet period standardDirection q
      (scalarProduct period (le_refl 3) L (restrictOperator period (by omega : 3 ≤ q+3) u) v) := by
  induction q generalizing v with
  | zero => exact .zero _
  | succ q ih =>
    cases J with
    | succ dv lower hd =>
      let u0 : SobolevSpace period (q+3) := truncateOperator period (q+3) u
      let du : Fin 4 → SobolevSpace period (q+3) := fun i => derivativeOperator period (q+3) i u
      let u3 : SobolevSpace period 3 := restrictOperator period (by omega : 3 ≤ q+1+3) u
      let d : Fin 4 → LiftL2 period := fun i =>
        scalarProduct period (le_refl 3) L (restrictOperator period (by omega : 3 ≤ q+3) u0) (dv i) +
        scalarProduct period (le_refl 3) L (restrictOperator period (by omega : 3 ≤ q+3) (du i)) v
      have hbase : restrictOperator period (by omega : 3 ≤ q+3) u0 = u3 := by
        apply value_injective period
        rfl
      have hlower (i : Fin 4) : SpatialJet period standardDirection q (d i) :=
        (ih u0 (lower i)).add (ih (du i) (SpatialJet.succ dv lower hd).truncate)
      refine .succ d hlower ?_
      intro i
      let u4 : SobolevSpace period 4 := restrictOperator period (by omega : 4 ≤ q+1+3) u
      have h0 : truncateOperator period 3 u4 = u3 := by
        apply value_injective period
        rfl
      have h1 : derivativeOperator period 3 i u4 =
          restrictOperator period (by omega : 3 ≤ q+3) (du i) := by
        apply value_injective period
        rfl
      have h := scalarProduct_hasDerivAt period L i u4 v (dv i) (hd i)
      rw [h0, h1, ← hbase] at h
      exact h

/-- The output Sobolev array of an actual pointwise scalar-vector product. -/
def productHighLow (L : Vector3 →L[ℝ] ℝ) {q : ℕ}
    (u : SobolevSpace period (q+3)) (v : SobolevSpace period q) : SobolevSpace period q :=
  ofJet period (productJet period L u (toJet period v))

@[simp] theorem productHighLow_value (L : Vector3 →L[ℝ] ℝ) {q : ℕ}
    (u : SobolevSpace period (q+3)) (v : SobolevSpace period q) :
    value period (productHighLow period L u v) =
      scalarProduct period (le_refl 3) L (restrictOperator period (by omega : 3 ≤ q+3) u) (value period v) :=
  value_ofJet period _

end EulerSobolevL2Product
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine smooth product bound expressed in the complete cylinder Sobolev norm. -/

noncomputable section

namespace EulerSobolevL2Product

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSpatialSobolevInverse EulerStrongSmoothJet EulerVectorCylinder
  EulerMetricTransport EulerGeneralCylinderAlgebra
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The derivative sum of a complete Sobolev element agrees with its smooth representative. -/
theorem sumNorm_eq_classical {q : ℕ} (u : SobolevSpace period q)
    (f : LiftDomain period → Vector3)
    (hrep : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    sumNorm period u = liftSobolevNorm period q f := by
  rw [sumNorm_eq_jet]
  exact jet_sobolevNorm_eq period (value period u) (toJet period u) f hrep hf

/-- Actual pointwise multiplication has the same representative at every Sobolev order. -/
theorem scalarProduct_of_value_eq {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q)
    (L : Vector3 →L[ℝ] ℝ) (u : SobolevSpace period p) (w : SobolevSpace period q)
    (he : value period u = value period w) (v : LiftL2 period) :
    scalarProduct period hp L u v = scalarProduct period hq L w v := by
  apply Lp.ext
  filter_upwards [scalarProduct_ae period hp L u v, scalarProduct_ae period hq L w v] with x h1 h2
  rw [h1, h2, he]

/-- A fixed Sobolev-order algebra constant for the complete-array norm. -/
def sobolevProductConstant (q : ℕ) : ℝ :=
  (3 * algebraConstant period q) * (Fintype.card (SobolevWord q) : ℝ)^2

theorem sobolevProductConstant_nonneg (q : ℕ) : 0 ≤ sobolevProductConstant period q :=
  mul_nonneg (mul_nonneg (by norm_num) (algebraConstant_nonneg period q)) (sq_nonneg _)

/-- Exact smooth product representative of the actual strong product jet. -/
theorem productHighLow_representative {q : ℕ} (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period (q+3)) (v : SobolevSpace period q)
    (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    (value period (productHighLow period L u v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      (fun x => L (f x) • g x) := by
  rw [productHighLow_value]
  filter_upwards [scalarProduct_ae period (le_refl 3) L
    (restrictOperator period (by omega : 3 ≤ q+3) u) (value period v), hu, hv] with x h1 h2 h3
  exact h1.trans (by rw [value_restrictOperator, h2, h3])

/-- The actual product jet satisfies the low-order algebra bound whenever the inputs are smooth. -/
theorem productHighLow_bound_smooth {q : ℕ} (hq : 6 ≤ q)
    (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u : SobolevSpace period (q+3)) (v : SobolevSpace period q)
    (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ‖productHighLow period L u v‖ ≤ sobolevProductConstant period q *
      ‖restrictOperator period (by omega : q ≤ q+3) u‖ * ‖v‖ := by
  let U : SobolevSpace period q := restrictOperator period (by omega : q ≤ q+3) u
  have hU : (value period U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f := hu
  have hfL : ∀ j ≤ q, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period) :=
    fun j hj w => jet_classical_memLp period hj (value period U) (toJet period U) w f hU hf
  have hgL : ∀ j ≤ q, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period) :=
    fun j hj w => jet_classical_memLp period hj (value period v) (toJet period v) w g hv hg
  have hP := cylinder_Hq_scalar_vector_product period hq 3 (L ∘ f) g
    (postcomp_smooth period L f hf) hg (fun j hj w => postcomp_word_memLp period hj L f hf hfL w) hgL
  have hPs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun x => L (f x) • g x) x) :=
    fun x => (postcomp_smooth period L f hf x).smul (hg x)
  have hpr := productHighLow_representative period L u v f g hu hv
  have hN := norm_le_sumNorm period (productHighLow period L u v)
  rw [sumNorm_eq_classical period _ _ hpr hPs] at hN
  have hLF := postcomp_sobolevNorm_le period q L hL f hf hfL
  have hFn : liftSobolevNorm period q f ≤ (Fintype.card (SobolevWord q) : ℝ) * ‖U‖ := by
    rw [← sumNorm_eq_classical period U f hU hf]
    exact sumNorm_le_card_norm period U
  have hGn : liftSobolevNorm period q g ≤ (Fintype.card (SobolevWord q) : ℝ) * ‖v‖ := by
    rw [← sumNorm_eq_classical period v g hv hg]
    exact sumNorm_le_card_norm period v
  have hpos : 0 ≤ 3 * algebraConstant period q := mul_nonneg (by norm_num) (algebraConstant_nonneg period q)
  calc
    ‖productHighLow period L u v‖ ≤ liftSobolevNorm period q (fun x => L (f x) • g x) := hN
    _ ≤ (3 * algebraConstant period q) * liftSobolevNorm period q (L ∘ f) * liftSobolevNorm period q g := hP
    _ ≤ (3 * algebraConstant period q) * liftSobolevNorm period q f * liftSobolevNorm period q g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLF hpos) (liftSobolevNorm_nonneg period q g)
    _ ≤ (3 * algebraConstant period q) * ((Fintype.card (SobolevWord q) : ℝ) * ‖U‖) *
        ((Fintype.card (SobolevWord q) : ℝ) * ‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hFn hpos) hGn (liftSobolevNorm_nonneg period q g)
        (mul_nonneg hpos (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg U)))
    _ = sobolevProductConstant period q * ‖U‖ * ‖v‖ := by unfold sobolevProductConstant; ring

/-- The high-low product is additive in its first argument. -/
theorem productHighLow_add_left {q : ℕ} (L : Vector3 →L[ℝ] ℝ)
    (u w : SobolevSpace period (q+3)) (v : SobolevSpace period q) :
    productHighLow period L (u+w) v = productHighLow period L u v + productHighLow period L w v := by
  apply value_injective period
  change value period (productHighLow period L (u+w) v) = value period (productHighLow period L u v) + value period (productHighLow period L w v)
  simp only [productHighLow_value, map_add, scalarProduct_add_left]

/-- The high-low product is additive in its second argument. -/
theorem productHighLow_add_right {q : ℕ} (L : Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period (q+3)) (v w : SobolevSpace period q) :
    productHighLow period L u (v+w) = productHighLow period L u v + productHighLow period L u w := by
  apply value_injective period
  change value period (productHighLow period L u (v+w)) = value period (productHighLow period L u v) + value period (productHighLow period L u w)
  simp only [productHighLow_value]
  exact scalarProduct_add_right period (le_refl 3) L _ _ _

/-- Exact product difference decomposition. -/
theorem productHighLow_sub {q : ℕ} (L : Vector3 →L[ℝ] ℝ)
    (u w : SobolevSpace period (q+3)) (v z : SobolevSpace period q) :
    productHighLow period L u v - productHighLow period L w z =
      productHighLow period L (u-w) v + productHighLow period L w (v-z) := by
  apply value_injective period
  change value period (productHighLow period L u v) - value period (productHighLow period L w z) =
    value period (productHighLow period L (u-w) v) + value period (productHighLow period L w (v-z))
  simp only [productHighLow_value, map_sub]
  rw [show value period (v-z) = value period v - value period z from map_sub (valueOperator period q) v z]
  change scalarProductBilinear period (le_refl 3) L _ _ - scalarProductBilinear period (le_refl 3) L _ _ =
    scalarProductBilinear period (le_refl 3) L _ _ + scalarProductBilinear period (le_refl 3) L _ _
  simp only [map_sub, sub_apply]
  abel

end EulerSobolevL2Product
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine one-derivative L² smoothing lifts to the complete cylinder Sobolev scale. -/

noncomputable section

namespace EulerSobolevSmoothing

open EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderSobolevSpace
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

variable (A : LiftL2 period →L[ℝ] LiftL2 period) (C : ℝ)
variable (hD : ∀ i : Fin 4, ∀ f : LiftL2 period, ∃ g : LiftL2 period,
  HasDerivAt (fun t => translation period (translationPath period (standardDirection i) t) (A f)) g 0 ∧
    ‖g‖ ≤ C * ‖f‖)

/-- The uniquely determined strong derivative of a genuinely smoothing L² operator. -/
def smoothingDerivative (i : Fin 4) (f : LiftL2 period) : LiftL2 period :=
  Classical.choose (hD i f)

/-- The chosen derivative is the actual strong derivative of the translated output. -/
theorem smoothingDerivative_hasDerivAt (i : Fin 4) (f : LiftL2 period) :
    HasDerivAt (fun t => translation period (translationPath period (standardDirection i) t) (A f))
      (smoothingDerivative period A C hD i f) 0 := (Classical.choose_spec (hD i f)).1

/-- The actual derivative obeys the given L² smoothing estimate. -/
theorem smoothingDerivative_bound (i : Fin 4) (f : LiftL2 period) :
    ‖smoothingDerivative period A C hD i f‖ ≤ C * ‖f‖ := (Classical.choose_spec (hD i f)).2

/-- Uniqueness of strong derivatives proves additivity of the smoothing derivative. -/
theorem smoothingDerivative_add (i : Fin 4) (f g : LiftL2 period) :
    smoothingDerivative period A C hD i (f + g) =
      smoothingDerivative period A C hD i f + smoothingDerivative period A C hD i g := by
  apply (smoothingDerivative_hasDerivAt period A C hD i (f + g)).unique
  simpa only [map_add] using
    (smoothingDerivative_hasDerivAt period A C hD i f).fun_add
      (smoothingDerivative_hasDerivAt period A C hD i g)

/-- Uniqueness of strong derivatives proves homogeneity of the smoothing derivative. -/
theorem smoothingDerivative_smul (i : Fin 4) (r : ℝ) (f : LiftL2 period) :
    smoothingDerivative period A C hD i (r • f) = r • smoothingDerivative period A C hD i f := by
  apply (smoothingDerivative_hasDerivAt period A C hD i (r • f)).unique
  simpa only [map_smul, Pi.smul_def] using
    (smoothingDerivative_hasDerivAt period A C hD i f).const_smul r

/-- Each derivative of the smoothing operator is a bounded linear L² operator. -/
def smoothingDerivativeOperator (i : Fin 4) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := smoothingDerivative period A C hD i
      map_add' := smoothingDerivative_add period A C hD i
      map_smul' := smoothingDerivative_smul period A C hD i }
    C (smoothingDerivative_bound period A C hD i)

/-- The bounded derivative operator retains its actual strong-derivative characterization. -/
theorem smoothingDerivativeOperator_hasDerivAt (i : Fin 4) (f : LiftL2 period) :
    HasDerivAt (fun t => translation period (translationPath period (standardDirection i) t) (A f))
      (smoothingDerivativeOperator period A C hD i f) 0 :=
  smoothingDerivative_hasDerivAt period A C hD i f

/-- The bounded derivative operator retains the actual smoothing estimate. -/
theorem smoothingDerivativeOperator_bound (i : Fin 4) (f : LiftL2 period) :
    ‖smoothingDerivativeOperator period A C hD i f‖ ≤ C * ‖f‖ :=
  smoothingDerivative_bound period A C hD i f

/-- Differentiating a translation-commuting smoothing operator preserves translation commutation. -/
theorem smoothingDerivative_translation
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (i : Fin 4) (a : LiftDomain period) (f : LiftL2 period) :
    translation period a (smoothingDerivativeOperator period A C hD i f) =
      smoothingDerivativeOperator period A C hD i (translation period a f) := by
  have hd := (translation period a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (smoothingDerivative_hasDerivAt period A C hD i f)
  have he : (fun t => translation period a
      (translation period (translationPath period (standardDirection i) t) (A f))) =
      fun t => translation period (translationPath period (standardDirection i) t)
        (A (translation period a f)) := by
    funext t
    rw [hA]
    exact translations_commute period a _ _
  change HasDerivAt (fun t => translation period a
    (translation period (translationPath period (standardDirection i) t) (A f)))
    (translation period a (smoothingDerivative period A C hD i f)) 0 at hd
  rw [he] at hd
  exact hd.unique (smoothingDerivative_hasDerivAt period A C hD i (translation period a f))

/-- A true smoothing operator adds one complete level to any finite strong derivative jet. -/
def gainJet {q : ℕ} {f : LiftL2 period}
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (J : SpatialJet period standardDirection q f) : SpatialJet period standardDirection (q + 1) (A f) :=
  .succ (fun i => smoothingDerivativeOperator period A C hD i f)
    (fun i => EulerPressureJetIdentities.SpatialJet.map
      (smoothingDerivativeOperator period A C hD i)
      (smoothingDerivative_translation period A C hD hA i) J)
    (fun i => smoothingDerivativeOperator_hasDerivAt period A C hD i f)

/-- The Sobolev element obtained by actual one-derivative smoothing. -/
def gain {q : ℕ}
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) : SobolevSpace period (q + 1) :=
  ofJet period (gainJet period A C hD hA (toJet period u))

/-- Smoothing on the Sobolev scale has exactly the original L² output. -/
@[simp]
theorem gain_value {q : ℕ}
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) : value period (gain period A C hD hA u) = A (value period u) :=
  value_ofJet period _

/-- The Sobolev derivative gain has an explicit bound independent of the derivative order. -/
theorem gain_bound {q : ℕ} (hC : 0 ≤ C)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) : ‖gain period A C hD hA u‖ ≤ max ‖A‖ C * ‖u‖ := by
  change ‖(gain period A C hD hA u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_left (norm_nonneg A)) (norm_nonneg u))).mpr
  rintro ⟨⟨n, hn⟩, w⟩
  cases n with
  | zero =>
    change ‖(gainJet period A C hD hA (toJet period u)).word w‖ ≤ _
    rw [SpatialJet.word_zero]
    exact (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (value_norm_le period u) (norm_nonneg A)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u)))
  | succ n =>
    change ‖(gainJet period A C hD hA (toJet period u)).word w‖ ≤ _
    rw [gainJet, SpatialJet.word_succ, EulerPressureJetIdentities.SpatialJet.map_word]
    have h := smoothingDerivativeOperator_bound period A C hD (w (Fin.last n))
      ((toJet period u).word (Fin.init w))
    rw [toJet_word period u (by omega)] at h
    rw [toJet_word period u (by omega)]
    exact h.trans ((mul_le_mul_of_nonneg_left
      (word_norm_le period u ⟨⟨n, by omega⟩, Fin.init w⟩) hC).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)))

/-- The actual Sobolev smoothing construction is linear. -/
def gainLinearMap (q : ℕ)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f)) :
    SobolevSpace period q →ₗ[ℝ] SobolevSpace period (q + 1) where
  toFun := gain period A C hD hA
  map_add' := by
    intro u v
    apply value_injective period
    change value period (gain period A C hD hA (u + v)) =
      value period (gain period A C hD hA u) + value period (gain period A C hD hA v)
    simp only [gain_value]
    exact map_add A _ _
  map_smul' := by
    intro r u
    apply value_injective period
    change value period (gain period A C hD hA (r • u)) = r • value period (gain period A C hD hA u)
    simp only [gain_value]
    exact map_smul A r _

/-- A genuine bounded map H^q to H^(q+1), obtained from actual L² smoothing derivatives. -/
def gainOperator (q : ℕ) (hC : 0 ≤ C)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f)) :
    SobolevSpace period q →L[ℝ] SobolevSpace period (q + 1) :=
  (gainLinearMap period A C hD q hA).mkContinuous (max ‖A‖ C) (gain_bound period A C hD hC hA)

end EulerSobolevSmoothing
end
end EulerChunkUnit

section EulerChunkUnit

/-! Gaussian heat averaging in the genuine cylinder L² translation representation. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerLiftedWeakDerivative EulerCylinderMollifier EulerSpatialSobolevInverse
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual one-parameter cylinder translation orbit. -/
def lineOrbit (a : LiftTangent) (f : LiftL2 period) (x : ℝ) : LiftL2 period :=
  translation period (translationPath period a x) f

theorem lineOrbit_continuous (a : LiftTangent) (f : LiftL2 period) :
    Continuous (lineOrbit period a f) :=
  (translation_continuous period f).comp (translationPath_continuous period a)

@[simp] theorem lineOrbit_norm (a : LiftTangent) (f : LiftL2 period) (x : ℝ) :
    ‖lineOrbit period a f x‖ = ‖f‖ := translation_norm period _ f

@[simp] theorem lineOrbit_zero (a : LiftTangent) (f : LiftL2 period) : lineOrbit period a f 0 = f := by
  rw [lineOrbit, translationPath_zero, translation_zero]

theorem lineOrbit_integrable (a : LiftTangent) (f : LiftL2 period) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (lineOrbit period a f) μ :=
  Integrable.of_bound (lineOrbit_continuous period a f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (fun x => (lineOrbit_norm period a f x).le))

/-- Gaussian averaging with variance v along a cylinder direction. -/
def lineHeat (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) : LiftL2 period :=
  ∫ x, lineOrbit period a f x ∂gaussianReal 0 v

@[simp] theorem lineHeat_zero (a : LiftTangent) (f : LiftL2 period) : lineHeat period a 0 f = f := by
  simp [lineHeat]

/-- Gaussian averaging is contractive, including variance zero. -/
theorem lineHeat_norm_le (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    ‖lineHeat period a v f‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le (integrable_const ‖f‖ : Integrable (fun _ : ℝ => ‖f‖) (gaussianReal 0 v))
    (f := lineOrbit period a f) (Filter.Eventually.of_forall (fun x => (lineOrbit_norm period a f x).le))
  simpa [lineHeat, measureReal_def] using h

theorem lineHeat_add (a : LiftTangent) (v : ℝ≥0) (f g : LiftL2 period) :
    lineHeat period a v (f+g) = lineHeat period a v f + lineHeat period a v g := by
  simp only [lineHeat, lineOrbit, map_add]
  exact integral_add (lineOrbit_integrable period a f _) (lineOrbit_integrable period a g _)

theorem lineHeat_smul (a : LiftTangent) (v : ℝ≥0) (c : ℝ) (f : LiftL2 period) :
    lineHeat period a v (c • f) = c • lineHeat period a v f := by
  simp only [lineHeat, lineOrbit, map_smul, integral_smul]

/-- The actual bounded Gaussian averaging operator. -/
def lineHeatOperator (a : LiftTangent) (v : ℝ≥0) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := lineHeat period a v
      map_add' := lineHeat_add period a v
      map_smul' := lineHeat_smul period a v }
    1 (fun f => by simpa using lineHeat_norm_le period a v f)

@[simp] theorem lineHeatOperator_apply (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    lineHeatOperator period a v f = lineHeat period a v f := rfl

theorem lineHeatOperator_norm_le (a : LiftTangent) (v : ℝ≥0) : ‖lineHeatOperator period a v‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by simpa using lineHeat_norm_le period a v f)

/-- The heat average commutes with every cylinder translation. -/
theorem lineHeat_translation (a : LiftTangent) (v : ℝ≥0) (b : LiftDomain period) (f : LiftL2 period) :
    translation period b (lineHeat period a v f) = lineHeat period a v (translation period b f) := by
  change (translation period b).toContinuousLinearMap (∫ x, lineOrbit period a f x ∂gaussianReal 0 v) = _
  rw [← (translation period b).toContinuousLinearMap.integral_comp_comm (lineOrbit_integrable period a f _)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change translation period b (translation period (translationPath period a x) f) =
    translation period (translationPath period a x) (translation period b f)
  rw [translation_add, translation_add, add_comm b]

/-- A joint translation orbit is integrable against the product of two finite measures. -/
theorem jointOrbit_integrable (a : LiftTangent) (f : LiftL2 period)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun p : ℝ × ℝ => lineOrbit period a f (p.1 + p.2)) (μ.prod ν) := by
  apply Integrable.of_bound ((lineOrbit_continuous period a f).comp
    (continuous_fst.add continuous_snd)).aestronglyMeasurable ‖f‖
  exact Filter.Eventually.of_forall (fun p => (lineOrbit_norm period a f (p.1+p.2)).le)

/-- Addition of Gaussian variances gives the semigroup law on actual cylinder L² fields. -/
theorem lineHeat_semigroup (a : LiftTangent) (v w : ℝ≥0) (f : LiftL2 period) :
    lineHeat period a v (lineHeat period a w f) = lineHeat period a (v+w) f := by
  have hconv : (gaussianReal 0 v) ∗ (gaussianReal 0 w) = gaussianReal 0 (v+w) := by
    simpa using (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := w))
  calc
    _ = ∫ x, ∫ y, lineOrbit period a f (x+y) ∂gaussianReal 0 w ∂gaussianReal 0 v := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      rw [lineOrbit, lineHeat_translation]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro y
      simp only [lineOrbit, translationPath_add, translation_add]
      rw [add_comm (translationPath period a y)]
    _ = ∫ p : ℝ × ℝ, lineOrbit period a f (p.1+p.2) ∂(gaussianReal 0 v).prod (gaussianReal 0 w) :=
      (integral_prod _ (jointOrbit_integrable period a f _ _)).symm
    _ = ∫ x, lineOrbit period a f x ∂(gaussianReal 0 v ∗ gaussianReal 0 w) := by
      rw [Measure.conv]
      exact (integral_map_of_stronglyMeasurable
        (show Measurable (fun p : ℝ × ℝ => p.1 + p.2) by fun_prop)
        (lineOrbit_continuous period a f).stronglyMeasurable).symm
    _ = _ := by rw [hconv]; rfl

/-- Different coordinate heat averages commute, since all cylinder translations commute. -/
theorem lineHeat_commute (a b : LiftTangent) (v w : ℝ≥0) (f : LiftL2 period) :
    lineHeat period a v (lineHeat period b w f) = lineHeat period b w (lineHeat period a v f) := by
  change (lineHeatOperator period a v) (∫ x, lineOrbit period b f x ∂gaussianReal 0 w) = _
  rw [← (lineHeatOperator period a v).integral_comp_comm (lineOrbit_integrable period b f _)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact (lineHeat_translation period a v (translationPath period b x) f).symm

/-- Fixed standard-Gaussian representation of every nonnegative-variance average. -/
theorem lineHeat_eq_standardGaussian (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    lineHeat period a v f = ∫ x, lineOrbit period a f (Real.sqrt (v : ℝ) * x) ∂gaussianReal 0 1 := by
  have hvar : (⟨Real.sqrt (v : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) * 1 = v := by
    ext
    simp [Real.sq_sqrt v.coe_nonneg]
  have hmap := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) (Real.sqrt (v : ℝ))
  have hmap' : Measure.map (fun x => Real.sqrt (v : ℝ) * x) (gaussianReal 0 1) = gaussianReal 0 v := by
    convert hmap using 2
    · simp
    · ext
      simp [Real.sq_sqrt v.coe_nonneg]
  clear hmap hvar
  rw [lineHeat, ← hmap', integral_map_of_stronglyMeasurable (by fun_prop)
    (lineOrbit_continuous period a f).stronglyMeasurable]

/-- The Gaussian operators are strongly continuous in their nonnegative variance parameter. -/
theorem lineHeat_continuous (a : LiftTangent) (f : LiftL2 period) :
    Continuous (fun v : ℝ≥0 => lineHeat period a v f) := by
  simp_rw [lineHeat_eq_standardGaussian]
  apply continuous_of_dominated
    (bound := fun _ : ℝ => ‖f‖)
  · intro v
    exact ((lineOrbit_continuous period a f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · intro v
    exact Filter.Eventually.of_forall (fun x => (lineOrbit_norm period a f _).le)
  · exact integrable_const _
  · apply Filter.Eventually.of_forall
    intro x
    exact (lineOrbit_continuous period a f).comp
      ((Real.continuous_sqrt.comp continuous_subtype_val).mul_const x)

end EulerGaussianCylinderHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine one-derivative Gaussian smoothing estimate for cylinder L² fields. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory InnerProductSpace EulerLiftedGradientSpace
  EulerPressureSpatialRegularity EulerLiftedWeakDerivative EulerCylinderMollifier
  EulerClosedTranslationGraph EulerSpatialSobolevInverse EulerCylinderCoordinates
open scoped ENNReal NNReal Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- Multiplying the isometric orbit by an L¹ scalar kernel gives a Bochner integrable field. -/
theorem kernelOrbit_integrable (a : LiftTangent) (f : LiftL2 period)
    (k : ℝ → ℝ) (hk : Integrable k) : Integrable (fun x => k x • lineOrbit period a f x) := by
  apply (hk.norm.mul_const ‖f‖).mono'
    (hk.1.smul (lineOrbit_continuous period a f).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖k x • lineOrbit period a f x‖ ≤ ‖k x‖ * ‖f‖
  rw [norm_smul, lineOrbit_norm]

/-- The actual derivative of the real Gaussian density. -/
theorem gaussianPDF_hasDerivAt (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const (2*(v : ℝ))).exp).const_mul
    (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹
  convert! h using 1
  · ext y
    simp [gaussianPDFReal]
  · simp only [gaussianPDFReal, sub_zero, Pi.neg_apply, Pi.pow_apply, id_eq,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring

/-- The Gaussian first-moment kernel is integrable against Lebesgue measure. -/
theorem gaussianMomentKernel_integrable (v : ℝ≥0) :
    Integrable (fun x : ℝ => (x / (v : ℝ)) * gaussianPDFReal 0 v x) := by
  by_cases hv : v = 0
  · subst v
    simp
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h := (integrable_mul_exp_neg_mul_sq (by positivity : 0 < (2*(v : ℝ))⁻¹)).const_mul
    ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ / (v : ℝ))
  convert! h using 1
  ext x
  simp only [gaussianPDFReal, sub_zero]
  have he : -(x ^ 2) / (2*(v : ℝ)) = -(2*(v : ℝ))⁻¹ * x ^ 2 := by ring
  rw [he]
  ring

/-- The first absolute moment of a centered Gaussian. -/
def gaussianAbsMoment (v : ℝ≥0) : ℝ := ∫ x : ℝ, |x| ∂gaussianReal 0 v

theorem gaussianAbsMoment_nonneg (v : ℝ≥0) : 0 ≤ gaussianAbsMoment v :=
  integral_nonneg (fun x => abs_nonneg x)

theorem gaussianId_integrable (v : ℝ≥0) : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by
  exact (memLp_one_iff_integrable).mp (memLp_id_gaussianReal (μ := 0) (v := v) 1)

/-- Absolute Gaussian moments scale by the standard deviation. -/
theorem gaussianAbsMoment_scale (v : ℝ≥0) :
    gaussianAbsMoment v = Real.sqrt (v : ℝ) * gaussianAbsMoment 1 := by
  have hmap : Measure.map (fun x => Real.sqrt (v : ℝ) * x) (gaussianReal 0 1) = gaussianReal 0 v := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) (Real.sqrt (v : ℝ))
    convert h using 2
    · simp
    · ext
      simp [Real.sq_sqrt v.coe_nonneg]
  rw [gaussianAbsMoment, ← hmap, integral_map_of_stronglyMeasurable (by fun_prop) continuous_abs.stronglyMeasurable]
  simp_rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_const_mul]
  rfl

theorem gaussianMomentOrbit_integrable (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    Integrable (fun x : ℝ => x • lineOrbit period a f x) (gaussianReal 0 v) := by
  apply ((gaussianId_integrable v).norm.mul_const ‖f‖).mono'
    ((gaussianId_integrable v).1.smul (lineOrbit_continuous period a f).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro x
  change ‖x • lineOrbit period a f x‖ ≤ ‖x‖ * ‖f‖
  rw [norm_smul, lineOrbit_norm]

/-- The bounded candidate generator after Gaussian smoothing. -/
def lineHeatDerivative (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) : LiftL2 period :=
  (v : ℝ)⁻¹ • ∫ x : ℝ, x • lineOrbit period a f x ∂gaussianReal 0 v

theorem lineHeatDerivative_norm_le (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    ‖lineHeatDerivative period a v f‖ ≤ (v : ℝ)⁻¹ * gaussianAbsMoment v * ‖f‖ := by
  have hi := norm_integral_le_of_norm_le
    ((gaussianId_integrable v).norm.mul_const ‖f‖)
    (f := fun x : ℝ => x • lineOrbit period a f x)
    (Filter.Eventually.of_forall (fun x => by simp only [norm_smul, lineOrbit_norm]; exact le_rfl))
  have hb : ‖∫ x : ℝ, x • lineOrbit period a f x ∂gaussianReal 0 v‖ ≤ gaussianAbsMoment v * ‖f‖ := by
    simpa only [integral_mul_const, Real.norm_eq_abs, gaussianAbsMoment] using hi
  rw [lineHeatDerivative, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr v.coe_nonneg)]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr v.coe_nonneg)).trans_eq (mul_assoc ..).symm

/-- The true parabolic one-derivative bound, with inverse square root of variance. -/
theorem lineHeatDerivative_smoothing_bound (a : LiftTangent) {v : ℝ≥0} (hv : 0 < v) (f : LiftL2 period) :
    ‖lineHeatDerivative period a v f‖ ≤
      (gaussianAbsMoment 1 / Real.sqrt (v : ℝ)) * ‖f‖ := by
  have hvR : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hs : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hvR).ne'
  have hvne : (v : ℝ) ≠ 0 := hvR.ne'
  have he : (v : ℝ)⁻¹ * gaussianAbsMoment v = gaussianAbsMoment 1 / Real.sqrt (v : ℝ) := by
    rw [gaussianAbsMoment_scale]
    field_simp
    rw [Real.sq_sqrt v.coe_nonneg]
  simpa only [he] using lineHeatDerivative_norm_le period a v f

/-- Strong derivatives commute with Gaussian averaging. -/
theorem lineHeat_strongDerivative (a b : LiftTangent) (v : ℝ≥0) (f g : LiftL2 period)
    (hD : HasDerivAt (lineOrbit period b f) g 0) :
    HasDerivAt (lineOrbit period b (lineHeat period a v f)) (lineHeat period a v g) 0 := by
  have h := (lineHeatOperator period a v).hasFDerivAt.comp_hasDerivAt 0 hD
  have he : (fun t => lineHeatOperator period a v (lineOrbit period b f t)) =
      lineOrbit period b (lineHeat period a v f) := by
    funext t
    exact (lineHeat_translation period a v (translationPath period b t) f).symm
  change HasDerivAt (fun t => lineHeatOperator period a v (lineOrbit period b f t))
    (lineHeatOperator period a v g) 0 at h
  rw [he] at h
  exact h

/-- Gaussian integration by parts identifies the averaged strong derivative with the bounded moment operator. -/
theorem lineHeat_derivative_identity (a : LiftTangent) {v : ℝ≥0} (hv : v ≠ 0)
    (f g : LiftL2 period) (hD : HasDerivAt (lineOrbit period a f) g 0) :
    lineHeat period a v g = lineHeatDerivative period a v f := by
  have hp := kernelOrbit_integrable period a f (gaussianPDFReal 0 v) (integrable_gaussianPDFReal 0 v)
  have hpg := kernelOrbit_integrable period a g (gaussianPDFReal 0 v) (integrable_gaussianPDFReal 0 v)
  have hdp := kernelOrbit_integrable period a f
    (fun x => -(x/(v : ℝ)) * gaussianPDFReal 0 v x) ((gaussianMomentKernel_integrable v).neg.congr
      (Filter.Eventually.of_forall (fun x => by simp only [Pi.neg_apply]; ring)))
  have hIBP := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (fun x _ => gaussianPDF_hasDerivAt v x)
    (fun x _ => translation_hasDerivAt_all period a f g hD x) hpg hdp hp
  rw [lineHeat, integral_gaussianReal_eq_integral_smul hv]
  change (∫ x, gaussianPDFReal 0 v x • lineOrbit period a g x) = _
  rw [show (∫ x, gaussianPDFReal 0 v x • lineOrbit period a g x) =
      -(∫ x, (-(x/(v : ℝ)) * gaussianPDFReal 0 v x) • lineOrbit period a f x) from hIBP]
  rw [lineHeatDerivative, integral_gaussianReal_eq_integral_smul hv, ← integral_smul, ← integral_neg]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change -((-(x / (v : ℝ)) * gaussianPDFReal 0 v x) • lineOrbit period a f x) =
    (v : ℝ)⁻¹ • (gaussianPDFReal 0 v x • (x • lineOrbit period a f x))
  rw [← neg_smul]
  simp only [smul_smul]
  congr 1
  ring

end EulerGaussianCylinderHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! Gaussian averaging genuinely gains one strong derivative for every cylinder L² datum. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerLiftedWeakDerivative EulerCylinderMollifier EulerClosedTranslationGraph EulerSpatialSobolevInverse
  EulerCylinderCoordinates
open scoped ENNReal NNReal Topology ContDiff

variable (period : ℝ) [Fact (0 < period)]

theorem lineHeatDerivative_add (a : LiftTangent) (v : ℝ≥0) (f g : LiftL2 period) :
    lineHeatDerivative period a v (f+g) = lineHeatDerivative period a v f + lineHeatDerivative period a v g := by
  have h : (∫ x : ℝ, x • lineOrbit period a (f+g) x ∂gaussianReal 0 v) =
      (∫ x : ℝ, x • lineOrbit period a f x ∂gaussianReal 0 v) +
      (∫ x : ℝ, x • lineOrbit period a g x ∂gaussianReal 0 v) := by
    simp only [lineOrbit, map_add, smul_add]
    exact integral_add (gaussianMomentOrbit_integrable period a v f) (gaussianMomentOrbit_integrable period a v g)
  simp only [lineHeatDerivative, h, smul_add]

theorem lineHeatDerivative_smul (a : LiftTangent) (v : ℝ≥0) (c : ℝ) (f : LiftL2 period) :
    lineHeatDerivative period a v (c • f) = c • lineHeatDerivative period a v f := by
  simp only [lineHeatDerivative, lineOrbit, map_smul]
  have he : (fun x : ℝ => x • c • translation period (translationPath period a x) f) =
      fun x : ℝ => c • x • translation period (translationPath period a x) f := by
    funext x
    exact smul_comm x c _
  rw [he, integral_smul, smul_comm]

/-- The bounded moment operator used to close the derivative graph. -/
def lineHeatDerivativeOperator (a : LiftTangent) (v : ℝ≥0) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := lineHeatDerivative period a v
      map_add' := lineHeatDerivative_add period a v
      map_smul' := lineHeatDerivative_smul period a v }
    ((v : ℝ)⁻¹ * gaussianAbsMoment v) (lineHeatDerivative_norm_le period a v)

@[simp] theorem lineHeatDerivativeOperator_apply (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    lineHeatDerivativeOperator period a v f = lineHeatDerivative period a v f := rfl

/-- Genuine cylinder mollifications are differentiable along every one-parameter translation orbit. -/
theorem mollify_lineOrbit_differentiable (a : LiftTangent) (n : ℕ) (f : LiftL2 period) :
    Differentiable ℝ (lineOrbit period a (mollify period n f)) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => orbit period (mollify period n f) (coordinateEquiv.symm (t • a))) :=
    (mollify_orbit_contDiff period n f).comp (coordinateEquiv.symm.contDiff.comp (contDiff_id.smul contDiff_const))
  have he : (fun t : ℝ => orbit period (mollify period n f) (coordinateEquiv.symm (t • a))) =
      lineOrbit period a (mollify period n f) := by
    funext t
    simp only [orbit, euclideanCover, lineOrbit, translationPath, Function.comp_apply, coordinateEquiv.apply_symm_apply]
  rw [he] at h
  exact h.differentiable (by simp)

/-- For positive variance the Gaussian average of every L² field has the stated strong derivative. -/
theorem lineHeat_hasDerivAt (a : LiftTangent) {v : ℝ≥0} (hv : 0 < v) (f : LiftL2 period) :
    HasDerivAt (lineOrbit period a (lineHeat period a v f)) (lineHeatDerivative period a v f) 0 := by
  let fn := fun n => mollify period n f
  let gn := fun n => deriv (lineOrbit period a (fn n)) 0
  have hDn (n : ℕ) : HasDerivAt (lineOrbit period a (fn n)) (gn n) 0 :=
    (mollify_lineOrbit_differentiable period a n f 0).hasDerivAt
  have hmem (n : ℕ) : (lineHeat period a v (fn n), lineHeatDerivative period a v (fn n)) ∈
      translationDerivativeGraph period a := by
    have h := lineHeat_strongDerivative period a a v (fn n) (gn n) (hDn n)
    rw [lineHeat_derivative_identity period a hv.ne' (fn n) (gn n) (hDn n)] at h
    exact h
  have hlim : Filter.Tendsto (fun n => (lineHeat period a v (fn n), lineHeatDerivative period a v (fn n)))
      Filter.atTop (𝓝 (lineHeat period a v f, lineHeatDerivative period a v f)) :=
    ((lineHeatOperator period a v).continuous.continuousAt.tendsto.comp (mollify_tendsto period f)).prodMk_nhds
      ((lineHeatDerivativeOperator period a v).continuous.continuousAt.tendsto.comp (mollify_tendsto period f))
  exact (translationDerivativeGraph_closed period a).mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)

/-- Actual one-derivative smoothing, with both the derivative witness and its parabolic bound. -/
theorem lineHeat_one_derivative (a : LiftTangent) {v : ℝ≥0} (hv : 0 < v) (f : LiftL2 period) :
    ∃ g : LiftL2 period,
      HasDerivAt (lineOrbit period a (lineHeat period a v f)) g 0 ∧
      ‖g‖ ≤ (gaussianAbsMoment 1 / Real.sqrt (v : ℝ)) * ‖f‖ :=
  ⟨lineHeatDerivative period a v f, lineHeat_hasDerivAt period a hv f,
    lineHeatDerivative_smoothing_bound period a hv f⟩

/-- The derivative of the heat average commutes with every cylinder translation. -/
theorem lineHeatDerivative_translation (a : LiftTangent) (v : ℝ≥0) (b : LiftDomain period) (f : LiftL2 period) :
    translation period b (lineHeatDerivative period a v f) =
      lineHeatDerivative period a v (translation period b f) := by
  simp only [lineHeatDerivative, map_smul]
  congr 1
  change (translation period b).toContinuousLinearMap
      (∫ x : ℝ, x • lineOrbit period a f x ∂gaussianReal 0 v) = _
  rw [← (translation period b).toContinuousLinearMap.integral_comp_comm (gaussianMomentOrbit_integrable period a v f)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change translation period b (x • translation period (translationPath period a x) f) =
    x • translation period (translationPath period a x) (translation period b f)
  rw [map_smul, translation_add, translation_add, add_comm b]

end EulerGaussianCylinderHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine four-coordinate cylinder heat semigroup and simultaneous derivative gain. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A finite product of commuting directional Gaussian averages. -/
def heatList (directions : List LiftTangent) (v : ℝ≥0) (f : LiftL2 period) : LiftL2 period :=
  match directions with
  | [] => f
  | a :: tail => lineHeat period a v (heatList tail v f)

theorem heatList_norm_le (directions : List LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    ‖heatList period directions v f‖ ≤ ‖f‖ := by
  induction directions with
  | nil => rfl
  | cons a tail ih => exact (lineHeat_norm_le period a v _).trans ih

theorem heatList_add (directions : List LiftTangent) (v : ℝ≥0) (f g : LiftL2 period) :
    heatList period directions v (f+g) = heatList period directions v f + heatList period directions v g := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp only [heatList, ih, lineHeat_add]

theorem heatList_smul (directions : List LiftTangent) (v : ℝ≥0) (c : ℝ) (f : LiftL2 period) :
    heatList period directions v (c • f) = c • heatList period directions v f := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp only [heatList, ih, lineHeat_smul]

def heatListOperator (directions : List LiftTangent) (v : ℝ≥0) : LiftL2 period →L[ℝ] LiftL2 period :=
  LinearMap.mkContinuous
    { toFun := heatList period directions v
      map_add' := heatList_add period directions v
      map_smul' := heatList_smul period directions v }
    1 (fun f => by simpa using heatList_norm_le period directions v f)

@[simp] theorem heatListOperator_apply (directions : List LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    heatListOperator period directions v f = heatList period directions v f := rfl

theorem heatList_translation (directions : List LiftTangent) (v : ℝ≥0) (b : LiftDomain period) (f : LiftL2 period) :
    translation period b (heatList period directions v f) = heatList period directions v (translation period b f) := by
  induction directions with
  | nil => rfl
  | cons a tail ih => rw [heatList, heatList, lineHeat_translation, ih]

/-- Every finite heat product commutes with every directional average. -/
theorem heatList_lineHeat_commute (directions : List LiftTangent) (a : LiftTangent)
    (v w : ℝ≥0) (f : LiftL2 period) :
    heatList period directions v (lineHeat period a w f) = lineHeat period a w (heatList period directions v f) := by
  induction directions with
  | nil => rfl
  | cons b tail ih => rw [heatList, heatList, ih, lineHeat_commute]

@[simp] theorem heatList_zero (directions : List LiftTangent) (f : LiftL2 period) :
    heatList period directions 0 f = f := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp only [heatList, lineHeat_zero, ih]

/-- The finite product is itself a semigroup with additive variance. -/
theorem heatList_semigroup (directions : List LiftTangent) (v w : ℝ≥0) (f : LiftL2 period) :
    heatList period directions v (heatList period directions w f) = heatList period directions (v+w) f := by
  induction directions with
  | nil => rfl
  | cons a tail ih =>
    rw [heatList, heatList, heatList, heatList_lineHeat_commute, lineHeat_semigroup, ih]

/-- A Lipschitz estimate for the Gaussian operator in its input field. -/
theorem lineHeat_dist_le (a : LiftTangent) (v : ℝ≥0) (f g : LiftL2 period) :
    dist (lineHeat period a v f) (lineHeat period a v g) ≤ dist f g := by
  change dist (lineHeatOperator period a v f) (lineHeatOperator period a v g) ≤ dist f g
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact lineHeat_norm_le period a v (f-g)

/-- Joint continuity follows from contraction in the field and strong continuity in variance. -/
theorem lineHeat_joint_continuous (a : LiftTangent) :
    Continuous (fun p : ℝ≥0 × LiftL2 period => lineHeat period a p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have htime : ContinuousAt (fun v : ℝ≥0 => lineHeat period a v p.2) p.1 :=
    (lineHeat_continuous period a p.2).continuousAt
  have ht := (Metric.continuousAt_iff.mp htime) (ε/2) (by linarith)
  obtain ⟨δ, hδ, hδbound⟩ := ht
  refine ⟨min δ (ε/2), lt_min hδ (by linarith), ?_⟩
  intro q hq
  have htimeclose : dist q.1 p.1 < δ := (show dist q.1 p.1 ≤ dist q p by exact le_max_left _ _).trans_lt ((lt_min_iff.mp hq).1)
  have hfieldclose : dist q.2 p.2 < ε/2 := (show dist q.2 p.2 ≤ dist q p by exact le_max_right _ _).trans_lt ((lt_min_iff.mp hq).2)
  have h := dist_triangle (lineHeat period a q.1 q.2) (lineHeat period a q.1 p.2) (lineHeat period a p.1 p.2)
  have ha := lineHeat_dist_le period a q.1 q.2 p.2
  have hb := hδbound htimeclose
  linarith

theorem heatList_continuous (directions : List LiftTangent) (f : LiftL2 period) :
    Continuous (fun v : ℝ≥0 => heatList period directions v f) := by
  induction directions with
  | nil => exact continuous_const
  | cons a tail ih => exact (lineHeat_joint_continuous period a).comp (continuous_id.prodMk ih)

/-- A finite heat product gains a derivative in each direction included in the product. -/
theorem heatList_one_derivative (directions : List LiftTangent) (a : LiftTangent)
    (ha : a ∈ directions) {v : ℝ≥0} (hv : 0 < v) (f : LiftL2 period) :
    ∃ g : LiftL2 period,
      HasDerivAt (lineOrbit period a (heatList period directions v f)) g 0 ∧
      ‖g‖ ≤ (gaussianAbsMoment 1 / Real.sqrt (v : ℝ)) * ‖f‖ := by
  induction directions with
  | nil => simp at ha
  | cons b tail ih =>
    rcases List.mem_cons.mp ha with hab | hat
    · subst b
      obtain ⟨g, hg, hgb⟩ := lineHeat_one_derivative period a hv (heatList period tail v f)
      refine ⟨g, hg, hgb.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (heatList_norm_le period tail v f)
        (div_nonneg (gaussianAbsMoment_nonneg 1) (Real.sqrt_nonneg _))
    · obtain ⟨g, hg, hgb⟩ := ih hat
      refine ⟨lineHeat period b v g, lineHeat_strongDerivative period b a v _ g hg, ?_⟩
      exact (lineHeat_norm_le period b v g).trans hgb

/-- The four actual commuting standard coordinate directions on R³×T. -/
def cylinderDirections : List LiftTangent := List.ofFn standardDirection

/-- The actual cylinder heat semigroup, parameterized by Gaussian variance. -/
def cylinderHeat (v : ℝ≥0) : LiftL2 period →L[ℝ] LiftL2 period :=
  heatListOperator period cylinderDirections v

theorem cylinderHeat_norm_le (v : ℝ≥0) (f : LiftL2 period) : ‖cylinderHeat period v f‖ ≤ ‖f‖ :=
  heatList_norm_le period cylinderDirections v f

@[simp] theorem cylinderHeat_zero (f : LiftL2 period) : cylinderHeat period 0 f = f :=
  heatList_zero period cylinderDirections f

theorem cylinderHeat_semigroup (v w : ℝ≥0) (f : LiftL2 period) :
    cylinderHeat period v (cylinderHeat period w f) = cylinderHeat period (v+w) f :=
  heatList_semigroup period cylinderDirections v w f

theorem cylinderHeat_continuous (f : LiftL2 period) : Continuous (fun v : ℝ≥0 => cylinderHeat period v f) :=
  heatList_continuous period cylinderDirections f

theorem cylinderHeat_translation (v : ℝ≥0) (a : LiftDomain period) (f : LiftL2 period) :
    cylinderHeat period v (translation period a f) = translation period a (cylinderHeat period v f) :=
  (heatList_translation period cylinderDirections v a f).symm

/-- The actual heat average gains all four first derivatives with a uniform parabolic bound. -/
theorem cylinderHeat_one_derivative {v : ℝ≥0} (hv : 0 < v) (f : LiftL2 period) (i : Fin 4) :
    ∃ g : LiftL2 period,
      HasDerivAt (lineOrbit period (standardDirection i) (cylinderHeat period v f)) g 0 ∧
      ‖g‖ ≤ (gaussianAbsMoment 1 / Real.sqrt (v : ℝ)) * ‖f‖ := by
  exact heatList_one_derivative period cylinderDirections (standardDirection i)
    (List.mem_ofFn.mpr ⟨i, rfl⟩) hv f

end EulerGaussianCylinderHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual Gaussian cylinder heat semigroup on the complete Sobolev scale. -/

noncomputable section

namespace EulerSobolevHeat

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevSmoothing EulerGaussianCylinderHeat
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine cylinder heat semigroup lifted to the complete Sobolev space. -/
def heatOperator (q : ℕ) (v : ℝ≥0) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (cylinderHeat period v) (cylinderHeat_translation period v)

/-- Every Sobolev derivative coordinate evolves by the actual L² heat semigroup. -/
@[simp]
theorem heatOperator_apply {q : ℕ} (v : ℝ≥0) (u : SobolevSpace period q) (w : SobolevWord q) :
    (heatOperator period q v u).val w = cylinderHeat period v (u.val w) := rfl

/-- The heat semigroup is contractive in every complete Sobolev norm. -/
theorem heatOperator_bound {q : ℕ} (v : ℝ≥0) (u : SobolevSpace period q) :
    ‖heatOperator period q v u‖ ≤ ‖u‖ := by
  change ‖(heatOperator period q v u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro w
  exact (cylinderHeat_norm_le period v _).trans (word_norm_le period u w)

/-- The underlying L² field evolves by exactly the original heat operator. -/
@[simp]
theorem heatOperator_value {q : ℕ} (v : ℝ≥0) (u : SobolevSpace period q) :
    value period (heatOperator period q v u) = cylinderHeat period v (value period u) := rfl

/-- Zero variance is the identity on the complete Sobolev space. -/
@[simp]
theorem heatOperator_zero {q : ℕ} (u : SobolevSpace period q) : heatOperator period q 0 u = u := by
  apply value_injective period
  simp only [heatOperator_value, cylinderHeat_zero]

/-- The actual Sobolev heat operators obey the semigroup law. -/
theorem heatOperator_semigroup {q : ℕ} (v w : ℝ≥0) (u : SobolevSpace period q) :
    heatOperator period q v (heatOperator period q w u) = heatOperator period q (v + w) u := by
  apply value_injective period
  simp only [heatOperator_value, cylinderHeat_semigroup]

/-- Strong heat continuity holds in every complete Sobolev norm, including at zero variance. -/
theorem heatOperator_continuous {q : ℕ} (u : SobolevSpace period q) :
    Continuous (fun v : ℝ≥0 => heatOperator period q v u) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  exact cylinderHeat_continuous period (u.val w)

/-- The explicit parabolic derivative constant of the Gaussian heat operator. -/
def heatDerivativeConstant (v : ℝ≥0) : ℝ := gaussianAbsMoment 1 / Real.sqrt (v : ℝ)

/-- The Gaussian derivative constant is nonnegative. -/
theorem heatDerivativeConstant_nonneg (v : ℝ≥0) : 0 ≤ heatDerivativeConstant v :=
  div_nonneg (gaussianAbsMoment_nonneg 1) (Real.sqrt_nonneg _)

/-- Positive-time heat smoothing is a genuine bounded map between successive Sobolev levels. -/
def heatGain (q : ℕ) (v : ℝ≥0) (hv : 0 < v) :
    SobolevSpace period q →L[ℝ] SobolevSpace period (q + 1) :=
  gainOperator period (cylinderHeat period v) (heatDerivativeConstant v)
    (fun i f => cylinderHeat_one_derivative period hv f i) q
    (heatDerivativeConstant_nonneg v) (cylinderHeat_translation period v)

/-- The derivative-gaining map has exactly the actual L² heat output. -/
@[simp]
theorem heatGain_value {q : ℕ} (v : ℝ≥0) (hv : 0 < v) (u : SobolevSpace period q) :
    value period (heatGain period q v hv u) = cylinderHeat period v (value period u) :=
  gain_value period _ _ _ _ u

/-- Actual Gaussian smoothing gains one Sobolev derivative, uniformly in the Sobolev order. -/
theorem heatGain_bound {q : ℕ} (v : ℝ≥0) (hv : 0 < v) (u : SobolevSpace period q) :
    ‖heatGain period q v hv u‖ ≤ max 1 (heatDerivativeConstant v) * ‖u‖ := by
  have h := gain_bound period (cylinderHeat period v) (heatDerivativeConstant v)
    (fun i f => cylinderHeat_one_derivative period hv f i) (heatDerivativeConstant_nonneg v)
    (cylinderHeat_translation period v) u
  have hA : ‖cylinderHeat period v‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by simpa using cylinderHeat_norm_le period v f)
  exact h.trans (mul_le_mul_of_nonneg_right (max_le_max hA le_rfl) (norm_nonneg u))

/-- Truncating the gained derivative gives the ordinary Sobolev heat action. -/
theorem truncate_heatGain {q : ℕ} (v : ℝ≥0) (hv : 0 < v) (u : SobolevSpace period q) :
    truncateOperator period q (heatGain period q v hv u) = heatOperator period q v u := by
  apply value_injective period
  simp only [value_truncateOperator, heatGain_value, heatOperator_value]

/-- A fixed positive amount of smoothing may be separated from any remaining heat evolution. -/
theorem heatGain_semigroup {q : ℕ} (v w : ℝ≥0) (hv : 0 < v) (u : SobolevSpace period q) :
    heatGain period q v hv (heatOperator period q w u) =
      heatGain period q (v + w) (add_pos_of_pos_of_nonneg hv (show 0 ≤ w from bot_le)) u := by
  apply value_injective period
  simp only [heatGain_value, heatOperator_value, cylinderHeat_semigroup]

/-- The gained-derivative heat orbit is strongly continuous at every positive variance. -/
theorem heatGain_continuous {q : ℕ} (u : SobolevSpace period q) :
    Continuous (fun v : {v : ℝ≥0 // 0 < v} => heatGain period q v.val v.property u) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let ε : ℝ≥0 := v.val / 2
  have hε : 0 < ε := div_pos v.property (by norm_num)
  have hεv : ε < v.val := by dsimp [ε]; exact half_lt_self v.property
  have hc : Continuous (fun w : {v : ℝ≥0 // 0 < v} =>
      heatGain period q ε hε (heatOperator period q (w.val - ε) u)) :=
    (heatGain period q ε hε).continuous.comp
      ((heatOperator_continuous period u).comp (continuous_subtype_val.sub continuous_const))
  apply hc.continuousAt.congr_of_eventuallyEq
  have he : ∀ᶠ w : {v : ℝ≥0 // 0 < v} in 𝓝 v, ε < w.val :=
    (continuous_subtype_val.tendsto v).eventually (Ioi_mem_nhds hεv)
  filter_upwards [he] with w hw
  apply value_injective period
  simp only [heatGain_value, heatOperator_value, cylinderHeat_semigroup]
  rw [add_tsub_cancel_of_le hw.le]

end EulerSobolevHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! Smooth high-regularity approximations converging contractively in the original Sobolev order. -/

noncomputable section

namespace EulerCylinderSobolevSpace

open MeasureTheory EulerLiftedGradientSpace EulerMetricTransport EulerCylinderSobolev EulerCylinderMollifier
  EulerMollifierRepresentative EulerSobolevHeat EulerGaussianCylinderHeat EulerNoncompactTransport
open scoped Topology ContDiff NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Three successive genuine heat smoothing steps. -/
def heatGainThree (q : ℕ) (v : ℝ≥0) (hv : 0 < v) :
    SobolevSpace period q →L[ℝ] SobolevSpace period (q+3) :=
  (heatGain period (q+2) v hv).comp ((heatGain period (q+1) v hv).comp (heatGain period q v hv))

/-- Its underlying field is exactly heat evolution with three times the variance. -/
theorem heatGainThree_value {q : ℕ} (v : ℝ≥0) (hv : 0 < v) (u : SobolevSpace period q) :
    value period (heatGainThree period q v hv u) = cylinderHeat period (v+(v+v)) (value period u) := by
  simp only [heatGainThree, ContinuousLinearMap.comp_apply, heatGain_value, cylinderHeat_semigroup]

/-- Forgetting the three gained derivatives recovers the usual contractive heat operator. -/
theorem restrict_heatGainThree {q : ℕ} (v : ℝ≥0) (hv : 0 < v) (u : SobolevSpace period q) :
    restrictOperator period (by omega : q ≤ q+3) (heatGainThree period q v hv u) = heatOperator period q (v+(v+v)) u := by
  apply value_injective period
  rw [value_restrictOperator, heatGainThree_value, heatOperator_value]

/-- A positive Gaussian scale tending to zero. -/
def smoothingVariance (n : ℕ) : ℝ≥0 := (cutoffScale n).toNNReal

theorem smoothingVariance_pos (n : ℕ) : 0 < smoothingVariance n := Real.toNNReal_pos.mpr (cutoffScale_pos n)

theorem smoothingVariance_tendsto : Filter.Tendsto smoothingVariance Filter.atTop (𝓝 0) := by
  change Filter.Tendsto (fun n => (cutoffScale n).toNNReal) Filter.atTop (𝓝 (0 : ℝ≥0))
  have h := continuous_real_toNNReal.continuousAt.tendsto.comp cutoffScale_tendsto
  simpa only [Real.toNNReal_zero, Function.comp_def, smoothingVariance] using h

/-- An approximation having three extra strong derivatives and an actual C∞ representative. -/
def smoothApprox (q n : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period (q+3) :=
  (sobolevMollifier period (q+3) n).comp
    (heatGainThree period q (smoothingVariance n) (smoothingVariance_pos n))

/-- Exact description of the approximation in its original Sobolev topology. -/
theorem restrict_smoothApprox {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u) =
      sobolevMollifier period q n (heatOperator period q
        (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) := by
  apply value_injective period
  change mollify period n (value period (heatGainThree period q (smoothingVariance n) (smoothingVariance_pos n) u)) = _
  rw [heatGainThree_value]
  rfl

/-- The approximations are contractive at the original Sobolev order. -/
theorem smoothApprox_bound {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    ‖restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)‖ ≤ ‖u‖ := by
  rw [restrict_smoothApprox]
  exact (sobolevMollifier_bound period n _).trans (heatOperator_bound period _ u)

theorem contractive_comp_dist {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : X →L[ℝ] X) (hM : ∀ z, ‖M z‖ ≤ ‖z‖) (H u : X) :
    dist (M H) u ≤ dist H u + dist (M u) u := by
  have hd : dist (M H) (M u) ≤ dist H u := by
    simpa only [map_sub, ← dist_eq_norm] using hM (H-u)
  exact (dist_triangle (M H) (M u) u).trans (add_le_add hd (le_refl (dist (M u) u)))

/-- A useful perturbation bound for simultaneous heat and convolution regularization. -/
theorem smoothApprox_dist {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    dist (restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)) u ≤
      dist (heatOperator period q (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) u +
        dist (sobolevMollifier period q n u) u := by
  rw [restrict_smoothApprox]
  exact contractive_comp_dist (sobolevMollifier period q n) (sobolevMollifier_bound period n)
    (heatOperator period q (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) u

/-- The smooth high-regularity approximations converge in the complete original Sobolev norm. -/
theorem smoothApprox_tendsto {q : ℕ} (u : SobolevSpace period q) :
    Filter.Tendsto (fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u))
      Filter.atTop (𝓝 u) := by
  have hv : Filter.Tendsto (fun n => smoothingVariance n+(smoothingVariance n+smoothingVariance n))
      Filter.atTop (𝓝 0) := by
    simpa only [add_zero] using smoothingVariance_tendsto.add (smoothingVariance_tendsto.add smoothingVariance_tendsto)
  have hh := (heatOperator_continuous period u).continuousAt.tendsto.comp hv
  rw [heatOperator_zero] at hh
  have hm := sobolevMollifier_tendsto period u
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun n => dist_nonneg) (fun n => smoothApprox_dist period n u)
  have hc : Filter.Tendsto (fun _n : ℕ => u) Filter.atTop (𝓝 u) := tendsto_const_nhds
  have hh' : Filter.Tendsto (fun n => dist (heatOperator period q
      (smoothingVariance n+(smoothingVariance n+smoothingVariance n)) u) u) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_apply, dist_self] using hh.dist hc
  have hm' : Filter.Tendsto (fun n => dist (sobolevMollifier period q n u) u) Filter.atTop (𝓝 0) := by
    simpa only [dist_self] using hm.dist hc
  simpa only [add_zero] using hh'.add hm'

/-- Each high-regularity approximation has a concrete smooth cylinder representative. -/
theorem smoothApprox_representative {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    ∃ f : LiftDomain period → Vector3,
      (value period (smoothApprox period q n u) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x) := by
  let U := heatGainThree period q (smoothingVariance n) (smoothingVariance_pos n) u
  exact ⟨smoothMollifier period n (value period U), sobolevMollifier_representative period n U,
    smoothMollifier_smooth period n (value period U)⟩

end EulerCylinderSobolevSpace
end
end EulerChunkUnit

section EulerChunkUnit

/-! Cauchy convergence of actual smooth cylinder products in the complete Sobolev space. -/

noncomputable section

namespace EulerSobolevL2Product

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSpatialSobolevInverse EulerStrongSmoothJet EulerVectorCylinder
  EulerMetricTransport EulerCylinderMollifier EulerMollifierRepresentative
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Differences of actual smooth representatives remain actual smooth representatives. -/
theorem smooth_representative_sub {q : ℕ} (u v : SobolevSpace period q)
    (hu : ∃ f : LiftDomain period → Vector3,
      (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hv : ∃ g : LiftDomain period → Vector3,
      (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∃ f : LiftDomain period → Vector3,
      (value period (u-v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x) := by
  obtain ⟨f, hfu, hf⟩ := hu
  obtain ⟨g, hgv, hg⟩ := hv
  refine ⟨f-g, ?_, fun x => (hf x).sub (hg x)⟩
  filter_upwards [Lp.coeFn_sub (value period u) (value period v), hfu, hgv] with x h1 h2 h3
  exact h1.trans (by simp only [Pi.sub_apply, h2, h3])

/-- The smooth product bound only needs the existence of the actual smooth representatives. -/
theorem productHighLow_bound_of_smooth {q : ℕ} (hq : 6 ≤ q)
    (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u : SobolevSpace period (q+3)) (v : SobolevSpace period q)
    (hu : ∃ f : LiftDomain period → Vector3,
      (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hv : ∃ g : LiftDomain period → Vector3,
      (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ‖productHighLow period L u v‖ ≤ sobolevProductConstant period q *
      ‖restrictOperator period (by omega : q ≤ q+3) u‖ * ‖v‖ := by
  obtain ⟨f, hfu, hf⟩ := hu
  obtain ⟨g, hgv, hg⟩ := hv
  exact productHighLow_bound_smooth period hq L hL u v f g hfu hgv hf hg

/-- The genuine product difference is controlled solely in the original Sobolev topology. -/
theorem productHighLow_dist_of_smooth {q : ℕ} (hq : 6 ≤ q)
    (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u w : SobolevSpace period (q+3)) (v z : SobolevSpace period q)
    (hu : ∃ f : LiftDomain period → Vector3, (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hw : ∃ f : LiftDomain period → Vector3, (value period w : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hv : ∃ f : LiftDomain period → Vector3, (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hz : ∃ f : LiftDomain period → Vector3, (value period z : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    dist (productHighLow period L u v) (productHighLow period L w z) ≤
      sobolevProductConstant period q * dist (restrictOperator period (by omega : q ≤ q+3) u)
        (restrictOperator period (by omega : q ≤ q+3) w) * ‖v‖ +
      sobolevProductConstant period q * ‖restrictOperator period (by omega : q ≤ q+3) w‖ * dist v z := by
  rw [dist_eq_norm, productHighLow_sub]
  have h1 := productHighLow_bound_of_smooth period hq L hL (u-w) v
    (smooth_representative_sub period u w hu hw) hv
  have h2 := productHighLow_bound_of_smooth period hq L hL w (v-z) hw
    (smooth_representative_sub period v z hv hz)
  simpa only [map_sub, ← dist_eq_norm] using (norm_add_le _ _).trans (add_le_add h1 h2)

/-- A quantitative difference estimate transfers Cauchy convergence through a bilinear operation. -/
theorem cauchySeq_of_product_control {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (u : ℕ → X) (v : ℕ → Y) (p : ℕ → Z) (A B : ℝ)
    (hu : CauchySeq u) (hv : CauchySeq v)
    (h : ∀ n m, dist (p n) (p m) ≤ A * dist (u n) (u m) + B * dist (v n) (v m)) :
    CauchySeq p := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hu hv ⊢
  apply squeeze_zero (fun nm : ℕ × ℕ => (dist_nonneg : 0 ≤ dist (p nm.1) (p nm.2))) (fun nm => h nm.1 nm.2)
  simpa only [mul_zero, add_zero] using (hu.const_mul A).add (hv.const_mul B)

/-- Smooth products of the concrete approximations. -/
def productApprox (q n : ℕ) (L : Vector3 →L[ℝ] ℝ) (u v : SobolevSpace period q) : SobolevSpace period q :=
  productHighLow period L (smoothApprox period q n u) (sobolevMollifier period q n v)

/-- The actual product approximations satisfy a bound independent of the smoothing scale. -/
theorem productApprox_bound {q : ℕ} (hq : 6 ≤ q) (n : ℕ)
    (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u v : SobolevSpace period q) :
    ‖productApprox period q n L u v‖ ≤ sobolevProductConstant period q * ‖u‖ * ‖v‖ := by
  have hv : ∃ g : LiftDomain period → Vector3,
      (value period (sobolevMollifier period q n v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period g x) := ⟨smoothMollifier period n (value period v), sobolevMollifier_representative period n v,
    smoothMollifier_smooth period n (value period v)⟩
  have h := productHighLow_bound_of_smooth period hq L hL _ _ (smoothApprox_representative period n u) hv
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (smoothApprox_bound period n u) (sobolevProductConstant_nonneg period q))
    (sobolevMollifier_bound period n v) (norm_nonneg _) (mul_nonneg (sobolevProductConstant_nonneg period q) (norm_nonneg u)))

/-- Actual smooth products converge in the complete Hq topology. -/
theorem productApprox_cauchy {q : ℕ} (hq : 6 ≤ q)
    (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u v : SobolevSpace period q) :
    CauchySeq (fun n => productApprox period q n L u v) := by
  let U := fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)
  let V := fun n => sobolevMollifier period q n v
  have hU : CauchySeq U := (smoothApprox_tendsto period u).cauchySeq
  have hV : CauchySeq V := (sobolevMollifier_tendsto period v).cauchySeq
  apply cauchySeq_of_product_control U V _ (sobolevProductConstant period q * ‖v‖)
    (sobolevProductConstant period q * ‖u‖) hU hV
  intro n m
  have hsm (k : ℕ) : ∃ g : LiftDomain period → Vector3,
      (value period (sobolevMollifier period q k v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g ∧
      ∀ x, ContDiff ℝ ∞ (localFieldLift period g x) := ⟨smoothMollifier period k (value period v), sobolevMollifier_representative period k v,
    smoothMollifier_smooth period k (value period v)⟩
  have h := productHighLow_dist_of_smooth period hq L hL _ _ _ _
    (smoothApprox_representative period n u) (smoothApprox_representative period m u) (hsm n) (hsm m)
  have h1 := mul_le_mul_of_nonneg_left (sobolevMollifier_bound period n v)
    (mul_nonneg (sobolevProductConstant_nonneg period q) (dist_nonneg : 0 ≤ dist (U n) (U m)))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (smoothApprox_bound period m u) (sobolevProductConstant_nonneg period q))
    (dist_nonneg : 0 ≤ dist (V n) (V m))
  exact h.trans ((add_le_add h1 h2).trans_eq (by dsimp [U, V]; ring))

end EulerSobolevL2Product
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual pointwise multiplication on the complete cylinder Sobolev spaces Hq, q≥6. -/

noncomputable section

namespace EulerSobolevL2Product

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSpatialSobolevInverse EulerMetricTransport
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The L² values of the genuine approximating products converge to the actual pointwise product. -/
theorem productApprox_value_tendsto {q : ℕ} (hq : 6 ≤ q)
    (L : Vector3 →L[ℝ] ℝ) (u v : SobolevSpace period q) :
    Filter.Tendsto (fun n => value period (productApprox period q n L u v)) Filter.atTop
      (𝓝 (scalarProduct period (by omega : 3 ≤ q) L u (value period v))) := by
  let U := fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto (fun n => value period (sobolevMollifier period q n v)) Filter.atTop (𝓝 (value period v)) :=
    (valueOperator period q).continuous.tendsto v |>.comp (sobolevMollifier_tendsto period v)
  have h := (scalarProductBilinear period (by omega : 3 ≤ q) L).continuous₂.tendsto (u, value period v) |>.comp (hU.prodMk_nhds hV)
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro n
  change scalarProduct period (by omega : 3 ≤ q) L (U n) (value period (sobolevMollifier period q n v)) =
    value period (productApprox period q n L u v)
  rw [productApprox, productHighLow_value]
  exact scalarProduct_of_value_eq period (by omega : 3 ≤ q) (le_refl 3) L _ _ rfl _

/-- The actual pointwise product lies in Hq and satisfies the proved fixed-order algebra bound. -/
theorem exists_sobolev_product {q : ℕ} (hq : 6 ≤ q)
    (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u v : SobolevSpace period q) :
    ∃ p : SobolevSpace period q,
      value period p = scalarProduct period (by omega : 3 ≤ q) L u (value period v) ∧
      ‖p‖ ≤ sobolevProductConstant period q * ‖u‖ * ‖v‖ := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (productApprox_cauchy period hq L hL u v)
  refine ⟨p, ?_, ?_⟩
  · exact tendsto_nhds_unique ((valueOperator period q).continuous.tendsto p |>.comp hp)
      (productApprox_value_tendsto period hq L u v)
  · exact le_of_tendsto hp.norm (Filter.Eventually.of_forall (fun n => productApprox_bound period hq n L hL u v))

/-- The genuine product in the complete Sobolev space, uniquely determined by its L² value. -/
def productHq {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v : SobolevSpace period q) : SobolevSpace period q :=
  Classical.choose (exists_sobolev_product period hq L hL u v)

@[simp] theorem productHq_value {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v : SobolevSpace period q) :
    value period (productHq period hq L hL u v) = scalarProduct period (by omega : 3 ≤ q) L u (value period v) :=
  (Classical.choose_spec (exists_sobolev_product period hq L hL u v)).1

/-- The algebra bound for the genuine Sobolev product. -/
theorem productHq_norm {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v : SobolevSpace period q) :
    ‖productHq period hq L hL u v‖ ≤ sobolevProductConstant period q * ‖u‖ * ‖v‖ :=
  (Classical.choose_spec (exists_sobolev_product period hq L hL u v)).2

/-- The product is exactly pointwise multiplication almost everywhere. -/
theorem productHq_ae {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v : SobolevSpace period q) :
    (value period (productHq period hq L hL u v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      (fun x => L (value period u x) • value period v x) := by
  rw [productHq_value]
  exact scalarProduct_ae period (by omega : 3 ≤ q) L u (value period v)

theorem productHq_add_left {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u w v : SobolevSpace period q) :
    productHq period hq L hL (u+w) v = productHq period hq L hL u v + productHq period hq L hL w v := by
  apply value_injective period
  change value period (productHq period hq L hL (u+w) v) = value period (productHq period hq L hL u v) + value period (productHq period hq L hL w v)
  simp only [productHq_value, scalarProduct_add_left]

theorem productHq_smul_left {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (r : ℝ) (u v : SobolevSpace period q) :
    productHq period hq L hL (r • u) v = r • productHq period hq L hL u v := by
  apply value_injective period
  change value period (productHq period hq L hL (r • u) v) = r • value period (productHq period hq L hL u v)
  simp only [productHq_value, scalarProduct_smul_left]

theorem productHq_add_right {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v w : SobolevSpace period q) :
    productHq period hq L hL u (v+w) = productHq period hq L hL u v + productHq period hq L hL u w := by
  apply value_injective period
  change value period (productHq period hq L hL u (v+w)) = value period (productHq period hq L hL u v) + value period (productHq period hq L hL u w)
  simp only [productHq_value]
  exact scalarProduct_add_right period (by omega : 3 ≤ q) L u (value period v) (value period w)

theorem productHq_smul_right {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u : SobolevSpace period q) (r : ℝ) (v : SobolevSpace period q) :
    productHq period hq L hL u (r • v) = r • productHq period hq L hL u v := by
  apply value_injective period
  change value period (productHq period hq L hL u (r • v)) = r • value period (productHq period hq L hL u v)
  simp only [productHq_value]
  exact scalarProduct_smul_right period (by omega : 3 ≤ q) L u r (value period v)

/-- Multiplication by a Sobolev scalar component, as an actual bounded Sobolev operator. -/
def productHqRight {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u : SobolevSpace period q) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  LinearMap.mkContinuous
    { toFun := productHq period hq L hL u
      map_add' := productHq_add_right period hq L hL u
      map_smul' := productHq_smul_right period hq L hL u }
    (sobolevProductConstant period q * ‖u‖) (productHq_norm period hq L hL u)

theorem productHqRight_norm {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u : SobolevSpace period q) : ‖productHqRight period hq L hL u‖ ≤ sobolevProductConstant period q * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sobolevProductConstant_nonneg period q) (norm_nonneg u))
    (productHq_norm period hq L hL u)

/-- The actual complete Sobolev algebra multiplication is a continuous bilinear map. -/
def productHqBilinear {q : ℕ} (hq : 6 ≤ q) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  LinearMap.mkContinuous
    { toFun := productHqRight period hq L hL
      map_add' := by
        intro u w
        apply ContinuousLinearMap.ext
        intro v
        exact productHq_add_left period hq L hL u w v
      map_smul' := by
        intro r u
        apply ContinuousLinearMap.ext
        intro v
        exact productHq_smul_left period hq L hL r u v }
    (sobolevProductConstant period q) (productHqRight_norm period hq L hL)

@[simp] theorem productHqBilinear_apply {q : ℕ} (hq : 6 ≤ q)
    (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u v : SobolevSpace period q) :
    productHqBilinear period hq L hL u v = productHq period hq L hL u v := rfl

end EulerSobolevL2Product
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual one-derivative-losing nonlinear transport on the complete cylinder Sobolev spaces. -/

noncomputable section

namespace EulerSobolevTransport

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerSobolevL2Product EulerMetricTransport EulerTransportDerivatives
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

local instance sobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance sobolevRealSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The genuine transport bilinear map, with one actual coordinate derivative on its second input. -/
def transportBilinear {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  ∑ i : Fin 4, (productHqBilinear period hq (L i) (hL i)).bilinearComp
    (truncateOperator period q) (derivativeOperator period q i)

/-- Transport is the finite sum of the actual Sobolev products and strong coordinate derivatives. -/
theorem transportBilinear_apply {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q+1)) :
    transportBilinear period hq L hL u v = ∑ i : Fin 4,
      productHq period hq (L i) (hL i) (truncateOperator period q u) (derivativeOperator period q i v) := by
  simp only [transportBilinear, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    productHqBilinear_apply]

/-- The actual transport loses exactly one derivative, with an explicit fixed-order constant. -/
theorem transportBilinear_bound {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q+1)) :
    ‖transportBilinear period hq L hL u v‖ ≤ (4 * sobolevProductConstant period q) * ‖u‖ * ‖v‖ := by
  rw [transportBilinear_apply]
  have hi (i : Fin 4) : ‖productHq period hq (L i) (hL i)
      (truncateOperator period q u) (derivativeOperator period q i v)‖ ≤
      sobolevProductConstant period q * ‖u‖ * ‖v‖ :=
    (productHq_norm period hq (L i) (hL i) _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (truncateOperator_bound period u)
        (sobolevProductConstant_nonneg period q)) (derivativeOperator_bound period i v)
        (norm_nonneg _) (mul_nonneg (sobolevProductConstant_nonneg period q) (norm_nonneg u)))
  have h := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hi i))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_assoc] using h

/-- The transport norm in the derivative-losing operator topology. -/
theorem transportBilinear_norm {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    ‖transportBilinear period hq L hL‖ ≤ 4 * sobolevProductConstant period q := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (sobolevProductConstant_nonneg period q))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by norm_num)
    (sobolevProductConstant_nonneg period q)) (norm_nonneg u))
  intro v
  exact transportBilinear_bound period hq L hL u v

/-- The genuine transport is represented by the literal sum of pointwise directional products. -/
theorem transportBilinear_value {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q+1)) :
    value period (transportBilinear period hq L hL u v) =
      ∑ i : Fin 4, scalarProduct period (by omega : 3 ≤ q) (L i)
        (truncateOperator period q u) (value period (derivativeOperator period q i v)) := by
  rw [transportBilinear_apply]
  change (valueOperator period q) (∑ i : Fin 4, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact productHq_value period hq (L i) (hL i) _ _

/-- On smooth representatives the nonlinear transport is exactly the classical cylinder differential operator. -/
theorem transportBilinear_ae {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (q+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (transportBilinear period hq L hL u v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      (fun x => ∑ i : Fin 4, L i (f x) • fieldDerivative period (standardDirection i) g x) := by
  rw [transportBilinear_value]
  have hprod (i : Fin 4) :
      (scalarProduct period (by omega : 3 ≤ q) (L i) (truncateOperator period q u)
        (value period (derivativeOperator period q i v)) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
        (fun x => L i (f x) • fieldDerivative period (standardDirection i) g x) := by
    have hd := EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
      (value period v) (value period (derivativeOperator period q i v)) g hv hg
      (derivativeOperator_hasDerivAt period i v)
    filter_upwards [scalarProduct_ae period (by omega : 3 ≤ q) (L i) (truncateOperator period q u)
      (value period (derivativeOperator period q i v)), hu, hd] with x h1 h2 h3
    exact h1.trans (by rw [value_truncateOperator, h2, h3])
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 =>
    scalarProduct period (by omega : 3 ≤ q) (L i) (truncateOperator period q u)
      (value period (derivativeOperator period q i v))), ae_all_iff.mpr hprod] with x hx hall
  simp only [Finset.sum_apply] at hx
  exact hx.trans (Finset.sum_congr rfl (fun i _ => hall i))

end EulerSobolevTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact coefficient functionals for the lifted Euler transport vector (κz,m·z). -/

noncomputable section

namespace EulerSobolevTransport

open InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport EulerVectorCylinder
  EulerCylinderSobolev EulerTransportDerivatives

/-- Coordinate functionals of the actual lifted transport vector, with the angle coordinate first. -/
def velocityComponents (κ : ℝ) (m : Vector3) : Fin 4 → Vector3 →L[ℝ] ℝ :=
  Fin.cons (innerSL ℝ m) (fun i : Fin 3 => κ • coordinate 3 i)

/-- The scale-normalized lifted velocity coefficients have norm at most one. -/
theorem velocityComponents_norm (κ : ℝ) (m : Vector3) (hκ : |κ| ≤ 1) (hm : ‖m‖ ≤ 1) :
    ∀ i, ‖velocityComponents κ m i‖ ≤ 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [velocityComponents, Fin.cons_zero, innerSL_apply_norm] using hm
  · simp only [velocityComponents, Fin.cons_succ, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hκ (coordinate_norm_le 3 j) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)

/-- These functionals recover exactly the four-dimensional transport direction. -/
theorem velocityComponents_direction (κ : ℝ) (m z : Vector3) :
    ∑ i : Fin 4, velocityComponents κ m i z • standardDirection i = transportDirection κ m z := by
  rw [Fin.sum_univ_succ]
  simp only [velocityComponents, Fin.cons_zero, Fin.cons_succ, innerSL_apply_apply,
    smul_apply, smul_eq_mul]
  have hz : ∑ i : Fin 3, z i • EuclideanSpace.single i 1 = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  apply Prod.ext
  · change (⟪m,z⟫_ℝ • standardDirection 0 + ∑ i : Fin 3, (κ * z i) • standardDirection i.succ).1 = κ • z
    simp only [standardDirection_zero, standardDirection_succ, Prod.fst_add, Prod.fst_sum]
    change ⟪m,z⟫_ℝ • (0 : Vector3) + (∑ i : Fin 3, (κ*z i) • EuclideanSpace.single i 1) = κ • z
    rw [smul_zero, zero_add]
    calc
      (∑ i : Fin 3, (κ*z i) • EuclideanSpace.single i 1) = κ • ∑ i : Fin 3, z i • EuclideanSpace.single i 1 := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_smul κ (z i) _
      _ = κ • z := by rw [hz]
  · change (⟪m,z⟫_ℝ • standardDirection 0 + ∑ i : Fin 3, (κ * z i) • standardDirection i.succ).2 = ⟪m,z⟫_ℝ
    rw [Prod.snd_add, Prod.snd_sum]
    simp only [standardDirection_zero, standardDirection_succ, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero]

end EulerSobolevTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual four-dimensional velocity fields assembled from bounded vector functionals. -/

noncomputable section

namespace EulerFunctionalVelocity

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
  EulerCylinderSobolev EulerRealCylinder EulerVectorCylinder EulerH6Nonlinear
open scoped ContDiff ENNReal Topology

/-- Assemble the four actual cylinder-velocity components as a bounded linear map. -/
def velocityMap (L : Fin 4 → Vector3 →L[ℝ] ℝ) : Vector3 →L[ℝ] Domain 4 :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi L)

@[simp] theorem velocityMap_apply (L : Fin 4 → Vector3 →L[ℝ] ℝ) (z : Vector3) (i : Fin 4) :
    velocityMap L z i = L i z := rfl

variable (period : ℝ) [Fact (0 < period)]

/-- Coordinate decomposition of the actual external-word Sobolev norm. -/
theorem wordSobolevNorm_coordinates (q n d : ℕ) (f : LiftDomain period → Domain d)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    wordSobolevNorm period q n f ≤ ∑ i : Fin d, wordSobolevNorm period q n (coordinate d i ∘ f) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Fin 4))) (fun w _ =>
    vector_sobolevNorm_le_sum_coordinates period d q (iteratedFieldDerivative period w f)
      (iteratedFieldDerivative_smooth period w f hf)
      (fun i j _ a => postcomp_word_memLp period (le_refl j) (coordinate d i)
        (iteratedFieldDerivative period w f) (iteratedFieldDerivative_smooth period w f hf)
        (fun r _ b => word_all_memLp period w f hfL r b) a))
  rw [Finset.sum_comm] at h
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  rw [iteratedFieldDerivative_postcomp period (coordinate d i) w f hf]

/-- Passing from a three-vector to its four lifted velocity coefficients costs only the fixed dimension factor. -/
theorem velocityMap_word_bound (q n : ℕ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (f : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    wordSobolevNorm period q n (velocityMap L ∘ f) ≤ 4 * wordSobolevNorm period q n f := by
  have hb := postcomp_smooth period (velocityMap L) f hf
  have hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w (velocityMap L ∘ f)) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (le_refl j) (velocityMap L) f hf (fun r _ a => hfL r a) w
  have h := wordSobolevNorm_coordinates period q n 4 (velocityMap L ∘ f) hb hbL
  have hc (i : Fin 4) : coordinate 4 i ∘ (velocityMap L ∘ f) = L i ∘ f := rfl
  simp only [hc] at h
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ =>
    wordSobolevNorm_postcomp_le period q n (L i) (hL i) f hf hfL)
  exact h.trans (hs.trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]))

end EulerFunctionalVelocity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Bounded actual derivative-word blocks on the complete Sobolev scale. -/

noncomputable section

namespace EulerSobolevWordBlocks

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSobolevHeat EulerGaussianCylinderHeat EulerPressureSpatialRegularity
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A derivative word as an actual bounded map H^(q+n)→Hq, with its literal differentiation order. -/
def wordBlock (q : ℕ) : (n : ℕ) → (Fin n → Fin 4) →
    SobolevSpace period (q + n) →L[ℝ] SobolevSpace period q
  | 0, _ => ContinuousLinearMap.id ℝ (SobolevSpace period q)
  | n + 1, w => (wordBlock q n (Fin.init w)).comp (derivativeOperator period (q + n) (w (Fin.last n)))

/-- Actual word differentiation is contractive between the corresponding array norms. -/
theorem wordBlock_bound (q n : ℕ) (w : Fin n → Fin 4) (u : SobolevSpace period (q + n)) :
    ‖wordBlock period q n w u‖ ≤ ‖u‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih (Fin.init w) (derivativeOperator period (q + n) (w (Fin.last n)) u)).trans
      (derivativeOperator_bound period (w (Fin.last n)) u)

/-- The field underlying a derivative block is exactly its genuine derivative-word coordinate. -/
theorem wordBlock_value (q n : ℕ) (w : Fin n → Fin 4) (u : SobolevSpace period (q + n)) :
    value period (wordBlock period q n w u) = word period u (by omega : n ≤ q + n) w := by
  induction n with
  | zero =>
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    rfl
  | succ n ih =>
    change value period (wordBlock period q n (Fin.init w)
      (derivativeOperator period (q+n) (w (Fin.last n)) u)) = _
    rw [ih]
    change u.val ⟨⟨n+1, _⟩, Fin.snoc (Fin.init w) (w (Fin.last n))⟩ = _
    rw [Fin.snoc_init_self]
    rfl

/-- Every derivative block commutes with actual cylinder translation. -/
theorem wordBlock_translation (q n : ℕ) (w : Fin n → Fin 4)
    (a : LiftDomain period) (u : SobolevSpace period (q+n)) :
    wordBlock period q n w (sobolevTranslation period (q+n) a u) =
      sobolevTranslation period q a (wordBlock period q n w u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wordBlock period q n (Fin.init w)
      (derivativeOperator period (q+n) (w (Fin.last n)) (sobolevTranslation period (q+n+1) a u)) = _
    rw [derivativeOperator_translation, ih]
    rfl

/-- Every actual derivative block commutes with the Gaussian heat semigroup. -/
theorem wordBlock_heat (q n : ℕ) (w : Fin n → Fin 4)
    (v : ℝ≥0) (u : SobolevSpace period (q+n)) :
    wordBlock period q n w (heatOperator period (q+n) v u) =
      heatOperator period q v (wordBlock period q n w u) := by
  apply value_injective period
  rw [wordBlock_value, heatOperator_value, wordBlock_value]
  rfl

/-- Truncating a derivative block agrees with taking the same word after truncating its input. -/
theorem truncate_wordBlock (q n : ℕ) (w : Fin n → Fin 4)
    (u : SobolevSpace period (q+1+n)) :
    truncateOperator period q (wordBlock period (q+1) n w u) =
      wordBlock period q n w (restrictOperator period (by omega : q+n ≤ q+1+n) u) := by
  apply value_injective period
  rw [value_truncateOperator, wordBlock_value, wordBlock_value]
  rfl

end EulerSobolevWordBlocks
end
end EulerChunkUnit

section EulerChunkUnit

/-! Positive-time Gaussian heat has every actual Sobolev derivative, enabling genuine H∞ approximations. -/

noncomputable section

namespace EulerSobolevHeat

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerGaussianCylinderHeat
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderMollifier EulerMollifierRepresentative
  EulerMetricTransport EulerStrongSmoothJet EulerNoncompactTransport
open scoped Topology ContDiff NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Positive-time actual cylinder heat belongs to every finite Sobolev space, for every L² datum. -/
theorem cylinderHeat_all_orders (q : ℕ) (v : ℝ≥0) (hv : 0 < v) (f : LiftL2 period) :
    ∃ u : SobolevSpace period q, value period u = cylinderHeat period v f := by
  induction q generalizing v with
  | zero => exact ⟨ofJet period (SpatialJet.zero (cylinderHeat period v f)), value_ofJet period _⟩
  | succ q ih =>
    have hh : 0 < v/2 := div_pos hv (by norm_num)
    obtain ⟨u, hu⟩ := ih (v/2) hh
    refine ⟨heatGain period q (v/2) hh u, ?_⟩
    rw [heatGain_value, hu, cylinderHeat_semigroup, add_halves]

/-- Mollified positive-time heat has an actual smooth representative whose derivatives of every order are in L². -/
theorem mollified_heat_all_memLp (n : ℕ) (v : ℝ≥0) (hv : 0 < v) (f : LiftL2 period) :
    ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (smoothMollifier period n (cylinderHeat period v f))) 2 (liftMeasure period) := by
  intro j w
  obtain ⟨u, hu⟩ := cylinderHeat_all_orders period j v hv f
  have h := sobolevMollifier_word_ae period (le_refl j) n u w
  rw [hu] at h
  exact (Lp.memLp _).ae_eq h

/-- The earlier contractive high-regularity approximations are in fact genuine smooth H∞ fields. -/
theorem smoothApprox_representative_all {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    ∃ f : LiftDomain period → Vector3,
      (value period (smoothApprox period q n u) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f ∧
      (∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) ∧
      ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period) := by
  let v := smoothingVariance n+(smoothingVariance n+smoothingVariance n)
  have hv : 0 < v := add_pos_of_pos_of_nonneg (smoothingVariance_pos n) bot_le
  let f := smoothMollifier period n (cylinderHeat period v (value period u))
  refine ⟨f, ?_, smoothMollifier_smooth period n _, mollified_heat_all_memLp period n v hv (value period u)⟩
  have h := sobolevMollifier_representative period n
    (heatGainThree period q (smoothingVariance n) (smoothingVariance_pos n) u)
  rw [heatGainThree_value] at h
  exact h

end EulerSobolevHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual pressure inverse in unshifted Gevrey-weighted fixed Sobolev blocks. -/

noncomputable section

namespace EulerWeightedPressure

open Finset EulerPacketWeights EulerWeightedConvolution EulerGevrey

/-- The ordinary Gevrey product weight gains the reciprocal binomial coefficient. -/
theorem unshifted_weight_kernel (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (j l : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) :
    weight ρ (j+l) * ((j+l).choose l : ℝ) * (Rc^l * (l.factorial : ℝ)^2) * Z ≤
      (ρ*Rc)^l * (weight ρ j * Z) := by
  have he : weight ρ (j+l) * ((j+l).choose l : ℝ) * (Rc^l * (l.factorial : ℝ)^2) * Z =
      ((ρ*Rc)^l * (weight ρ j * Z)) / ((j+l).choose l : ℝ) := by
    rw [Nat.cast_choose ℝ (Nat.le_add_left l j)]
    simp only [Nat.add_sub_cancel_right]
    unfold weight
    rw [pow_add, mul_pow]
    field_simp [factorial_cast_ne_zero]
  have hc : (1 : ℝ) ≤ ((j+l).choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left l j)
  rw [he]
  exact div_le_self (mul_nonneg (pow_nonneg (mul_nonneg hρ.le hRc) l)
    (mul_nonneg (weight_pos hρ j).le hZ)) hc

/-- Positive-order coefficient terms are absorbed in the unshifted Gevrey sum with a constant independent of the cutoff. -/
theorem unshifted_weighted_inverse (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hM : 1 ≤ M) (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (N : ℕ) (A F Z : ℕ → ℝ) (_hF : ∀ n, 0 ≤ F n) (hZ : ∀ n, 0 ≤ Z n)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2)
    (hrec : ∀ n ≤ N, Z n ≤ M * (F n + ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1)))) :
    (∑ n ∈ range (N + 1), weight ρ n * Z n) ≤
      2 * M * ∑ n ∈ range (N + 1), weight ρ n * F n := by
  let v : ℕ → ℝ := fun n => weight ρ n
  have hv : ∀ n, 0 ≤ v n := fun n => (weight_pos hρ _).le
  have hq : 0 ≤ ρ * Rc := mul_nonneg hρ.le hRc
  have hhalf : ρ * Rc ≤ 1 / 2 := by nlinarith
  have hcomm : (∑ n ∈ range (N + 1), v n * ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))) ≤
      (2 * (ρ * Rc)) * ∑ j ∈ range (N + 1), v j * Z j := by
    calc
      _ = ∑ n ∈ range (N + 1), ∑ l ∈ range n,
          v n * (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1)) := by
        simp only [mul_sum, mul_assoc]
      _ ≤ ∑ n ∈ range (N + 1), ∑ l ∈ range n,
          (ρ * Rc) ^ (l + 1) * (v (n - (l + 1)) * Z (n - (l + 1))) := by
        apply sum_le_sum
        intro n hn
        apply sum_le_sum
        intro l hl
        have hln := mem_range.mp hl
        have hnN : n ≤ N := by have := mem_range.mp hn; omega
        have hcoeff := hA (l + 1) (by omega) (by omega)
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoeff
            (mul_nonneg (hv n) (Nat.cast_nonneg (n.choose (l + 1))))) (hZ (n - (l + 1)))
        have h2 := unshifted_weight_kernel ρ Rc hρ hRc (n - (l + 1)) (l + 1)
          (Z (n - (l + 1))) (hZ _)
        have he : n - (l + 1) + (l + 1) = n := by omega
        dsimp [v] at h1 ⊢
        exact h1.trans (by simpa only [he] using h2)
      _ ≤ _ := geometric_lower_triangle (ρ * Rc) hq hhalf N
        (fun j => v j * Z j) (fun j => mul_nonneg (hv j) (hZ j))
  have hs := sum_le_sum (s := range (N + 1)) (fun n hn =>
    mul_le_mul_of_nonneg_left (hrec n (by have := mem_range.mp hn; omega)) (hv n))
  have hsumid : (∑ n ∈ range (N + 1), v n * (M * (F n + ∑ l ∈ range n,
      (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))))) =
      M * ((∑ n ∈ range (N + 1), v n * F n) +
        ∑ n ∈ range (N + 1), v n * ∑ l ∈ range n,
          (n.choose (l + 1) : ℝ) * A (l + 1) * Z (n - (l + 1))) := by
    simp only [mul_add, sum_add_distrib, mul_sum, mul_left_comm, mul_comm]
  rw [hsumid] at hs
  have hzsum : 0 ≤ ∑ n ∈ range (N + 1), v n * Z n :=
    sum_nonneg (fun n _ => mul_nonneg (hv n) (hZ n))
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hzsum
  have hcomm' := mul_le_mul_of_nonneg_left hcomm (show 0 ≤ M by linarith)
  change (∑ n ∈ range (N + 1), v n * Z n) ≤ 2 * M * ∑ n ∈ range (N + 1), v n * F n
  nlinarith

end EulerWeightedPressure

namespace EulerH6Pressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerJetProductBounds EulerPressureJetIdentities EulerPressureSpatialRegularity
open scoped Topology

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

theorem pressure_unshifted_Hq_bound {s q : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (N : ℕ) (hN : N + q ≤ s) (hq : q ≤ s)
    (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (CoefficientJet.restrict K q hq).pressureConstant c ≤ M)
    (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N →
      coefficientBlock period K q l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2) :
    (∑ n ∈ Finset.range (N + 1), EulerPacketWeights.weight ρ n *
      blockNorm period (J.solvePressure K κ m c hc hpos) q n) ≤
      2 * M * ∑ n ∈ Finset.range (N + 1), EulerPacketWeights.weight ρ n *
        blockNorm period J q n := by
  apply EulerWeightedPressure.unshifted_weighted_inverse ρ Rc M hρ hRc hM hsmall N
    (coefficientBlock period K q) (blockNorm period J q)
    (blockNorm period (J.solvePressure K κ m c hc hpos) q)
    (fun _ => blockNorm_nonneg J) (fun _ => blockNorm_nonneg _) hcoeff
  intro n hn
  exact pressure_block_recurrence K J κ m c hc hpos hq (by omega) M hbase

end EulerH6Pressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual lower-base Sobolev bounds for the transport pressure, without an external derivative loss. -/

noncomputable section

namespace EulerH6Nonlinear

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerVectorCylinder EulerJetProductBounds EulerSpatialSobolevInverse
  EulerExternalTransportCommutator
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual H⁵ algebra constant for scalar-vector fields. -/
def lowerProductConstant (d : ℕ) : ℝ := (d : ℝ)*EulerGeneralCylinderAlgebra.algebraConstant period 5

theorem lowerProductConstant_nonneg (d : ℕ) : 0 ≤ lowerProductConstant period d :=
  mul_nonneg (Nat.cast_nonneg d) (EulerGeneralCylinderAlgebra.algebraConstant_nonneg period 5)

/-- External derivatives of the genuine product obey the same binomial rule at base H⁵. -/
theorem product_wordH5Norm_bound (q n : ℕ)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    wordSobolevNorm period 5 n (fun x => f x • g x) ≤
      lowerProductConstant period q * leibnizConvolution
        (fun l => wordSobolevNorm period 5 l f) (fun l => wordSobolevNorm period 5 l g) n := by
  induction n generalizing f g with
  | zero =>
    simpa [leibnizConvolution, lowerProductConstant, mul_assoc] using
      EulerH5CylinderAlgebra.cylinder_Hq_scalar_vector_product period (by norm_num : 5 ≤ 5) q f g hf hg (fun j _ w => hfL2 j w) (fun j _ w => hgL2 j w)
  | succ n ih =>
    rw [wordSobolevNorm_succ]
    calc
      _ ≤ ∑ i : Fin 4, lowerProductConstant period q *
          (leibnizConvolution
            (fun l => wordSobolevNorm period 5 l (fieldDerivative period (standardDirection i) f))
            (fun l => wordSobolevNorm period 5 l g) n +
           leibnizConvolution
            (fun l => wordSobolevNorm period 5 l f)
            (fun l => wordSobolevNorm period 5 l (fieldDerivative period (standardDirection i) g)) n) := by
        apply Finset.sum_le_sum
        intro i _
        rw [fieldDerivative_smul period _ f g hf hg]
        have hdf := fieldDerivative_smooth period (standardDirection i) f hf
        have hdg := fieldDerivative_smooth period (standardDirection i) g hg
        have hdfL2 := derivative_all_memLp period f hfL2 i
        have hdgL2 := derivative_all_memLp period g hgL2 i
        exact (wordSobolevNorm_add_le period 5 n
          (fun x => fieldDerivative period (standardDirection i) f x • g x)
          (fun x => f x • fieldDerivative period (standardDirection i) g x)
          (fun x => (hdf x).smul (hg x))
          (fun x => (hf x).smul (hdg x))
          (product_all_memLp period q _ g hdf hg hdfL2 hgL2)
          (product_all_memLp period q f _ hf hdg hfL2 hdgL2)).trans
          ((add_le_add (ih _ _ hdf hg hdfL2 hgL2) (ih _ _ hf hdg hfL2 hdgL2)).trans_eq (mul_add ..).symm)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib,
          sum_leibnizConvolution_left, sum_leibnizConvolution_right]
        simp_rw [← wordSobolevNorm_succ]
        rw [leibnizConvolution_succ, add_comm]


/-- One fixed coordinate derivative in H⁵ is controlled by the actual H⁶ norm. -/
theorem derivative_H5_le_H6 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : LiftDomain period → F) :
    liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f) ≤ 1365 * liftSobolevNorm period 6 f := by
  have h : liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) f) ≤
      ∑ r ∈ Finset.range (5+1), ∑ _w : Fin r → Fin 4, liftSobolevNorm period 6 f := by
    apply Finset.sum_le_sum
    intro r hr
    apply Finset.sum_le_sum
    intro w _
    obtain ⟨v, hv⟩ := iteratedFieldDerivative_comp_exists period w (fun _ : Fin 1 => i) f
    change (eLpNorm (iteratedFieldDerivative period w (iteratedFieldDerivative period (fun _ : Fin 1 => i) f)) 2 (liftMeasure period)).toReal ≤ _
    rw [hv]
    exact word_L2_le_liftSobolevNorm period (by have := Finset.mem_range.mp hr; omega) v f
  apply h.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Finset.sum_range_succ]
  ring

/-- Raising the external count by one while lowering the fixed base index consumes no higher Sobolev norm. -/
theorem lower_word_shift_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    wordSobolevNorm period 5 (n+1) f ≤ 5460 * wordSobolevNorm period 6 n f := by
  rw [wordSobolevNorm_succ]
  unfold wordSobolevNorm
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    derivative_H5_le_H6 period i (iteratedFieldDerivative period w f))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have he : (∑ i : Fin 4, liftSobolevNorm period 5
      (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) f))) =
      ∑ i : Fin 4, liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) (iteratedFieldDerivative period w f)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [word_derivative_comm period w (standardDirection i) f hf]
  rw [he]
  exact h.trans_eq (by ring)

/-- Monotonicity in the fixed Sobolev index, at every external word order. -/
theorem wordSobolevNorm_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : ℕ} (hpq : p ≤ q) (n : ℕ) (f : LiftDomain period → F) :
    wordSobolevNorm period p n f ≤ wordSobolevNorm period q n f :=
  Finset.sum_le_sum fun _ _ => liftSobolevNorm_mono period hpq _

/-- The actual transport source in the lower fixed Sobolev norm. -/
theorem transport_wordH5Norm_bound (q n : ℕ)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Domain q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    wordSobolevNorm period 5 n (transportField period q b e) ≤
      lowerProductConstant period q * leibnizConvolution
        (fun l => wordSobolevNorm period 5 l b) (fun l => wordSobolevNorm period 5 (l + 1) e) n := by
  have hbi (i : Fin 4) := postcomp_smooth period (coordinate 4 i) b hb
  have hbiL2 (i : Fin 4) : ∀ j, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w (coordinate 4 i ∘ b)) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (show j ≤ j by omega) _ b hb (fun r _ v => hbL2 r v) w
  have hs := wordSobolevNorm_sum_le period Finset.univ 5 n
    (fun i x => b x i • fieldDerivative period (standardDirection i) e x)
    (fun i _ x => (hbi i x).smul (fieldDerivative_smooth period _ e he x))
    (fun i _ => product_all_memLp period q (coordinate 4 i ∘ b) _ (hbi i)
      (fieldDerivative_smooth period _ e he) (hbiL2 i) (derivative_all_memLp period e heL2 i))
  apply hs.trans
  calc
    _ ≤ ∑ i : Fin 4, lowerProductConstant period q * leibnizConvolution
        (fun l => wordSobolevNorm period 5 l b)
        (fun l => wordSobolevNorm period 5 l (fieldDerivative period (standardDirection i) e)) n := by
      apply Finset.sum_le_sum
      intro i _
      have hp := product_wordH5Norm_bound period q n (coordinate 4 i ∘ b) _ (hbi i)
        (fieldDerivative_smooth period _ e he) (hbiL2 i) (derivative_all_memLp period e heL2 i)
      apply hp.trans
      apply mul_le_mul_of_nonneg_left _ (lowerProductConstant_nonneg period q)
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (wordSobolevNorm_postcomp_le period 5 l (coordinate 4 i) (coordinate_norm_le 4 i) b hb hbL2)
          (Nat.cast_nonneg _)) (wordSobolevNorm_nonneg period 5 (n-l) _)
    _ = _ := by
      rw [← Finset.mul_sum, sum_leibnizConvolution_right]
      simp_rw [← wordSobolevNorm_succ]

/-- The pressure's H⁵ source uses only H⁶ velocity at the same external order. -/
theorem transport_lower_no_loss (n : ℕ)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    wordSobolevNorm period 5 n (transportField period 3 b e) ≤
      (5460 * lowerProductConstant period 3) * leibnizConvolution
        (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 l e) n := by
  apply (transport_wordH5Norm_bound period 3 n b e hb he hbL heL).trans
  have hconv : leibnizConvolution (fun l => wordSobolevNorm period 5 l b)
      (fun l => wordSobolevNorm period 5 (l+1) e) n ≤
      5460 * leibnizConvolution (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 l e) n := by
    unfold leibnizConvolution
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    have h := mul_le_mul
      (mul_le_mul_of_nonneg_left (wordSobolevNorm_mono period (by norm_num : 5 ≤ 6) l b) (Nat.cast_nonneg (n.choose l)))
      (lower_word_shift_le period (n-l) e he) (wordSobolevNorm_nonneg period 5 (n-l+1) e)
      (mul_nonneg (Nat.cast_nonneg (n.choose l)) (wordSobolevNorm_nonneg period 6 l b))
    exact h.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hconv (lowerProductConstant_nonneg period 3)).trans_eq (by ring)

end EulerH6Nonlinear
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual unshifted Gevrey product and lower-pressure estimates with constants independent of truncation. -/

noncomputable section

namespace EulerWeightedConvolution

open Finset EulerPacketWeights EulerJetProductBounds

/-- The ordinary Gevrey-two product weight is submultiplicative after paying the binomial coefficient. -/
theorem unshifted_product_term (ρ : ℝ) (hρ : 0 < ρ) (j l : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    weight ρ (j+l) * ((j+l).choose l : ℝ) * a*b ≤ (weight ρ l*a)*(weight ρ j*b) := by
  have he : weight ρ (j+l) * ((j+l).choose l : ℝ) * a*b =
      ((weight ρ l*a)*(weight ρ j*b))/((j+l).choose l : ℝ) := by
    rw [Nat.cast_choose ℝ (Nat.le_add_left l j)]
    simp only [Nat.add_sub_cancel_right]
    unfold weight
    rw [pow_add]
    field_simp [factorial_cast_ne_zero]
  have hc : (1 : ℝ) ≤ ((j+l).choose l : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left l j)
  rw [he]
  exact div_le_self (mul_nonneg (mul_nonneg (weight_pos hρ l).le ha) (mul_nonneg (weight_pos hρ j).le hb)) hc

/-- The actual binomial product convolution is bounded in unshifted Gevrey sums with constant one. -/
theorem unshifted_product_sum (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ) (A B : ℕ → ℝ)
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n) :
    (∑ n ∈ range (N+1), weight ρ n * leibnizConvolution A B n) ≤
      (∑ l ∈ range (N+1), weight ρ l*A l)*(∑ j ∈ range (N+1), weight ρ j*B j) := by
  calc
    _ = ∑ n ∈ range (N+1), ∑ l ∈ range (n+1), weight ρ n*(n.choose l : ℝ)*A l*B (n-l) := by
      simp only [leibnizConvolution, mul_sum, mul_assoc]
    _ ≤ ∑ n ∈ range (N+1), ∑ l ∈ range (n+1), (weight ρ l*A l)*(weight ρ (n-l)*B (n-l)) := by
      apply sum_le_sum
      intro n _
      apply sum_le_sum
      intro l hl
      have he : n-l+l = n := by have := mem_range.mp hl; omega
      simpa only [he] using unshifted_product_term ρ hρ (n-l) l (A l) (B (n-l)) (hA l) (hB (n-l))
    _ ≤ _ := EulerH6Pressure.triangle_sum_le_product N _ _
      (fun l => mul_nonneg (weight_pos hρ l).le (hA l)) (fun j => mul_nonneg (weight_pos hρ j).le (hB j))

end EulerWeightedConvolution

namespace EulerH6Nonlinear

open MeasureTheory InnerProductSpace EulerSobolev EulerCylinderSobolev EulerLiftedGradientSpace EulerMetricTransport
  EulerSpatialSobolevInverse EulerJetProductBounds EulerPacketWeights EulerH6Pressure EulerWeightedConvolution
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual scalar-vector product is bounded in every finite unshifted H⁶ Gevrey sum. -/
theorem product_unshifted_weighted_bound (d N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain d)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    (∑ n ∈ Finset.range (N+1), weight ρ n * wordSobolevNorm period 6 n (fun x => f x • g x)) ≤
      productConstant period d * (∑ l ∈ Finset.range (N+1), weight ρ l*wordSobolevNorm period 6 l f)*
        (∑ j ∈ Finset.range (N+1), weight ρ j*wordSobolevNorm period 6 j g) := by
  have h := Finset.sum_le_sum (s := Finset.range (N+1)) (fun n _ => mul_le_mul_of_nonneg_left
    (product_wordSobolevNorm_bound period d n f g hf hg hfL hgL) (weight_pos hρ n).le)
  have he : (∑ n ∈ Finset.range (N+1), weight ρ n*(productConstant period d*leibnizConvolution
      (fun l => wordSobolevNorm period 6 l f) (fun l => wordSobolevNorm period 6 l g) n)) =
      productConstant period d * ∑ n ∈ Finset.range (N+1), weight ρ n*leibnizConvolution
        (fun l => wordSobolevNorm period 6 l f) (fun l => wordSobolevNorm period 6 l g) n := by
    simp only [Finset.mul_sum, mul_left_comm]
  rw [he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (unshifted_product_sum ρ hρ N _ _
    (fun l => wordSobolevNorm_nonneg period 6 l f) (fun l => wordSobolevNorm_nonneg period 6 l g))
    (productConstant_nonneg period d)).trans_eq (mul_assoc _ _ _).symm)

/-- The actual transport source in H⁵ is bounded by H⁶ energies at the same external cutoff. -/
theorem transport_lower_weighted_bound (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period)) :
    (∑ n ∈ Finset.range (N+1), weight ρ n*wordSobolevNorm period 5 n (transportField period 3 b e)) ≤
      (5460*lowerProductConstant period 3)*
        (∑ l ∈ Finset.range (N+1), weight ρ l*wordSobolevNorm period 6 l b)*
        (∑ j ∈ Finset.range (N+1), weight ρ j*wordSobolevNorm period 6 j e) := by
  have h := Finset.sum_le_sum (s := Finset.range (N+1)) (fun n _ => mul_le_mul_of_nonneg_left
    (transport_lower_no_loss period n b e hb he hbL heL) (weight_pos hρ n).le)
  have hfac : (∑ n ∈ Finset.range (N+1), weight ρ n*((5460*lowerProductConstant period 3)*leibnizConvolution
      (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 l e) n)) =
      (5460*lowerProductConstant period 3)* ∑ n ∈ Finset.range (N+1), weight ρ n*leibnizConvolution
        (fun l => wordSobolevNorm period 6 l b) (fun l => wordSobolevNorm period 6 l e) n := by
    simp only [Finset.mul_sum, mul_left_comm]
  rw [hfac] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (unshifted_product_sum ρ hρ N _ _
    (fun l => wordSobolevNorm_nonneg period 6 l b) (fun l => wordSobolevNorm_nonneg period 6 l e))
    (mul_nonneg (by norm_num) (lowerProductConstant_nonneg period 3))).trans_eq (mul_assoc _ _ _).symm)

end EulerH6Nonlinear

namespace EulerH6Pressure

open MeasureTheory EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerJetProductBounds EulerPacketWeights

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

/-- Actual coefficient multiplication has its unshifted weighted fixed-Sobolev bound. -/
theorem multiply_block_weighted_bound {s q : ℕ} {A : SmoothCoefficient period} {f : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period directions s f)
    (N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ) :
    (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (EulerSpatialSobolevInverse.SpatialJet.multiply K J) q n) ≤
      (∑ l ∈ Finset.range (N+1), weight ρ l*coefficientBlock period K q l)*
        (∑ j ∈ Finset.range (N+1), weight ρ j*blockNorm period J q j) := by
  have h := Finset.sum_le_sum (s := Finset.range (N+1)) (fun n hn => mul_le_mul_of_nonneg_left
    (multiply_blockNorm_bound K J (by have := Finset.mem_range.mp hn; omega : n+q ≤ s)) (weight_pos hρ n).le)
  exact h.trans (EulerWeightedConvolution.unshifted_product_sum ρ hρ N _ _
    (fun _ => coefficientBlock_nonneg K) (fun _ => blockNorm_nonneg J))

end EulerH6Pressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Source18 for the actual coercively constructed pressure of the nonlinear transport source. -/

noncomputable section

namespace EulerH6Nonlinear

open MeasureTheory InnerProductSpace EulerSobolev EulerCylinderSobolev EulerCylinderAlgebra
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives EulerVectorCylinder
  EulerJetProductBounds EulerSpatialSobolevInverse EulerPacketWeights EulerH6Pressure
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Actual strong-jet Hq blocks equal the classical external-word Hq norms of any smooth representative. -/
theorem blockNorm_eq_classical {s q n : ℕ} {U : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection s U) (h : n + q ≤ s)
    (f : LiftDomain period → Vector3)
    (hrep : (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    blockNorm period J q n = wordSobolevNorm period q n f := by
  rw [blockNorm_eq_word_sizes J h]
  apply Finset.sum_congr rfl
  intro w _
  rw [sobolevSize_eq period (EulerH6Pressure.SpatialJet.derivativeJet J w h)]
  exact EulerStrongSmoothJet.jet_sobolevNorm_eq period (J.word w)
    (EulerH6Pressure.SpatialJet.derivativeJet J w h) (iteratedFieldDerivative period w f)
    (EulerStrongSmoothJet.jet_word_ae period (by omega) U J w f hrep hf)
    (iteratedFieldDerivative_smooth period w f hf)

/-- Source18's shifted H⁶ estimate for the genuine pressure of b·∇e.
The largest velocity order is N+1 and the largest pressure order is N. -/
theorem nonlinear_pressure_shifted_bound {s : ℕ} {A : SmoothCoefficient period} {F : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection s F)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (N : ℕ) (hN : N + 6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period))
    (hsource : (F : LiftDomain period → Vector3) =ᵐ[liftMeasure period] transportField period 3 b e) :
    (∑ n ∈ Finset.range (N+1), ((n+1 : ℕ) : ℝ) * weight ρ (n+1) *
      blockNorm period (J.solvePressure K κ m c hc hpos) 6 n) ≤
      4 * M * productConstant period 3 *
        (∑ l ∈ Finset.range (N+2), weight ρ l * wordSobolevNorm period 6 l b) *
        (∑ j ∈ Finset.range (N+2), (j : ℝ) * weight ρ j * wordSobolevNorm period 6 j e) := by
  have hFs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (transportField period 3 b e) x) := by
    apply smooth_sum period Finset.univ
    intro i _ x
    exact (postcomp_smooth period (coordinate 4 i) b hb x).smul (fieldDerivative_smooth period _ e he x)
  have heq : (∑ n ∈ Finset.range (N+1), ((n+1 : ℕ) : ℝ) * weight ρ (n+1) * blockNorm period J 6 n) =
      ∑ n ∈ Finset.range (N+1), ((n+1 : ℕ) : ℝ) * weight ρ (n+1) *
        wordSobolevNorm period 6 n (transportField period 3 b e) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [blockNorm_eq_classical period J (by have := Finset.mem_range.mp hn; omega) _ hsource hFs]
  have hp := pressure_shifted_Hq_bound K J κ m c hc hpos N hN (by omega)
    ρ Rc M hρ hRc hM hbase hsmall hcoeff
  rw [heq] at hp
  have ht := mul_le_mul_of_nonneg_left
    (transport_shifted_weighted_bound period 3 (N+1) ρ hρ b e hb he hbL2 heL2)
    (show 0 ≤ 2*M by linarith)
  exact hp.trans (ht.trans_eq (by ring))

end EulerH6Nonlinear
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual complete Sobolev product obeys the finite Gevrey H⁶ algebra bound, including nonsmooth inputs. -/

noncomputable section

namespace EulerSobolevGevreyProduct

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerSobolevL2Product EulerH6Nonlinear
  EulerH6Pressure EulerJetProductBounds EulerPacketWeights EulerSobolevHeat EulerVectorCylinder
open scoped Topology ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

local instance gevreySobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance gevreySobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The external Hq block is a continuous function of the actual finite Sobolev class. -/
theorem continuous_blockNorm {s q n : ℕ} (h : n+q ≤ s) :
    Continuous (fun u : SobolevSpace period s => blockNorm period (toJet period u) q n) := by
  unfold blockNorm
  apply continuous_finsetSum
  intro r hr
  have hnr : n+r ≤ s := by have := Finset.mem_range.mp hr; omega
  simp only [levelNorm_eq_words]
  apply continuous_finsetSum
  intro w _
  have he : (fun u : SobolevSpace period s => ‖(toJet period u).word w‖) =
      fun u => ‖wordOperator period (q := s) ⟨⟨n+r, Nat.lt_succ_of_le hnr⟩, w⟩ u‖ := by
    funext u
    rw [toJet_word period u hnr]
    rfl
  rw [he]
  exact (wordOperator period (q := s) ⟨⟨n+r, Nat.lt_succ_of_le hnr⟩, w⟩).continuous.norm

/-- Every truncated weighted block norm is continuous on its genuine Sobolev domain. -/
theorem continuous_weighted_blockNorm {s q : ℕ} (N : ℕ) (h : N+q ≤ s) (ρ : ℝ) :
    Continuous (fun u : SobolevSpace period s =>
      ∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period u) q n) := by
  apply continuous_finsetSum
  intro n hn
  exact (continuous_blockNorm period (by have := Finset.mem_range.mp hn; omega : n+q ≤ s)).const_mul _

/-- On actual smooth H∞ representatives, the complete product has the cutoff-independent weighted H⁶ bound. -/
theorem product_weighted_bound_smooth {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v : SobolevSpace period s) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period (productHq period hs L hL u v)) 6 n) ≤
      productConstant period 3 * (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period u) 6 n) *
        (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period v) 6 n) := by
  have hLf := postcomp_smooth period L f hf
  have hLfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w (L ∘ f)) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (le_refl j) L f hf (fun r _ a => hfL r a) w
  have hp : (value period (productHq period hs L hL u v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      (fun x => L (f x) • g x) := by
    filter_upwards [productHq_ae period hs L hL u v, hu, hv] with x hx hux hvx
    rw [hx, hux, hvx]
  have hps : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun x => L (f x) • g x) x) :=
    fun x => (hLf x).smul (hg x)
  have heq (a : SobolevSpace period s) (b : LiftDomain period → Vector3)
      (ha : (value period a : LiftDomain period → Vector3) =ᵐ[liftMeasure period] b)
      (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x)) :
      (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period a) 6 n) =
        ∑ n ∈ Finset.range (N+1), weight ρ n * wordSobolevNorm period 6 n b := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [blockNorm_eq_classical period (toJet period a) (by have := Finset.mem_range.mp hn; omega) b ha hb]
  rw [heq _ _ hp hps, heq u f hu hf, heq v g hv hg]
  apply (product_unshifted_weighted_bound period 3 N ρ hρ (L ∘ f) g hLf hg hLfL hgL).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun n _ =>
    mul_nonneg (weight_pos hρ n).le (wordSobolevNorm_nonneg period 6 n g))
  apply mul_le_mul_of_nonneg_left _ (productConstant_nonneg period 3)
  apply Finset.sum_le_sum
  intro n _
  exact mul_le_mul_of_nonneg_left (wordSobolevNorm_postcomp_le period 6 n L hL f hf hfL) (weight_pos hρ n).le

/-- Continuity of the actual product in both finite-Sobolev inputs. -/
theorem continuous_product {s : ℕ} (hs : 6 ≤ s) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    Continuous (fun p : SobolevSpace period s × SobolevSpace period s => productHq period hs L hL p.1 p.2) :=
  (productHqBilinear period hs L hL).continuous₂

/-- The cutoff-independent Gevrey product bound holds for actual finite Sobolev inputs, by genuine H∞ approximation and continuity. -/
theorem product_weighted_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (u v : SobolevSpace period s) :
    (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period (productHq period hs L hL u v)) 6 n) ≤
      productConstant period 3 * (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period u) 6 n) *
        (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period v) 6 n) := by
  let U : ℕ → SobolevSpace period s := fun n => restrictOperator period (by omega : s ≤ s+3) (smoothApprox period s n u)
  let V : ℕ → SobolevSpace period s := fun n => restrictOperator period (by omega : s ≤ s+3) (smoothApprox period s n v)
  let W := fun a : SobolevSpace period s => ∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period a) 6 n
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hW : Continuous W := continuous_weighted_blockNorm period N hN ρ
  have hp : Filter.Tendsto (fun n => productHq period hs L hL (U n) (V n)) Filter.atTop
      (𝓝 (productHq period hs L hL u v)) :=
    by
      have hpairs : Filter.Tendsto (fun n => (U n, V n)) Filter.atTop (𝓝 (u,v)) := hU.prodMk_nhds hV
      have hcont : Filter.Tendsto
          (fun p : SobolevSpace period s × SobolevSpace period s => productHq period hs L hL p.1 p.2)
          (𝓝 (u,v)) (𝓝 (productHq period hs L hL u v)) := (continuous_product period hs L hL).tendsto (u,v)
      have hcomp := hcont.comp hpairs
      exact hcomp
  have hleft : Filter.Tendsto (fun n => W (productHq period hs L hL (U n) (V n))) Filter.atTop
      (𝓝 (W (productHq period hs L hL u v))) := (hW.tendsto _).comp hp
  have hright : Filter.Tendsto (fun n => productConstant period 3 * W (U n) * W (V n)) Filter.atTop
      (𝓝 (productConstant period 3 * W u * W v)) :=
    ((hW.tendsto u |>.comp hU).const_mul (productConstant period 3)).mul (hW.tendsto v |>.comp hV)
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  exact product_weighted_bound_smooth period hs N hN ρ hρ L hL (U n) (V n) f g hf hg hfs hgs hfL hgL

end EulerSobolevGevreyProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual coefficient multiplication and the coercive projected pressure inverse as Sobolev CLMs. -/

noncomputable section

namespace EulerSobolevCoefficientPressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerCoerciveProjection EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderSobolevSpace

variable (period : ℝ) [Fact (0 < period)]

/-- A genuine jet has exactly its source derivative-sum norm when regarded as a complete Sobolev element. -/
theorem sumNorm_ofJet {q : ℕ} {f : LiftL2 period} (J : SpatialJet period standardDirection q f) :
    sumNorm period (ofJet period J) = J.sobolevNorm := by
  rw [sumNorm_eq_jet]
  exact EulerH6Pressure.SpatialJet.norm_unique (toJet period (ofJet period J)) J (value_ofJet period J)

/-- An L² operator with a genuine derivative-jet construction acts on the complete Sobolev space. -/
def jetLift {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (Jmap : ∀ {f : LiftL2 period}, SpatialJet period standardDirection q f →
      SpatialJet period standardDirection q (A f))
    (u : SobolevSpace period q) : SobolevSpace period q := ofJet period (Jmap (toJet period u))

/-- The jet lift has exactly the original L² value. -/
@[simp]
theorem jetLift_value {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (Jmap : ∀ {f : LiftL2 period}, SpatialJet period standardDirection q f →
      SpatialJet period standardDirection q (A f)) (u : SobolevSpace period q) :
    value period (jetLift period A Jmap u) = A (value period u) := value_ofJet period _

/-- The actual jet estimate controls the complete Sobolev operator norm. -/
theorem jetLift_bound {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (Jmap : ∀ {f : LiftL2 period}, SpatialJet period standardDirection q f →
      SpatialJet period standardDirection q (A f)) (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ {f : LiftL2 period} (J : SpatialJet period standardDirection q f),
      (Jmap J).sobolevNorm ≤ C * J.sobolevNorm) (u : SobolevSpace period q) :
    ‖jetLift period A Jmap u‖ ≤ (C * (Fintype.card (SobolevWord q) : ℝ)) * ‖u‖ := by
  have h := norm_le_sumNorm period (jetLift period A Jmap u)
  rw [jetLift, sumNorm_ofJet] at h
  have hj := hJ (toJet period u)
  rw [← sumNorm_eq_jet] at hj
  exact (h.trans hj).trans ((mul_le_mul_of_nonneg_left (sumNorm_le_card_norm period u) hC).trans_eq
    (mul_assoc _ _ _).symm)

/-- Uniqueness of derivative arrays makes a genuine L² jet lift linear. -/
def jetLiftLinearMap (q : ℕ) (A : LiftL2 period →L[ℝ] LiftL2 period)
    (Jmap : ∀ {f : LiftL2 period}, SpatialJet period standardDirection q f →
      SpatialJet period standardDirection q (A f)) : SobolevSpace period q →ₗ[ℝ] SobolevSpace period q where
  toFun := jetLift period A Jmap
  map_add' := by
    intro u v
    apply value_injective period
    change value period (jetLift period A Jmap (u + v)) =
      value period (jetLift period A Jmap u) + value period (jetLift period A Jmap v)
    simp only [jetLift_value]
    exact map_add A _ _
  map_smul' := by
    intro r u
    apply value_injective period
    change value period (jetLift period A Jmap (r • u)) = r • value period (jetLift period A Jmap u)
    simp only [jetLift_value]
    exact map_smul A r _

/-- The bounded continuous lift of an actual L² operator with proved derivative-jet estimates. -/
def jetLiftOperator (q : ℕ) (A : LiftL2 period →L[ℝ] LiftL2 period)
    (Jmap : ∀ {f : LiftL2 period}, SpatialJet period standardDirection q f →
      SpatialJet period standardDirection q (A f)) (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ {f : LiftL2 period} (J : SpatialJet period standardDirection q f),
      (Jmap J).sobolevNorm ≤ C * J.sobolevNorm) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  (jetLiftLinearMap period q A Jmap).mkContinuous (C * (Fintype.card (SobolevWord q) : ℝ))
    (jetLift_bound period A Jmap C hC hJ)

/-- Actual multiplication by a smooth bounded coefficient, as a Sobolev continuous linear map. -/
def coefficientSobolevOperator {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  jetLiftOperator period q A.operator (SpatialJet.multiply K) K.productConstant K.productConstant_nonneg
    (SpatialJet.multiply_norm_le K)

/-- The coefficient Sobolev operator is represented by literal pointwise coefficient multiplication. -/
@[simp]
theorem coefficientSobolevOperator_value {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (u : SobolevSpace period q) :
    value period (coefficientSobolevOperator period K u) = A.operator (value period u) :=
  jetLift_value period A.operator (SpatialJet.multiply K) u

/-- The existing Lax–Milgram pressure inverse as an ambient L² continuous linear map. -/
def pressureL2Operator (A : SmoothCoefficient period) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) :
    LiftL2 period →L[ℝ] LiftL2 period :=
  (gradientSpace period κ m).subtypeL.comp
    (pressureSolver (gradientSpace period κ m) A.operator c hc
      (coefficientOperator_coercive A.coefficient A.measurable A.bound A.norm_bound c hpos))

/-- The bounded L² pressure operator agrees with the already constructed actual coercive pressure. -/
@[simp]
theorem pressureL2Operator_apply (A : SmoothCoefficient period) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (f : LiftL2 period) :
    pressureL2Operator period A κ m c hc hpos f = A.pressure κ m c hc hpos f := rfl

/-- The genuine coercive projected pressure inverse is a bounded map on every finite Sobolev space. -/
def pressureSobolevOperator {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  jetLiftOperator period q (pressureL2Operator period A κ m c hc hpos)
    (fun J => J.solvePressure K κ m c hc hpos) (K.pressureConstant c) (K.pressureConstant_nonneg c hc)
    (fun J => J.solvePressure_norm_le K κ m c hc hpos)

/-- The Sobolev pressure is exactly the actual coercive L² pressure on underlying fields. -/
@[simp]
theorem pressureSobolevOperator_value {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    value period (pressureSobolevOperator period K κ m c hc hpos u) = A.pressure κ m c hc hpos (value period u) :=
  jetLift_value period (pressureL2Operator period A κ m c hc hpos)
    (fun J => J.solvePressure K κ m c hc hpos) u

/-- The explicit finite-order pressure bound on the complete Sobolev norm. -/
theorem pressureSobolevOperator_bound {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    ‖pressureSobolevOperator period K κ m c hc hpos u‖ ≤
      (K.pressureConstant c * (Fintype.card (SobolevWord q) : ℝ)) * ‖u‖ :=
  jetLift_bound period _ _ _ (K.pressureConstant_nonneg c hc)
    (fun J => J.solvePressure_norm_le K κ m c hc hpos) u

/-- Subtracting the actual coefficient-weighted pressure defines the projected Euler forcing. -/
def projectedSourceOperator {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  ContinuousLinearMap.id ℝ _ -
    (coefficientSobolevOperator period K).comp (pressureSobolevOperator period K κ m c hc hpos)

/-- The projected forcing has the literal pressure-corrected L² value. -/
@[simp]
theorem projectedSourceOperator_value {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    value period (projectedSourceOperator period K κ m c hc hpos u) =
      value period u - A.operator (A.pressure κ m c hc hpos (value period u)) := by
  change value period u - value period
    (coefficientSobolevOperator period K (pressureSobolevOperator period K κ m c hc hpos u)) = _
  rw [coefficientSobolevOperator_value, pressureSobolevOperator_value]

/-- The actual pressure correction cancels the lifted gradient projection of the source. -/
theorem projectedSource_gradient_zero {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    gradientProjection period κ m (value period (projectedSourceOperator period K κ m c hc hpos u)) = 0 := by
  rw [projectedSourceOperator_value, map_sub]
  have h := liftedPressure_equation period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos
    (value period u)
  change gradientProjection period κ m (A.operator (A.pressure κ m c hc hpos (value period u))) =
    gradientProjection period κ m (value period u) at h
  rw [h, sub_self]

end EulerSobolevCoefficientPressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual coefficient and pressure operators on finite weighted Sobolev sums. -/

noncomputable section

namespace EulerSobolevGevreyOperators

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevL2Product EulerH6Nonlinear EulerH6Pressure EulerJetProductBounds
  EulerPacketWeights EulerSobolevGevreyProduct EulerSobolevCoefficientPressure EulerPressureJetIdentities
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The truncated Gevrey sum of genuine fixed-order Sobolev blocks. -/
def weightedNorm {s : ℕ} (q N : ℕ) (ρ : ℝ) (u : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period (toJet period u) q n

/-- Weighted coefficient derivative bounds in the same fixed base norm. -/
def weightedCoefficient {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A) (q N : ℕ) (ρ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N+1), weight ρ n * coefficientBlock period K q n

theorem weightedNorm_nonneg {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (u : SobolevSpace period s) :
    0 ≤ weightedNorm period q N ρ u :=
  Finset.sum_nonneg fun n _ => mul_nonneg (weight_pos hρ n).le (blockNorm_nonneg _)

omit [Fact (0 < period)] in
theorem weightedCoefficient_nonneg {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A) (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    0 ≤ weightedCoefficient period K q N ρ :=
  Finset.sum_nonneg fun n _ => mul_nonneg (weight_pos hρ n).le (coefficientBlock_nonneg _)

/-- A genuine fixed-order block is independent of the chosen derivative-jet construction. -/
theorem blockNorm_unique {s t q n : ℕ} {f g : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection s f)
    (K : EulerSpatialSobolevInverse.SpatialJet period standardDirection t g)
    (hfg : f=g) (hs : n+q ≤ s) (ht : n+q ≤ t) :
    blockNorm period J q n = blockNorm period K q n := by
  unfold blockNorm
  apply Finset.sum_congr rfl
  intro r hr
  rw [levelNorm_eq_words, levelNorm_eq_words]
  apply Finset.sum_congr rfl
  intro w _
  rw [EulerPressureJetIdentities.SpatialJet.word_unique J K hfg
    (by have := Finset.mem_range.mp hr; omega) (by have := Finset.mem_range.mp hr; omega) w]

/-- The actual complete Sobolev weighted norm satisfies the triangle inequality at every valid cutoff. -/
theorem weightedNorm_add_le {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (u v : SobolevSpace period s) :
    weightedNorm period q N ρ (u+v) ≤ weightedNorm period q N ρ u + weightedNorm period q N ρ v := by
  unfold weightedNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  rw [blockNorm_unique period (toJet period (u+v)) ((toJet period u).add (toJet period v)) rfl
    (by have := Finset.mem_range.mp hn; omega) (by have := Finset.mem_range.mp hn; omega), ← mul_add]
  exact mul_le_mul_of_nonneg_left (blockNorm_add_le _ _) (weight_pos hρ n).le

/-- The zero Sobolev field has zero weighted energy. -/
theorem weightedNorm_zero {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) :
    weightedNorm period q N ρ (0 : SobolevSpace period s) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  have hz : blockNorm period (toJet period (0 : SobolevSpace period s)) q n = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rw [levelNorm_eq_words]
    apply Finset.sum_eq_zero
    intro w _
    rw [toJet_word period (0 : SobolevSpace period s) (by have := Finset.mem_range.mp hn; have := Finset.mem_range.mp hr; omega)]
    change ‖(0 : LiftL2 period)‖ = 0
    exact norm_zero
  rw [hz, mul_zero]

/-- The actual finite weighted Sobolev norm is subadditive on finite sums. -/
theorem weightedNorm_sum_le {s : ℕ} {ι : Type*} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (S : Finset ι) (u : ι → SobolevSpace period s) :
    weightedNorm period q N ρ (∑ i ∈ S, u i) ≤ ∑ i ∈ S, weightedNorm period q N ρ (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, weightedNorm_zero period q N hN ρ, le_refl]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weightedNorm_add_le period q N hN ρ hρ (u i) (∑ j ∈ S, u j)).trans (add_le_add le_rfl ih)

/-- Actual coefficient multiplication has a cutoff-independent weighted Sobolev bound. -/
theorem weightedNorm_coefficient {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (u : SobolevSpace period s) :
    weightedNorm period q N ρ (coefficientSobolevOperator period K u) ≤
      weightedCoefficient period K q N ρ * weightedNorm period q N ρ u := by
  have heq : weightedNorm period q N ρ (coefficientSobolevOperator period K u) =
      ∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period
        (EulerSpatialSobolevInverse.SpatialJet.multiply K (toJet period u)) q n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [blockNorm_unique period (toJet period (coefficientSobolevOperator period K u))
      (EulerSpatialSobolevInverse.SpatialJet.multiply K (toJet period u))
      (coefficientSobolevOperator_value period K u)
      (by have := Finset.mem_range.mp hn; omega) (by have := Finset.mem_range.mp hn; omega)]
  rw [heq]
  exact multiply_block_weighted_bound period K (toJet period u) N hN ρ hρ

/-- The actual coercive pressure operator obeys the unshifted finite Gevrey estimate on complete Sobolev inputs. -/
theorem weightedNorm_pressure {s q : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+q ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K q (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K q l ≤ Rc^l*(l.factorial : ℝ)^2)
    (u : SobolevSpace period s) :
    weightedNorm period q N ρ (pressureSobolevOperator period K κ m c hc hpos u) ≤
      2*M*weightedNorm period q N ρ u := by
  have heq : weightedNorm period q N ρ (pressureSobolevOperator period K κ m c hc hpos u) =
      ∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period
        ((toJet period u).solvePressure K κ m c hc hpos) q n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [blockNorm_unique period (toJet period (pressureSobolevOperator period K κ m c hc hpos u))
      ((toJet period u).solvePressure K κ m c hc hpos)
      (pressureSobolevOperator_value period K κ m c hc hpos u)
      (by have := Finset.mem_range.mp hn; omega) (by have := Finset.mem_range.mp hn; omega)]
  rw [heq]
  exact pressure_unshifted_Hq_bound period K (toJet period u) κ m c hc hpos N hN (by omega)
    ρ Rc M hρ hRc hM hbase hsmall hcoeff

/-- Actual scalar-component multiplication in finite Gevrey sums. -/
theorem weightedNorm_product {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u v : SobolevSpace period s) :
    weightedNorm period 6 N ρ (productHq period hs L hL u v) ≤
      productConstant period 3 * weightedNorm period 6 N ρ u * weightedNorm period 6 N ρ v :=
  product_weighted_bound period hs N hN ρ hρ L hL u v

end EulerSobolevGevreyOperators
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual derivative words at any lower Sobolev level, with exact representative and norm identities. -/

noncomputable section

namespace EulerSobolevWordLevel

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerSobolevWordBlocks EulerH6Pressure EulerStrongSmoothJet
  EulerSobolevGevreyOperators
open scoped ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A genuine derivative word followed by restriction to its prescribed target Sobolev level. -/
def wordAtLevel {s : ℕ} (q n : ℕ) (w : Fin n → Fin 4) (h : n+q ≤ s) :
    SobolevSpace period s →L[ℝ] SobolevSpace period q :=
  (wordBlock period q n w).comp (restrictOperator period (by omega : q+n ≤ s))

/-- The underlying L² value is the literal strong derivative coordinate of the original field. -/
theorem wordAtLevel_value {s : ℕ} (q n : ℕ) (w : Fin n → Fin 4) (h : n+q ≤ s)
    (u : SobolevSpace period s) :
    value period (wordAtLevel period q n w h u) = (toJet period u).word w := by
  change value period (wordBlock period q n w (restrictOperator period (by omega : q+n ≤ s) u)) = _
  rw [wordBlock_value, toJet_word period u (by omega)]
  rfl

/-- Every actual smooth representative has the expected classical word after this operation. -/
theorem wordAtLevel_ae {s : ℕ} (q n : ℕ) (w : Fin n → Fin 4) (h : n+q ≤ s)
    (u : SobolevSpace period s) (f : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    (value period (wordAtLevel period q n w h u) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      iteratedFieldDerivative period w f := by
  rw [wordAtLevel_value]
  exact jet_word_ae period (by omega) (value period u) (toJet period u) w f hu hf

/-- The derivative-sum Sobolev norm is continuous on its complete finite-array space. -/
theorem continuous_sumNorm (q : ℕ) : Continuous (sumNorm period (q := q)) := by
  apply continuous_finsetSum
  intro w _
  exact (wordOperator period w).continuous.norm

/-- The word-at-level norm equals the corresponding genuine derivative-jet norm. -/
theorem sumNorm_wordAtLevel {s q n : ℕ} (w : Fin n → Fin 4) (h : n+q ≤ s)
    (u : SobolevSpace period s) :
    sumNorm period (wordAtLevel period q n w h u) =
      (EulerH6Pressure.SpatialJet.derivativeJet (toJet period u) w h).sobolevNorm := by
  rw [sumNorm_eq_jet]
  exact EulerH6Pressure.SpatialJet.norm_unique _ _ (wordAtLevel_value period q n w h u)

end EulerSobolevWordLevel
end
end EulerChunkUnit

section EulerChunkUnit

/-! Jointly continuous positive-time heat kernels with an explicit integrable parabolic bound. -/

noncomputable section

namespace EulerSobolevHeat

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerGaussianCylinderHeat MeasureTheory Set Metric
open intervalIntegral
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A local name for the inherited Sobolev normed group avoids repeated subtype-instance expansion. -/
local instance sobolevNormedGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- A local name for the inherited Sobolev scalar structure. -/
local instance sobolevNormedSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The ordinary Sobolev heat flow is a contraction in its input field. -/
theorem heatOperator_dist_le {q : ℕ} (v : ℝ≥0) (u z : SobolevSpace period q) :
    dist (heatOperator period q v u) (heatOperator period q v z) ≤ dist u z := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact heatOperator_bound period v (u - z)

/-- Strong continuity and contraction imply joint continuity of the actual Sobolev heat flow. -/
theorem heatOperator_joint_continuous (q : ℕ) :
    Continuous (fun p : ℝ≥0 × SobolevSpace period q => heatOperator period q p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (Metric.continuousAt_iff.mp (heatOperator_continuous period p.2).continuousAt)
    (ε / 2) (by linarith)
  refine ⟨min δ (ε / 2), lt_min hδ (by linarith), ?_⟩
  intro z hz
  have ht : dist z.1 p.1 < δ := (show dist z.1 p.1 ≤ dist z p from le_max_left _ _).trans_lt (lt_min_iff.mp hz).1
  have hf : dist z.2 p.2 < ε / 2 := (show dist z.2 p.2 ≤ dist z p from le_max_right _ _).trans_lt (lt_min_iff.mp hz).2
  have h := dist_triangle (heatOperator period q z.1 z.2) (heatOperator period q z.1 p.2)
    (heatOperator period q p.1 p.2)
  have h1 := heatOperator_dist_le period z.1 z.2 p.2
  have h2 := hd ht
  linarith

/-- A fixed amount of smoothing composed with jointly continuous heat remains jointly continuous. -/
theorem fixed_heatGain_continuous (q : ℕ) (ε : ℝ≥0) (hε : 0 < ε) :
    Continuous (fun z : {v : ℝ≥0 // 0 < v} × SobolevSpace period q =>
      heatGain period q ε hε (heatOperator period q (z.1.val - ε) z.2)) := by
  have hp : Continuous (fun z : {v : ℝ≥0 // 0 < v} × SobolevSpace period q =>
      (z.1.val - ε, z.2)) :=
    (((continuous_subtype_val.comp continuous_fst).sub continuous_const).prodMk continuous_snd)
  have hh : Continuous (fun z : {v : ℝ≥0 // 0 < v} × SobolevSpace period q =>
      heatOperator period q (z.1.val - ε) z.2) :=
    Continuous.comp
      (g := fun p : ℝ≥0 × SobolevSpace period q => heatOperator period q p.1 p.2)
      (f := fun z : {v : ℝ≥0 // 0 < v} × SobolevSpace period q => (z.1.val - ε, z.2))
      (heatOperator_joint_continuous period q) hp
  have hg : Continuous (fun u : SobolevSpace period q => heatGain period q ε hε u) :=
    (heatGain period q ε hε).continuous
  exact hg.comp hh

/-- Factoring off a smaller variance leaves the same actual derivative-gaining heat output. -/
theorem heatGain_tsub {q : ℕ} (ε v : ℝ≥0) (hε : 0 < ε) (hev : ε ≤ v)
    (u : SobolevSpace period q) :
    heatGain period q ε hε (heatOperator period q (v - ε) u) =
      heatGain period q v (hε.trans_le hev) u := by
  apply value_injective period
  simp only [heatGain_value, heatOperator_value, cylinderHeat_semigroup]
  rw [add_tsub_cancel_of_le hev]

/-- Splitting off a fixed positive smoothing time gives joint continuity with one gained derivative. -/
theorem heatGain_joint_continuous (q : ℕ) :
    Continuous (fun p : {v : ℝ≥0 // 0 < v} × SobolevSpace period q =>
      heatGain period q p.1.val p.1.property p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let ε : ℝ≥0 := p.1.val / 2
  have hε : 0 < ε := div_pos p.1.property (by norm_num)
  have hep : ε < p.1.val := by dsimp [ε]; exact half_lt_self p.1.property
  have hc := fixed_heatGain_continuous period q ε hε
  apply hc.continuousAt.congr_of_eventuallyEq
  have he : ∀ᶠ z : {v : ℝ≥0 // 0 < v} × SobolevSpace period q in 𝓝 p, ε < z.1.val :=
    ((continuous_subtype_val.comp continuous_fst).tendsto p).eventually (Ioi_mem_nhds hep)
  filter_upwards [he] with z hz
  exact (heatGain_tsub period ε z.1.val hε hz.le z.2).symm

/-- The positive real-time heat kernel, with zero chosen at nonpositive time. -/
def heatKernel (q : ℕ) (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    SobolevSpace period q →L[ℝ] SobolevSpace period (q + 1) :=
  if ht : 0 < t then
    heatGain period q ⟨2 * ν * t, by positivity⟩ (by change (0 : ℝ) < 2 * ν * t; positivity)
  else 0

/-- The scalar coefficient multiplying the inverse square root in the heat-kernel bound. -/
def parabolicConstant (ν : ℝ) : ℝ := gaussianAbsMoment 1 / Real.sqrt (2 * ν)

/-- The explicit integrable majorant for one-derivative heat smoothing. -/
def parabolicKernelBound (ν t : ℝ) : ℝ := 1 + parabolicConstant ν * t ^ (-(1 / 2 : ℝ))

/-- The scalar parabolic majorant is nonnegative on positive times. -/
theorem parabolicKernelBound_nonneg (ν t : ℝ) (ht : 0 < t) : 0 ≤ parabolicKernelBound ν t := by
  unfold parabolicKernelBound parabolicConstant
  have hm := gaussianAbsMoment_nonneg 1
  positivity

/-- The actual viscosity-scaled heat kernel satisfies the explicit inverse-square-root bound. -/
theorem heatKernel_bound (q : ℕ) (ν : ℝ) (hν : 0 < ν) (t : ℝ) (ht : 0 < t)
    (u : SobolevSpace period q) :
    ‖heatKernel period q ν hν t u‖ ≤ parabolicKernelBound ν t * ‖u‖ := by
  rw [heatKernel, dif_pos ht]
  have h := heatGain_bound period (⟨2 * ν * t, by positivity⟩ : ℝ≥0)
    (by change (0 : ℝ) < 2 * ν * t; positivity) u
  have he : heatDerivativeConstant (⟨2 * ν * t, by positivity⟩ : ℝ≥0) =
      parabolicConstant ν * t ^ (-(1 / 2 : ℝ)) := by
    change gaussianAbsMoment 1 / Real.sqrt (2 * ν * t) =
      (gaussianAbsMoment 1 / Real.sqrt (2 * ν)) * t ^ (-(1 / 2 : ℝ))
    rw [Real.sqrt_mul (by positivity), Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
  apply max_le
  · unfold parabolicKernelBound
    have : 0 ≤ parabolicConstant ν * t ^ (-(1 / 2 : ℝ)) := by
      unfold parabolicConstant
      have hm := gaussianAbsMoment_nonneg 1
      positivity
    linarith
  · unfold parabolicKernelBound
    linarith

/-- The scalar heat majorant is genuinely integrable at time zero. -/
theorem parabolicKernelBound_integrable (ν T : ℝ) (hT : 0 ≤ T) :
    IntegrableOn (parabolicKernelBound ν) (Ioc 0 T) := by
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 T :=
    intervalIntegrable_rpow' (by norm_num)
  have h : IntervalIntegrable (parabolicKernelBound ν) volume 0 T :=
    intervalIntegrable_const.add (hr.const_mul (parabolicConstant ν))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp h

/-- The exact kernel mass is T plus the square-root parabolic contribution. -/
theorem parabolicKernelBound_integral (ν T : ℝ) (hT : 0 ≤ T) :
    (∫ t in Ioc 0 T, parabolicKernelBound ν t) = T + 2 * parabolicConstant ν * Real.sqrt T := by
  rw [← intervalIntegral.integral_of_le hT]
  unfold parabolicKernelBound
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).const_mul (parabolicConstant ν)),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  ring

end EulerSobolevHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine singular-kernel Volterra convolution on continuous Banach-valued paths. -/

noncomputable section

namespace EulerVolterraConvolution

open MeasureTheory Set
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : ℝ) (hT : 0 ≤ T)

/-- Continuous extension of a compact-interval path by clamping its time argument. -/
def extendPath (f : C(Icc (0 : ℝ) T, Y)) (t : ℝ) : Y := f (projIcc 0 T hT t)

omit [NormedSpace ℝ Y] in
/-- The clamped extension of a continuous path is continuous. -/
theorem extendPath_continuous (f : C(Icc (0 : ℝ) T, Y)) : Continuous (extendPath T hT f) :=
  f.continuous.comp continuous_projIcc

omit [NormedSpace ℝ Y] in
/-- The clamped extension is bounded by the actual uniform path norm. -/
theorem extendPath_norm_le (f : C(Icc (0 : ℝ) T, Y)) (t : ℝ) : ‖extendPath T hT f t‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

/-- The fixed-domain integrand for a causal, possibly singular, time convolution. -/
def causalIntegrand (K : ℝ → Y →L[ℝ] X) (f : C(Icc (0 : ℝ) T, Y))
    (t : Icc (0 : ℝ) T) (r : ℝ) : X :=
  (Iic t.val).indicator (fun r => K r (extendPath T hT f (t.val - r))) r

variable (K : ℝ → Y →L[ℝ] X) (k : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × Y => K p.1 p.2) (Ioi 0 ×ˢ (univ : Set Y)))
variable (hk : IntegrableOn k (Ioc 0 T))
variable (hk0 : ∀ r ∈ Ioc 0 T, 0 ≤ k r)
variable (hbound : ∀ r ∈ Ioc 0 T, ∀ y, ‖K r y‖ ≤ k r * ‖y‖)

include hK in
/-- The translated path integrand is measurable despite the possible kernel singularity at zero. -/
theorem causalIntegrand_measurable (f : C(Icc (0 : ℝ) T, Y)) (t : Icc (0 : ℝ) T) :
    AEStronglyMeasurable (causalIntegrand T hT K f t) (volume.restrict (Ioc 0 T)) := by
  have hc : ContinuousOn (fun r : ℝ => K r (extendPath T hT f (t.val - r))) (Ioc 0 T) :=
    hK.comp (continuous_id.prodMk ((extendPath_continuous T hT f).comp
      (continuous_const.sub continuous_id))).continuousOn (fun r hr => ⟨hr.1, mem_univ _⟩)
  exact (hc.aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Iic

include hk0 hbound in
/-- The causal integrand is bounded by an integrable scalar kernel times the path norm. -/
theorem causalIntegrand_bound (f : C(Icc (0 : ℝ) T, Y)) (t : Icc (0 : ℝ) T)
    (r : ℝ) (hr : r ∈ Ioc 0 T) :
    ‖causalIntegrand T hT K f t r‖ ≤ k r * ‖f‖ := by
  unfold causalIntegrand
  by_cases hrt : r ≤ t.val
  · simp only [indicator, mem_Iic, hrt, ite_true]
    exact (hbound r hr _).trans (mul_le_mul_of_nonneg_left (extendPath_norm_le T hT f _) (hk0 r hr))
  · simp only [indicator, mem_Iic, hrt, ite_false, norm_zero]
    exact mul_nonneg (hk0 r hr) (norm_nonneg f)

include hK hk hk0 hbound in
/-- The actual causal kernel integral is a Bochner-integrable Banach-valued function. -/
theorem causalIntegrand_integrable (f : C(Icc (0 : ℝ) T, Y)) (t : Icc (0 : ℝ) T) :
    Integrable (causalIntegrand T hT K f t) (volume.restrict (Ioc 0 T)) := by
  apply (hk.mul_const ‖f‖).mono' (causalIntegrand_measurable T hT K hK f t)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
  exact causalIntegrand_bound T hT K k hk0 hbound f t r hr

/-- Away from the moving upper endpoint, the causal integrand is continuous in time. -/
theorem causalIntegrand_continuousAt (f : C(Icc (0 : ℝ) T, Y)) (t : Icc (0 : ℝ) T)
    (r : ℝ) (hr : r ≠ t.val) :
    ContinuousAt (fun s : Icc (0 : ℝ) T => causalIntegrand T hT K f s r) t := by
  have hc : Continuous (fun s : Icc (0 : ℝ) T => K r (extendPath T hT f (s.val - r))) :=
    (K r).continuous.comp ((extendPath_continuous T hT f).comp
      (continuous_subtype_val.sub continuous_const))
  rcases lt_or_gt_of_ne hr with hrt | htr
  · apply hc.continuousAt.congr_of_eventuallyEq
    have he : ∀ᶠ s : Icc (0 : ℝ) T in 𝓝 t, r < s.val :=
      (continuous_subtype_val.tendsto t).eventually (Ioi_mem_nhds hrt)
    filter_upwards [he] with s hs
    simp only [causalIntegrand, indicator, mem_Iic, hs.le, ite_true]
  · apply (continuousAt_const (y := (0 : X))).congr_of_eventuallyEq
    have he : ∀ᶠ s : Icc (0 : ℝ) T in 𝓝 t, s.val < r :=
      (continuous_subtype_val.tendsto t).eventually (Iio_mem_nhds htr)
    filter_upwards [he] with s hs
    simp only [causalIntegrand, indicator, mem_Iic, not_le.mpr hs, ite_false]

include hK hk hk0 hbound in
/-- Dominated convergence proves continuity of the actual singular causal integral. -/
theorem causalIntegral_continuous (f : C(Icc (0 : ℝ) T, Y)) :
    Continuous (fun t : Icc (0 : ℝ) T => ∫ r in Ioc 0 T, causalIntegrand T hT K f t r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated
    (Filter.Eventually.of_forall (causalIntegrand_measurable T hT K hK f))
    (Filter.Eventually.of_forall fun s => ?_) (hk.mul_const ‖f‖)
  · have hn : ∀ᵐ r : ℝ ∂volume.restrict (Ioc 0 T), r ≠ t.val := by
      exact compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [hn] with r hr
    exact causalIntegrand_continuousAt T hT K f t r hr
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
    exact causalIntegrand_bound T hT K k hk0 hbound f s r hr

/-- The actual causal convolution as a continuous path. -/
def convolution (f : C(Icc (0 : ℝ) T, Y)) : C(Icc (0 : ℝ) T, X) where
  toFun t := ∫ r in Ioc 0 T, causalIntegrand T hT K f t r
  continuous_toFun := causalIntegral_continuous T hT K k hK hk hk0 hbound f

/-- The scalar mass of an integrable time-kernel bound on the chosen time interval. -/
def kernelMass : ℝ := ∫ r in Ioc 0 T, k r

include hk0 in
/-- A nonnegative kernel has nonnegative mass. -/
theorem kernelMass_nonneg : 0 ≤ kernelMass T k := by
  apply integral_nonneg_of_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
  exact hk0 r hr

include hK hk hk0 hbound in
/-- The actual time convolution has the sharp path-norm estimate by the kernel mass. -/
theorem convolution_bound (f : C(Icc (0 : ℝ) T, Y)) :
    ‖convolution T hT K k hK hk hk0 hbound f‖ ≤ kernelMass T k * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (kernelMass_nonneg T k hk0) (norm_nonneg f))).mpr
  intro t
  change ‖∫ r in Ioc 0 T, causalIntegrand T hT K f t r‖ ≤ _
  calc
    _ ≤ ∫ r in Ioc 0 T, ‖causalIntegrand T hT K f t r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioc 0 T, k r * ‖f‖ := integral_mono_ae
      (causalIntegrand_integrable T hT K k hK hk hk0 hbound f t).norm (hk.mul_const ‖f‖) (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
        exact causalIntegrand_bound T hT K k hk0 hbound f t r hr)
    _ = kernelMass T k * ‖f‖ := integral_mul_const _ _

include hK hk hk0 hbound in
/-- The fixed-domain causal integral equals the usual shifted Duhamel interval integral. -/
theorem convolution_eq_interval (f : C(Icc (0 : ℝ) T, Y)) (t : Icc (0 : ℝ) T) :
    convolution T hT K k hK hk hk0 hbound f t =
      ∫ r in (0 : ℝ)..t.val, K r (extendPath T hT f (t.val - r)) := by
  change (∫ r in Ioc 0 T, (Iic t.val).indicator
    (fun r => K r (extendPath T hT f (t.val - r))) r) = _
  rw [← intervalIntegral.integral_of_le hT]
  exact intervalIntegral.integral_indicator t.property

end EulerVolterraConvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-! Banach's theorem applied to the actual singular Volterra integral on continuous paths. -/

noncomputable section

namespace EulerVolterraConvolution

open MeasureTheory Set Metric
open scoped Topology NNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : ℝ) (hT : 0 ≤ T) (K : ℝ → Y →L[ℝ] X) (k : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × Y => K p.1 p.2) (Ioi 0 ×ˢ (univ : Set Y)))
variable (hk : IntegrableOn k (Ioc 0 T)) (hk0 : ∀ r ∈ Ioc 0 T, 0 ≤ k r)
variable (hbound : ∀ r ∈ Ioc 0 T, ∀ y, ‖K r y‖ ≤ k r * ‖y‖)

include hK hk hk0 hbound in
/-- The actual Bochner convolution commutes with subtraction of continuous paths. -/
theorem convolution_sub (f g : C(Icc (0 : ℝ) T, Y)) :
    convolution T hT K k hK hk hk0 hbound (f - g) =
      convolution T hT K k hK hk hk0 hbound f - convolution T hT K k hK hk hk0 hbound g := by
  ext t
  change (∫ r in Ioc 0 T, causalIntegrand T hT K (f - g) t r) =
    (∫ r in Ioc 0 T, causalIntegrand T hT K f t r) -
      ∫ r in Ioc 0 T, causalIntegrand T hT K g t r
  rw [← integral_sub (causalIntegrand_integrable T hT K k hK hk hk0 hbound f t)
    (causalIntegrand_integrable T hT K k hK hk hk0 hbound g t)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by
    by_cases hr : r ≤ t.val <;> simp [causalIntegrand, indicator, hr, extendPath, map_sub]

include hK hk hk0 hbound in
/-- The actual convolution is Lipschitz with constant equal to its scalar kernel mass. -/
theorem convolution_sub_bound (f g : C(Icc (0 : ℝ) T, Y)) :
    ‖convolution T hT K k hK hk hk0 hbound f - convolution T hT K k hK hk hk0 hbound g‖ ≤
      kernelMass T k * ‖f - g‖ := by
  rw [← convolution_sub T hT K k hK hk hk0 hbound]
  exact convolution_bound T hT K k hK hk hk0 hbound (f - g)

/-- Pointwise application of an actual continuous time-dependent nonlinearity to a path. -/
def pathNonlinearity (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X => F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, Y) where
  toFun t := F t (u t)
  continuous_toFun := hF.comp (continuous_id.prodMk u.continuous)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- The pointwise nonlinear bound on a ball gives the same bound on continuous paths. -/
theorem pathNonlinearity_bound (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X => F p.1 p.2))
    (R M : ℝ) (hM : 0 ≤ M) (hFM : ∀ t x, ‖x‖ ≤ R → ‖F t x‖ ≤ M)
    (u : C(Icc (0 : ℝ) T, X)) (hu : ‖u‖ ≤ R) : ‖pathNonlinearity T F hF u‖ ≤ M := by
  apply (ContinuousMap.norm_le _ hM).mpr
  intro t
  exact hFM t (u t) ((u.norm_coe_le_norm t).trans hu)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- A local Lipschitz nonlinearity induces the same local Lipschitz bound on path space. -/
theorem pathNonlinearity_sub_bound (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X => F p.1 p.2))
    (R L : ℝ) (hL : 0 ≤ L)
    (hFL : ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (u v : C(Icc (0 : ℝ) T, X)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖pathNonlinearity T F hF u - pathNonlinearity T F hF v‖ ≤ L * ‖u - v‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg _))).mpr
  intro t
  exact (hFL t (u t) (v t) ((u.norm_coe_le_norm t).trans hu) ((v.norm_coe_le_norm t).trans hv)).trans
    (mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm t) hL)

/-- The actual nonlinear Volterra map, including the prescribed free evolution. -/
def picard (a : C(Icc (0 : ℝ) T, X)) (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X => F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  a + convolution T hT K k hK hk hk0 hbound (pathNonlinearity T F hF u)

include hK hk hk0 hbound in
/-- The genuine Picard map preserves the chosen path ball under the explicit scalar budget. -/
theorem picard_bound (a : C(Icc (0 : ℝ) T, X)) (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X => F p.1 p.2))
    (R M : ℝ) (hM : 0 ≤ M) (hFM : ∀ t x, ‖x‖ ≤ R → ‖F t x‖ ≤ M)
    (hbudget : ‖a‖ + kernelMass T k * M ≤ R)
    (u : C(Icc (0 : ℝ) T, X)) (hu : ‖u‖ ≤ R) :
    ‖picard T hT K k hK hk hk0 hbound a F hF u‖ ≤ R := by
  have hc := convolution_bound T hT K k hK hk hk0 hbound (pathNonlinearity T F hF u)
  have hn := mul_le_mul_of_nonneg_left (pathNonlinearity_bound T F hF R M hM hFM u hu)
    (kernelMass_nonneg T k hk0)
  apply (norm_add_le a (convolution T hT K k hK hk hk0 hbound (pathNonlinearity T F hF u))).trans
  linarith

include hK hk hk0 hbound in
/-- The actual Picard map has contraction coefficient equal to kernel mass times nonlinear Lipschitz constant. -/
theorem picard_sub_bound (a : C(Icc (0 : ℝ) T, X)) (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X => F p.1 p.2))
    (R L : ℝ) (hL : 0 ≤ L)
    (hFL : ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (u v : C(Icc (0 : ℝ) T, X)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖picard T hT K k hK hk hk0 hbound a F hF u - picard T hT K k hK hk hk0 hbound a F hF v‖ ≤
      (kernelMass T k * L) * ‖u - v‖ := by
  simp only [picard, add_sub_add_left_eq_sub]
  exact (convolution_sub_bound T hT K k hK hk hk0 hbound _ _).trans
    ((mul_le_mul_of_nonneg_left (pathNonlinearity_sub_bound T F hF R L hL hFL u v hu hv)
      (kernelMass_nonneg T k hk0)).trans_eq (mul_assoc _ _ _).symm)

include hK hk hk0 hbound in
/-- An actual continuous mild solution exists by contraction of the explicitly defined Volterra integral. -/
theorem exists_mild_solution [CompleteSpace X]
    (a : C(Icc (0 : ℝ) T, X)) (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X => F p.1 p.2))
    (R M L : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hFM : ∀ t x, ‖x‖ ≤ R → ‖F t x‖ ≤ M)
    (hFL : ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hbudget : ‖a‖ + kernelMass T k * M ≤ R) (hsmall : kernelMass T k * L < 1) :
    ∃ u : C(Icc (0 : ℝ) T, X), ‖u‖ ≤ R ∧ ∀ t : Icc (0 : ℝ) T,
      u t = a t + ∫ r in (0 : ℝ)..t.val,
        K r (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))) := by
  let P := picard T hT K k hK hk hk0 hbound a F hF
  let B : Set C(Icc (0 : ℝ) T, X) := closedBall 0 R
  have hmap : MapsTo P B B := by
    intro u hu
    have hun : ‖u‖ ≤ R := by simpa only [B, mem_closedBall, dist_zero_right] using hu
    simpa only [B, mem_closedBall, dist_zero_right] using
      picard_bound T hT K k hK hk hk0 hbound a F hF R M hM hFM hbudget u hun
  let c : ℝ≥0 := ⟨kernelMass T k * L, mul_nonneg (kernelMass_nonneg T k hk0) hL⟩
  have hc : ContractingWith c (hmap.restrict P B B) := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (P u.val) (P v.val) ≤ (kernelMass T k * L) * dist u.val v.val
    rw [dist_eq_norm, dist_eq_norm]
    exact picard_sub_bound T hT K k hK hk hk0 hbound a F hF R L hL hFL u.val v.val
      (by simpa only [B, mem_closedBall, dist_zero_right] using u.property)
      (by simpa only [B, mem_closedBall, dist_zero_right] using v.property)
  have hzero : (0 : C(Icc (0 : ℝ) T, X)) ∈ B := by simpa only [B, mem_closedBall, dist_self] using hR
  obtain ⟨u, hu, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap hc hzero (edist_ne_top 0 (P 0))
  refine ⟨u, by simpa only [B, mem_closedBall, dist_zero_right] using hu, ?_⟩
  intro t
  have ht := congrArg (fun v : C(Icc (0 : ℝ) T, X) => v t) hfix
  change a t + convolution T hT K k hK hk hk0 hbound (pathNonlinearity T F hF u) t = u t at ht
  rw [convolution_eq_interval T hT K k hK hk hk0 hbound] at ht
  exact ht.symm

end EulerVolterraConvolution
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual cylinder heat kernel in the singular Volterra existence theorem. -/

noncomputable section

namespace EulerSobolevHeat

open EulerCylinderSobolevSpace EulerVolterraConvolution EulerGaussianCylinderHeat MeasureTheory Set
open scoped Topology NNReal

/-- Positive physical time converted to positive Gaussian variance for viscosity ν. -/
def positiveVariance (ν : ℝ) (hν : 0 < ν) (t : {t : ℝ // 0 < t}) : {v : ℝ≥0 // 0 < v} :=
  ⟨⟨2 * ν * t.val, by have ht := t.property; positivity⟩,
    by change (0 : ℝ) < 2 * ν * t.val; have ht := t.property; positivity⟩

/-- Physical time to Gaussian variance is continuous on positive times. -/
theorem positiveVariance_continuous (ν : ℝ) (hν : 0 < ν) : Continuous (positiveVariance ν hν) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_const.mul continuous_subtype_val

variable (period : ℝ) [Fact (0 < period)]

/-- The actual one-derivative heat kernel is jointly continuous at every positive physical time. -/
theorem heatKernel_joint_continuous (q : ℕ) (ν : ℝ) (hν : 0 < ν) :
    ContinuousOn (fun p : ℝ × SobolevSpace period q => heatKernel period q ν hν p.1 p.2)
      (Ioi 0 ×ˢ (univ : Set (SobolevSpace period q))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {p : ℝ × SobolevSpace period q // p ∈ Ioi 0 ×ˢ (univ : Set (SobolevSpace period q))}
  let τ : P → {t : ℝ // 0 < t} := fun p => ⟨p.val.1, p.property.1⟩
  have hτ : Continuous τ := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  let Φ : P → {v : ℝ≥0 // 0 < v} × SobolevSpace period q :=
    fun p => (positiveVariance ν hν (τ p), p.val.2)
  have hΦ : Continuous Φ := ((positiveVariance_continuous ν hν).comp hτ).prodMk
    (continuous_snd.comp continuous_subtype_val)
  have hh := Continuous.comp
    (g := fun p : {v : ℝ≥0 // 0 < v} × SobolevSpace period q =>
      heatGain period q p.1.val p.1.property p.2)
    (f := Φ) (heatGain_joint_continuous period q) hΦ
  convert hh using 1
  funext p
  change heatKernel period q ν hν p.val.1 p.val.2 = _
  have ht : 0 < p.val.1 := p.property.1
  rw [heatKernel, dif_pos ht]
  rfl

/-- The free viscous heat evolution is an actual continuous path in every Sobolev space. -/
def freeHeatPath (q : ℕ) (ν T : ℝ) (u₀ : SobolevSpace period q) : C(Icc (0 : ℝ) T, SobolevSpace period q) where
  toFun t := heatOperator period q (2 * ν * t.val).toNNReal u₀
  continuous_toFun := (heatOperator_continuous period u₀).comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))

/-- The free heat path obeys the initial-data bound in the actual uniform Sobolev norm. -/
theorem freeHeatPath_bound (q : ℕ) (ν T : ℝ) (u₀ : SobolevSpace period q) :
    ‖freeHeatPath period q ν T u₀‖ ≤ ‖u₀‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u₀)).mpr
  intro t
  exact heatOperator_bound period _ u₀

/-- The actual viscous heat equation has a local mild solution for every continuous locally Lipschitz derivative-losing source satisfying the explicit time budget. -/
theorem exists_viscous_mild_solution (q : ℕ) (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) => F p.1 p.2))
    (R M L : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hFM : ∀ t x, ‖x‖ ≤ R → ‖F t x‖ ≤ M)
    (hFL : ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hbudget : ‖u₀‖ + (T + 2 * parabolicConstant ν * Real.sqrt T) * M ≤ R)
    (hsmall : (T + 2 * parabolicConstant ν * Real.sqrt T) * L < 1) :
    ∃ u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)), ‖u‖ ≤ R ∧
      ∀ t : Icc (0 : ℝ) T,
        u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
          ∫ r in (0 : ℝ)..t.val,
            heatKernel period q ν hν r
              (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))) := by
  have hmass : kernelMass T (parabolicKernelBound ν) = T + 2 * parabolicConstant ν * Real.sqrt T :=
    parabolicKernelBound_integral ν T hT
  apply exists_mild_solution T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
    (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
    (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
    (fun r hr y => heatKernel_bound period q ν hν r hr.1 y)
    (freeHeatPath period (q + 1) ν T u₀) F hF R M L hR hM hL hFM hFL
  · rw [hmass]
    have hf := freeHeatPath_bound period (q + 1) ν T u₀
    linarith
  · rwa [hmass]

end EulerSobolevHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniqueness, initial traces, and genuine positive time budgets for the Volterra construction. -/

noncomputable section

namespace EulerVolterraConvolution

open MeasureTheory Set
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (T : ℝ) (hT : 0 ≤ T) (K : ℝ → Y →L[ℝ] X) (k : ℝ → ℝ)
variable (hK : ContinuousOn (fun p : ℝ × Y => K p.1 p.2) (Ioi 0 ×ˢ (univ : Set Y)))
variable (hk : IntegrableOn k (Ioc 0 T)) (hk0 : ∀ r ∈ Ioc 0 T, 0 ≤ k r)
variable (hbound : ∀ r ∈ Ioc 0 T, ∀ y, ‖K r y‖ ≤ k r * ‖y‖)

include hK hk hk0 hbound in
/-- Two actual mild solutions in the contraction ball agree as continuous paths. -/
theorem mild_solution_unique (a : C(Icc (0 : ℝ) T, X)) (F : Icc (0 : ℝ) T → X → Y)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × X => F p.1 p.2))
    (R L : ℝ) (hL : 0 ≤ L)
    (hFL : ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hsmall : kernelMass T k * L < 1)
    (u v : C(Icc (0 : ℝ) T, X)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hsolu : ∀ t : Icc (0 : ℝ) T, u t = a t + ∫ r in (0 : ℝ)..t.val,
      K r (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (hsolv : ∀ t : Icc (0 : ℝ) T, v t = a t + ∫ r in (0 : ℝ)..t.val,
      K r (F (projIcc 0 T hT (t.val - r)) (v (projIcc 0 T hT (t.val - r))))) : u = v := by
  have hfix (z : C(Icc (0 : ℝ) T, X))
      (hz : ∀ t : Icc (0 : ℝ) T, z t = a t + ∫ r in (0 : ℝ)..t.val,
        K r (F (projIcc 0 T hT (t.val - r)) (z (projIcc 0 T hT (t.val - r))))) :
      picard T hT K k hK hk hk0 hbound a F hF z = z := by
    ext t
    change a t + convolution T hT K k hK hk hk0 hbound (pathNonlinearity T F hF z) t = z t
    rw [convolution_eq_interval T hT K k hK hk hk0 hbound]
    exact (hz t).symm
  have h := picard_sub_bound T hT K k hK hk hk0 hbound a F hF R L hL hFL u v hu hv
  rw [hfix u hsolu, hfix v hsolv] at h
  have hn : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The actual Volterra integral vanishes at time zero, giving the prescribed initial trace. -/
theorem mild_solution_initial (a u : C(Icc (0 : ℝ) T, X)) (F : Icc (0 : ℝ) T → X → Y)
    (hsol : ∀ t : Icc (0 : ℝ) T, u t = a t + ∫ r in (0 : ℝ)..t.val,
      K r (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r))))) :
    u ⟨0, le_rfl, hT⟩ = a ⟨0, le_rfl, hT⟩ := by
  simpa only [intervalIntegral.integral_same, add_zero] using hsol ⟨0, le_rfl, hT⟩

end EulerVolterraConvolution

namespace EulerSobolevHeat

open Set
open scoped Topology

/-- The viscosity-dependent coefficient in the parabolic kernel bound is nonnegative. -/
theorem parabolicConstant_nonneg (ν : ℝ) : 0 ≤ parabolicConstant ν :=
  div_nonneg (EulerGaussianCylinderHeat.gaussianAbsMoment_nonneg 1) (Real.sqrt_nonneg _)

/-- The explicit parabolic kernel mass is continuous at zero and vanishes there. -/
theorem parabolic_mass_continuous (ν : ℝ) :
    Continuous (fun T : ℝ => T + 2 * parabolicConstant ν * Real.sqrt T) :=
  continuous_id.add (continuous_const.mul Real.continuous_sqrt)

/-- The actual parabolic kernel has a strictly positive interval satisfying both Picard budgets. -/
theorem exists_positive_time_budget (ν M L margin Tmax : ℝ) (hmargin : 0 < margin) (hTmax : 0 < Tmax) :
    ∃ T : ℝ, 0 < T ∧ T ≤ Tmax ∧
      (T + 2 * parabolicConstant ν * Real.sqrt T) * M < margin ∧
      (T + 2 * parabolicConstant ν * Real.sqrt T) * L < 1 := by
  have hM : Filter.Tendsto (fun T : ℝ => (T + 2 * parabolicConstant ν * Real.sqrt T) * M)
      (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, zero_add, zero_mul] using
      ((parabolic_mass_continuous ν).mul_const M).continuousAt.tendsto (x := (0 : ℝ))
  have hL : Filter.Tendsto (fun T : ℝ => (T + 2 * parabolicConstant ν * Real.sqrt T) * L)
      (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, zero_add, zero_mul] using
      ((parabolic_mass_continuous ν).mul_const L).continuousAt.tendsto (x := (0 : ℝ))
  have he : {T : ℝ | T < Tmax ∧
      (T + 2 * parabolicConstant ν * Real.sqrt T) * M < margin ∧
      (T + 2 * parabolicConstant ν * Real.sqrt T) * L < 1} ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hTmax, hM.eventually (Iio_mem_nhds hmargin),
      hL.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hm hl
    exact ⟨ht, hm, hl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  have hb : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  obtain ⟨ht, hm, hl⟩ := hball hb
  exact ⟨ε / 2, by positivity, ht.le, hm, hl⟩

end EulerSobolevHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! Quantitative bounds for the actual projected linear-plus-quadratic source of the correction equation. -/

noncomputable section

namespace EulerQuadraticSource

open MeasureTheory Set
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A pressure-projected source with actual forcing, linear terms, and quadratic terms. -/
def source (P : Y →L[ℝ] Y) (r : Y) (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (u : X) : Y :=
  -(P (r + A u + B u u))

/-- The actual quadratic source is jointly continuous in every coefficient and its unknown. -/
theorem source_continuous {T : Type*} [TopologicalSpace T]
    (P : T → Y →L[ℝ] Y) (r : T → Y) (A : T → X →L[ℝ] Y) (B : T → X →L[ℝ] X →L[ℝ] Y)
    (hP : Continuous P) (hr : Continuous r) (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun p : T × X => source (P p.1) (r p.1) (A p.1) (B p.1) p.2) := by
  exact ((hP.comp continuous_fst).clm_apply (((hr.comp continuous_fst).add
    ((hA.comp continuous_fst).clm_apply continuous_snd)).add
      (((hB.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd))).neg

/-- The exact product difference identity needs no symmetry of the bilinear source. -/
theorem quadratic_sub (B : X →L[ℝ] X →L[ℝ] Y) (u v : X) :
    B u u - B v v = B (u-v) u + B v (u-v) := by
  simp only [map_sub, sub_apply]
  abel

/-- The quadratic source has the genuine pointwise bound used for Picard existence. -/
theorem source_bound (P : Y →L[ℝ] Y) (r : Y) (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (R : ℝ) (hR : 0 ≤ R) (u : X) (hu : ‖u‖ ≤ R) :
    ‖source P r A B u‖ ≤ ‖P‖ * (‖r‖ + ‖A‖ * R + ‖B‖ * R^2) := by
  have hA := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg A))
  have hB := (B.le_opNorm₂ u u).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg B)) hu (norm_nonneg u)
      (mul_nonneg (norm_nonneg B) hR))
  have hs : ‖r + A u + B u u‖ ≤ ‖r‖ + ‖A‖ * R + ‖B‖ * R^2 := by
    calc
      ‖r + A u + B u u‖ ≤ ‖r‖ + ‖A u‖ + ‖B u u‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖r‖ + ‖A‖ * R + ‖B‖ * R * R := add_le_add (add_le_add le_rfl hA) hB
      _ = _ := by ring
  simpa only [source, norm_neg] using (P.le_opNorm (r + A u + B u u)).trans
    (mul_le_mul_of_nonneg_left hs (norm_nonneg P))

/-- The quadratic source is Lipschitz on each norm ball, with an explicit finite constant. -/
theorem source_sub_bound (P : Y →L[ℝ] Y) (r : Y) (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (R : ℝ) (_hR : 0 ≤ R) (u v : X) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖source P r A B u - source P r A B v‖ ≤ ‖P‖ * (‖A‖ + 2 * ‖B‖ * R) * ‖u-v‖ := by
  have he : source P r A B u - source P r A B v = -(P (A (u-v) + B (u-v) u + B v (u-v))) := by
    simp only [source, map_add, map_sub, sub_apply]
    abel
  have h1 : ‖B (u-v) u‖ ≤ ‖B‖ * ‖u-v‖ * R := (B.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_left hu (mul_nonneg (norm_nonneg B) (norm_nonneg _)))
  have h2 : ‖B v (u-v)‖ ≤ ‖B‖ * R * ‖u-v‖ := (B.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (norm_nonneg B)) (norm_nonneg _))
  have hs : ‖A (u-v) + B (u-v) u + B v (u-v)‖ ≤ (‖A‖ + 2 * ‖B‖ * R) * ‖u-v‖ := by
    calc
      ‖A (u-v) + B (u-v) u + B v (u-v)‖ ≤ ‖A (u-v)‖ + ‖B (u-v) u‖ + ‖B v (u-v)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖A‖ * ‖u-v‖ + ‖B‖ * ‖u-v‖ * R + ‖B‖ * R * ‖u-v‖ := add_le_add (add_le_add (A.le_opNorm _) h1) h2
      _ = _ := by ring
  rw [he, norm_neg]
  exact (P.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hs (norm_nonneg P)).trans_eq (mul_assoc _ _ _).symm)

/-- Uniform pointwise coefficient bounds imply the actual source bound on every ball. -/
theorem source_uniform_bound (P : Y →L[ℝ] Y) (r : Y) (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (p₀ r₀ a₀ b₀ R : ℝ) (hp : ‖P‖ ≤ p₀) (hr : ‖r‖ ≤ r₀) (ha : ‖A‖ ≤ a₀) (hb : ‖B‖ ≤ b₀)
    (hR : 0 ≤ R) (u : X) (hu : ‖u‖ ≤ R) :
    ‖source P r A B u‖ ≤ p₀ * (r₀ + a₀*R + b₀*R^2) := by
  apply (source_bound P r A B R hR u hu).trans
  apply mul_le_mul hp
    (add_le_add (add_le_add hr (mul_le_mul_of_nonneg_right ha hR)) (mul_le_mul_of_nonneg_right hb (sq_nonneg R)))
  · positivity
  · exact (norm_nonneg P).trans hp

/-- Uniform coefficient bounds imply the required local Lipschitz constant. -/
theorem source_uniform_sub_bound (P : Y →L[ℝ] Y) (r : Y) (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (p₀ a₀ b₀ R : ℝ) (hp : ‖P‖ ≤ p₀) (ha : ‖A‖ ≤ a₀) (hb : ‖B‖ ≤ b₀)
    (hR : 0 ≤ R) (u v : X) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖source P r A B u - source P r A B v‖ ≤ p₀ * (a₀ + 2*b₀*R) * ‖u-v‖ := by
  apply (source_sub_bound P r A B R hR u v hu hv).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul hp
    (add_le_add ha (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hR))
  · positivity
  · exact (norm_nonneg P).trans hp

end EulerQuadraticSource
end
end EulerChunkUnit

section EulerChunkUnit

/-! Continuous coefficient data for the correction source, with proved uniform ball bounds. -/

noncomputable section

namespace EulerQuadraticSource

open Set
open scoped Topology

variable {X Y T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace T]

/-- Actual continuous data for the pressure-projected quadratic source. -/
structure Coefficients (T : Type*) [TopologicalSpace T] (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  projection : C(T, Y →L[ℝ] Y)
  forcing : C(T, Y)
  linear : C(T, X →L[ℝ] Y)
  quadratic : C(T, X →L[ℝ] X →L[ℝ] Y)

/-- Evaluate the genuine projected source. -/
def Coefficients.apply (C : Coefficients T X Y) (t : T) (u : X) : Y :=
  source (C.projection t) (C.forcing t) (C.linear t) (C.quadratic t) u

/-- The source is jointly continuous in time and the Sobolev unknown. -/
theorem Coefficients.continuous (C : Coefficients T X Y) :
    Continuous (fun p : T × X => C.apply p.1 p.2) :=
  source_continuous _ _ _ _ C.projection.continuous C.forcing.continuous C.linear.continuous C.quadratic.continuous

/-- Restrict coefficient data along any continuous parameter map. -/
def Coefficients.comp {U : Type*} [TopologicalSpace U] (C : Coefficients T X Y) (f : C(U,T)) : Coefficients U X Y where
  projection := C.projection.comp f
  forcing := C.forcing.comp f
  linear := C.linear.comp f
  quadratic := C.quadratic.comp f

@[simp] theorem Coefficients.comp_apply {U : Type*} [TopologicalSpace U]
    (C : Coefficients T X Y) (f : C(U,T)) (t : U) (u : X) : (C.comp f).apply t u = C.apply (f t) u := rfl

local instance nestedGroup : SeminormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

variable [CompactSpace T]

/-- A uniform norm bound for the actual source on a ball. -/
def Coefficients.ballBound (C : Coefficients T X Y) (R : ℝ) : ℝ :=
  ‖C.projection‖ * (‖C.forcing‖ + ‖C.linear‖*R + ‖C.quadratic‖*R^2)

/-- A uniform Lipschitz constant for the actual source on a ball. -/
def Coefficients.ballLipschitz (C : Coefficients T X Y) (R : ℝ) : ℝ :=
  ‖C.projection‖ * (‖C.linear‖ + 2*‖C.quadratic‖*R)

theorem Coefficients.ballBound_nonneg (C : Coefficients T X Y) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ C.ballBound R := by unfold Coefficients.ballBound; positivity

theorem Coefficients.ballLipschitz_nonneg (C : Coefficients T X Y) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ C.ballLipschitz R := by unfold Coefficients.ballLipschitz; positivity

/-- The uniform source bound follows from actual operator norms, with no assumed nonlinear estimate. -/
theorem Coefficients.apply_bound (C : Coefficients T X Y) (R : ℝ) (hR : 0 ≤ R)
    (t : T) (u : X) (hu : ‖u‖ ≤ R) : ‖C.apply t u‖ ≤ C.ballBound R :=
  source_uniform_bound _ _ _ _ _ _ _ _ R
    (C.projection.norm_coe_le_norm t) (C.forcing.norm_coe_le_norm t)
    (C.linear.norm_coe_le_norm t) (C.quadratic.norm_coe_le_norm t) hR u hu

/-- The uniform local Lipschitz estimate follows from the proved quadratic difference identity. -/
theorem Coefficients.apply_sub_bound (C : Coefficients T X Y) (R : ℝ) (hR : 0 ≤ R)
    (t : T) (u v : X) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖C.apply t u-C.apply t v‖ ≤ C.ballLipschitz R * ‖u-v‖ :=
  source_uniform_sub_bound _ _ _ _ _ _ _ R
    (C.projection.norm_coe_le_norm t) (C.linear.norm_coe_le_norm t)
    (C.quadratic.norm_coe_le_norm t) hR u v hu hv

end EulerQuadraticSource
end
end EulerChunkUnit

section EulerChunkUnit

/-! The literal transport and order-zero quadratic operators in the Euler correction equation. -/

noncomputable section

namespace EulerCorrectionOperators

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevL2Product EulerSobolevTransport
  EulerSobolevCoefficientPressure EulerVectorCylinder EulerMetricTransport
open scoped Topology ContDiff ENNReal

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Postcompose an actual continuous bilinear map by an actual bounded operator. -/
def postcompose (A : Y →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) : X →L[ℝ] X →L[ℝ] Y :=
  (ContinuousLinearMap.compL ℝ X Y Y A).comp B

@[simp] theorem postcompose_apply (A : Y →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (u v : X) :
    postcompose A B u v = A (B u v) := rfl

/-- Linearization of a quadratic term about the actual approximate solution. -/
def linearize (B : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] Y) (z : X) : X →L[ℝ] Y :=
  B z + B.flip z + C

@[simp] theorem linearize_apply (B : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] Y) (z e : X) :
    linearize B C z e = B z e + B e z + C e := rfl

/-- The correction source is exactly the difference of the full quadratic equations. -/
theorem quadratic_correction_identity (B : X →L[ℝ] X →L[ℝ] Y) (C : X →L[ℝ] Y) (z e : X) :
    C (z+e) + B (z+e) (z+e) - (C z + B z z) = linearize B C z e + B e e := by
  simp only [linearize_apply, map_add, add_apply]
  abel

/-- Continuous data give continuous linearized operators. -/
theorem linearize_continuous {T : Type*} [TopologicalSpace T]
    (B : T → X →L[ℝ] X →L[ℝ] Y) (C : T → X →L[ℝ] Y) (z : T → X)
    (hB : Continuous B) (hC : Continuous C) (hz : Continuous z) :
    Continuous (fun t => linearize (B t) (C t) (z t)) := by
  have hflip : Continuous (fun t => (B t).flip) := (ContinuousLinearMap.flipₗᵢ ℝ X X Y).continuous.comp hB
  exact ((hB.clm_apply hz).add (hflip.clm_apply hz)).add hC

variable (period : ℝ) [Fact (0 < period)]

local instance sobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance sobolevRealSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance
local instance sobolevBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q) := inferInstance

/-- The actual derivative-free coordinate product on the input Sobolev level. -/
def coordinateProduct {q : ℕ} (hq : 6 ≤ q) (i : Fin 3) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  (productHqBilinear period hq (coordinate 3 i) (coordinate_norm_le 3 i)).bilinearComp
    (truncateOperator period q) (truncateOperator period q)

@[simp] theorem coordinateProduct_apply {q : ℕ} (hq : 6 ≤ q) (i : Fin 3)
    (u v : SobolevSpace period (q+1)) :
    coordinateProduct period hq i u v = productHq period hq (coordinate 3 i) (coordinate_norm_le 3 i)
      (truncateOperator period q u) (truncateOperator period q v) := rfl

/-- The actual order-zero quadratic coefficient terms, Σ Cᵢ(uᵢ v). -/
def algebraicBilinear {q : ℕ} (hq : 6 ≤ q)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  ∑ i : Fin 3, postcompose (C i) (coordinateProduct period hq i)

theorem algebraicBilinear_apply {q : ℕ} (hq : 6 ≤ q)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (u v : SobolevSpace period (q+1)) :
    algebraicBilinear period hq C u v = ∑ i : Fin 3, C i (coordinateProduct period hq i u v) := by
  simp only [algebraicBilinear, sum_apply, postcompose_apply]

/-- The full bilinear nonlinearity of the transformed Euler equation. -/
def eulerBilinear {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C : Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q) :
    SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q :=
  transportBilinear period hq L hL + algebraicBilinear period hq C

/-- Actual coefficient multiplication gives precisely the classical order-zero quadratic field. -/
theorem algebraicBilinear_ae {q : ℕ} (hq : 6 ≤ q)
    (C : Fin 3 → SmoothCoefficient period) (K : ∀ i, CoefficientJet period standardDirection q (C i))
    (u v : SobolevSpace period (q+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g) :
    (value period (algebraicBilinear period hq (fun i => coefficientSobolevOperator period (K i)) u v) :
      LiftDomain period → Vector3) =ᵐ[liftMeasure period]
        (fun x => ∑ i : Fin 3, f x i • (C i).coefficient x (g x)) := by
  rw [algebraicBilinear_apply]
  change ((valueOperator period q) (∑ i : Fin 3, _) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] _
  rw [map_sum]
  have hi (i : Fin 3) :
      (value period (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v)) :
        LiftDomain period → Vector3) =ᵐ[liftMeasure period]
          (fun x => f x i • (C i).coefficient x (g x)) := by
    rw [coefficientSobolevOperator_value]
    have hpr := productHq_ae period hq (coordinate 3 i) (coordinate_norm_le 3 i)
      (truncateOperator period q u) (truncateOperator period q v)
    filter_upwards [(C i).operator_ae (value period (coordinateProduct period hq i u v)), hpr, hu, hv]
      with x h1 h2 h3 h4
    rw [h1]
    change (C i).coefficient x (value period (productHq period hq (coordinate 3 i) (coordinate_norm_le 3 i)
      (truncateOperator period q u) (truncateOperator period q v)) x) = _
    rw [h2, value_truncateOperator, value_truncateOperator, h3, h4, map_smul]
    rfl
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => value period
    (coefficientSobolevOperator period (K i) (coordinateProduct period hq i u v))), ae_all_iff.mpr hi] with x hx hall
  simp only [Finset.sum_apply] at hx
  exact hx.trans (Finset.sum_congr rfl (fun i _ => hall i))

end EulerCorrectionOperators
end
end EulerChunkUnit

section EulerChunkUnit

/-! Cutoff-independent bounds for the actual order-zero Euler correction source. -/

noncomputable section

namespace EulerGevreyOrderZero

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevL2Product EulerH6Nonlinear EulerH6Pressure
  EulerPacketWeights EulerSobolevGevreyOperators EulerSobolevCoefficientPressure EulerVectorCylinder
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance orderZeroGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance orderZeroSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual derivative-free algebraic nonlinearity at one complete Sobolev level. -/
def algebraicAt {s : ℕ} (hs : 6 ≤ s)
    (C : Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (u v : SobolevSpace period s) : SobolevSpace period s :=
  ∑ i : Fin 3, C i (productHq period hs (coordinate 3 i) (coordinate_norm_le 3 i) u v)

/-- The part e·D z_a transports the prescribed background and has no derivative on the error. -/
def backgroundDrift {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (background : SobolevSpace period (s+1)) (e : SobolevSpace period s) : SobolevSpace period s :=
  ∑ i : Fin 4, productHq period hs (L i) (hL i) e (derivativeOperator period s i background)

/-- The actual coefficient-weighted quadratic field has a uniform truncated Gevrey bound. -/
theorem algebraicAt_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, EulerSpatialSobolevInverse.CoefficientJet period standardDirection s (C i))
    (u v : SobolevSpace period s) :
    weightedNorm period 6 N ρ (algebraicAt period hs (fun i => coefficientSobolevOperator period (K i)) u v) ≤
      (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) *
        productConstant period 3 * weightedNorm period 6 N ρ u * weightedNorm period 6 N ρ v := by
  apply (weightedNorm_sum_le period 6 N hN ρ hρ Finset.univ _).trans
  calc
    _ ≤ ∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ *
        (productConstant period 3 * weightedNorm period 6 N ρ u * weightedNorm period 6 N ρ v) := by
      apply Finset.sum_le_sum
      intro i _
      exact (weightedNorm_coefficient period (K i) 6 N hN ρ hρ _).trans
        (mul_le_mul_of_nonneg_left
          (weightedNorm_product period hs N hN ρ hρ (coordinate 3 i) (coordinate_norm_le 3 i) u v)
          (weightedCoefficient_nonneg period (K i) 6 N ρ hρ))
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Background transport is order zero in the error in the actual finite Gevrey norm. -/
theorem backgroundDrift_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (background : SobolevSpace period (s+1)) (e : SobolevSpace period s) :
    weightedNorm period 6 N ρ (backgroundDrift period hs L hL background e) ≤
      productConstant period 3 * weightedNorm period 6 N ρ e *
        ∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period s i background) := by
  apply (weightedNorm_sum_le period 6 N hN ρ hρ Finset.univ _).trans
  calc
    _ ≤ ∑ i : Fin 4, productConstant period 3 * weightedNorm period 6 N ρ e *
        weightedNorm period 6 N ρ (derivativeOperator period s i background) :=
      Finset.sum_le_sum fun i _ => weightedNorm_product period hs N hN ρ hρ (L i) (hL i) e _
    _ = _ := (Finset.mul_sum ..).symm

/-- The actual order-zero source Z(e)+r_a in the transformed Euler correction equation. -/
def orderZeroSource {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (C : Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (background : SobolevSpace period (s+1)) (r e : SobolevSpace period s) : SobolevSpace period s :=
  r + backgroundDrift period hs L hL background e + C0 e +
    algebraicAt period hs C (truncateOperator period s background) e +
    algebraicAt period hs C e (truncateOperator period s background) + algebraicAt period hs C e e

/-- The source's actual order-zero forcing is bounded by residual, linear, and quadratic error energies, with no cutoff-dependent constant. -/
theorem orderZeroSource_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SmoothCoefficient period) (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s C0)
    (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, EulerSpatialSobolevInverse.CoefficientJet period standardDirection s (C i))
    (background : SobolevSpace period (s+1)) (r e : SobolevSpace period s) :
    weightedNorm period 6 N ρ (orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
      (fun i => coefficientSobolevOperator period (K i)) background r e) ≤
      weightedNorm period 6 N ρ r +
      (productConstant period 3 * (∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period s i background)) +
        weightedCoefficient period K0 6 N ρ +
        2 * (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) * productConstant period 3 *
          weightedNorm period 6 N ρ (truncateOperator period s background)) * weightedNorm period 6 N ρ e +
      (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) * productConstant period 3 * (weightedNorm period 6 N ρ e)^2 := by
  let A := fun i => coefficientSobolevOperator period (K i)
  let z := truncateOperator period s background
  let d := backgroundDrift period hs L hL background e
  let l := coefficientSobolevOperator period K0 e
  let a := algebraicAt period hs A z e
  let b := algebraicAt period hs A e z
  let c := algebraicAt period hs A e e
  let W := weightedNorm period 6 N ρ (s := s)
  have hsum : W (r+d+l+a+b+c) ≤ W r+W d+W l+W a+W b+W c := by
    apply (weightedNorm_add_le period 6 N hN ρ hρ _ c).trans
    apply add_le_add _ le_rfl
    apply (weightedNorm_add_le period 6 N hN ρ hρ _ b).trans
    apply add_le_add _ le_rfl
    apply (weightedNorm_add_le period 6 N hN ρ hρ _ a).trans
    apply add_le_add _ le_rfl
    apply (weightedNorm_add_le period 6 N hN ρ hρ _ l).trans
    apply add_le_add _ le_rfl
    exact weightedNorm_add_le period 6 N hN ρ hρ r d
  have hd := backgroundDrift_bound period hs N hN ρ hρ L hL background e
  have hl := weightedNorm_coefficient period K0 6 N hN ρ hρ e
  have ha := algebraicAt_bound period hs N hN ρ hρ C K z e
  have hb := algebraicAt_bound period hs N hN ρ hρ C K e z
  have hc := algebraicAt_bound period hs N hN ρ hρ C K e e
  have hsum' := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl (W r)) hd) hl) ha) hb) hc
  exact hsum.trans (hsum'.trans_eq (by dsimp [W,z]; ring))

end EulerGevreyOrderZero
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact resolvent identities for the actual coercive pressure operators on complete Sobolev spaces. -/

noncomputable section

namespace EulerSobolevCoefficientPressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Underlying L² evaluation respects addition of complete Sobolev elements. -/
@[simp]
theorem value_add {q : ℕ} (u v : SobolevSpace period q) : value period (u + v) = value period u + value period v := rfl

/-- Underlying L² evaluation respects subtraction of complete Sobolev elements. -/
@[simp]
theorem value_sub {q : ℕ} (u v : SobolevSpace period q) : value period (u - v) = value period u - value period v := rfl

/-- Every actual Sobolev pressure takes values in the closed lifted gradient space. -/
theorem pressureSobolev_mem_gradient {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    value period (pressureSobolevOperator period K κ m c hc hpos u) ∈ gradientSpace period κ m := by
  rw [pressureSobolevOperator_value]
  exact liftedPressure_mem period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos _

/-- The actual Sobolev pressure solves the original projected coefficient equation. -/
theorem pressureSobolev_equation {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    gradientProjection period κ m
      (A.operator (value period (pressureSobolevOperator period K κ m c hc hpos u))) =
        gradientProjection period κ m (value period u) := by
  rw [pressureSobolevOperator_value]
  exact liftedPressure_equation period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos _

/-- Uniqueness of the Lax–Milgram solution gives uniqueness in the complete Sobolev space. -/
theorem pressureSobolev_unique {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (u p : SobolevSpace period q) (hp : value period p ∈ gradientSpace period κ m)
    (heq : gradientProjection period κ m (A.operator (value period p)) =
      gradientProjection period κ m (value period u)) :
    p = pressureSobolevOperator period K κ m c hc hpos u := by
  apply value_injective period
  rw [pressureSobolevOperator_value]
  exact liftedPressure_unique period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hpos
    (value period u) (value period p) hp heq

/-- The actual projected forcing lies in the lifted divergence-free space. -/
theorem projectedSource_divergenceFree {q : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection q A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    value period (projectedSourceOperator period K κ m c hc hpos u) ∈ divergenceFreeSpace period κ m := by
  apply (gradientSpace period κ m).orthogonalProjectionOnto_eq_zero_iff.mp
  apply Subtype.ext
  exact projectedSource_gradient_zero period K κ m c hc hpos u

/-- The difference of actual coefficient multipliers has the expected underlying L² action. -/
theorem coefficientDifference_value {q : ℕ} {A B : SmoothCoefficient period}
    (KA : CoefficientJet period standardDirection q A) (KB : CoefficientJet period standardDirection q B)
    (u : SobolevSpace period q) :
    value period ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA) u) =
      (B.operator - A.operator) (value period u) := by
  change value period (coefficientSobolevOperator period KB u - coefficientSobolevOperator period KA u) = _
  rw [value_sub, coefficientSobolevOperator_value period KB u, coefficientSobolevOperator_value period KA u]
  rfl

/-- The coercive L² pressure satisfies the exact resolvent formula by uniqueness of its projected equation. -/
theorem pressureL2_resolvent_apply (A B : SmoothCoefficient period) (κ : ℝ) (m : Vector3)
    (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hB : ∀ x v, d * ‖v‖ ^ 2 ≤ ⟪B.coefficient x v, v⟫_ℝ) (f : LiftL2 period) :
    A.pressure κ m c hc hA f - B.pressure κ m d hd hB f =
      A.pressure κ m c hc hA ((B.operator - A.operator) (B.pressure κ m d hd hB f)) := by
  apply liftedPressure_unique period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA
  · exact (gradientSpace period κ m).sub_mem
      (liftedPressure_mem period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA f)
      (liftedPressure_mem period κ m B.coefficient B.measurable B.bound B.norm_bound d hd hB f)
  · have hPA := liftedPressure_equation period κ m A.coefficient A.measurable A.bound A.norm_bound c hc hA f
    have hPB := liftedPressure_equation period κ m B.coefficient B.measurable B.bound B.norm_bound d hd hB f
    change gradientProjection period κ m (A.operator (A.pressure κ m c hc hA f)) =
      gradientProjection period κ m f at hPA
    change gradientProjection period κ m (B.operator (B.pressure κ m d hd hB f)) =
      gradientProjection period κ m f at hPB
    change gradientProjection period κ m (A.operator
      (A.pressure κ m c hc hA f - B.pressure κ m d hd hB f)) =
      gradientProjection period κ m ((B.operator - A.operator) (B.pressure κ m d hd hB f))
    rw [map_sub, map_sub, sub_apply, map_sub, hPA, hPB]

/-- The genuine Sobolev pressure inverses obey the exact resolvent identity on every forcing. -/
theorem pressure_resolvent_apply {q : ℕ} {A B : SmoothCoefficient period}
    (KA : CoefficientJet period standardDirection q A) (KB : CoefficientJet period standardDirection q B)
    (κ : ℝ) (m : Vector3) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hB : ∀ x v, d * ‖v‖ ^ 2 ≤ ⟪B.coefficient x v, v⟫_ℝ) (u : SobolevSpace period q) :
    pressureSobolevOperator period KA κ m c hc hA u - pressureSobolevOperator period KB κ m d hd hB u =
      pressureSobolevOperator period KA κ m c hc hA
        ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA)
          (pressureSobolevOperator period KB κ m d hd hB u)) := by
  apply value_injective period
  rw [value_sub, pressureSobolevOperator_value period KA κ m c hc hA u,
    pressureSobolevOperator_value period KB κ m d hd hB u,
    pressureSobolevOperator_value period KA κ m c hc hA,
    coefficientDifference_value period KA KB,
    pressureSobolevOperator_value period KB κ m d hd hB u]
  exact pressureL2_resolvent_apply period A B κ m c d hc hd hA hB (value period u)

/-- The genuine pressure resolvent identity as an equality of Sobolev continuous linear maps. -/
theorem pressure_resolvent {q : ℕ} {A B : SmoothCoefficient period}
    (KA : CoefficientJet period standardDirection q A) (KB : CoefficientJet period standardDirection q B)
    (κ : ℝ) (m : Vector3) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hB : ∀ x v, d * ‖v‖ ^ 2 ≤ ⟪B.coefficient x v, v⟫_ℝ) :
    pressureSobolevOperator period KA κ m c hc hA - pressureSobolevOperator period KB κ m d hd hB =
      (pressureSobolevOperator period KA κ m c hc hA).comp
        ((coefficientSobolevOperator period KB - coefficientSobolevOperator period KA).comp
          (pressureSobolevOperator period KB κ m d hd hB)) := by
  apply ContinuousLinearMap.ext
  intro u
  exact pressure_resolvent_apply period KA KB κ m c d hc hd hA hB u

/-- The norm of the genuine pressure difference is controlled by the coefficient multiplier difference. -/
theorem pressure_resolvent_bound {q : ℕ} {A B : SmoothCoefficient period}
    (KA : CoefficientJet period standardDirection q A) (KB : CoefficientJet period standardDirection q B)
    (κ : ℝ) (m : Vector3) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hA : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (hB : ∀ x v, d * ‖v‖ ^ 2 ≤ ⟪B.coefficient x v, v⟫_ℝ) :
    ‖pressureSobolevOperator period KA κ m c hc hA - pressureSobolevOperator period KB κ m d hd hB‖ ≤
      ‖pressureSobolevOperator period KA κ m c hc hA‖ *
        ‖coefficientSobolevOperator period KB - coefficientSobolevOperator period KA‖ *
          ‖pressureSobolevOperator period KB κ m d hd hB‖ := by
  rw [pressure_resolvent period KA KB κ m c d hc hd hA hB]
  exact ContinuousLinearMap.opNorm_comp_le _ _ |>.trans
    ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)

end EulerSobolevCoefficientPressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Local boundedness, continuity, and differentiation derived from an exact operator resolvent identity. -/

noncomputable section

namespace EulerResolventCalculus

open scoped Topology

variable {R : Type*} [NormedRing R]

/-- An exact resolvent identity gives a local inverse bound without assuming a uniform inverse estimate. -/
theorem local_norm_bound (P Q M N : R) (hres : Q - P = Q * ((M - N) * P))
    (hsmall : ‖M - N‖ * ‖P‖ ≤ 1 / 2) : ‖Q‖ ≤ 2 * ‖P‖ := by
  have hresnorm : ‖Q - P‖ ≤ ‖Q‖ * (‖M - N‖ * ‖P‖) := by
    rw [hres]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q))
  have hhalf : ‖Q - P‖ ≤ ‖Q‖ / 2 :=
    hresnorm.trans ((mul_le_mul_of_nonneg_left hsmall (norm_nonneg Q)).trans_eq (by ring))
  have htri : ‖Q‖ ≤ ‖Q - P‖ + ‖P‖ := by
    calc
      ‖Q‖ = ‖Q - P + P‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The exact resolvent identity yields a local Lipschitz estimate using only the reference inverse norm. -/
theorem local_difference_bound (P Q M N : R) (hres : Q - P = Q * ((M - N) * P))
    (hsmall : ‖M - N‖ * ‖P‖ ≤ 1 / 2) :
    ‖Q - P‖ ≤ (2 * ‖P‖ ^ 2) * ‖M - N‖ := by
  have hQ := local_norm_bound P Q M N hres hsmall
  rw [hres]
  calc
    ‖Q * ((M - N) * P)‖ ≤ ‖Q‖ * (‖M - N‖ * ‖P‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg Q))
    _ ≤ (2 * ‖P‖) * (‖M - N‖ * ‖P‖) :=
      mul_le_mul_of_nonneg_right hQ (mul_nonneg (norm_nonneg _) (norm_nonneg P))
    _ = _ := by ring

/-- Continuity of the coefficient operator implies continuity of actual resolvents, with no separate inverse-continuity assumption. -/
theorem continuousAt_of_resolvent {α : Type*} [TopologicalSpace α] (P M : α → R)
    (hres : ∀ s t, P s - P t = P s * ((M t - M s) * P t)) (t : α)
    (hM : ContinuousAt M t) : ContinuousAt P t := by
  have hdelta : Filter.Tendsto (fun s => ‖M t - M s‖) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hM.const_sub (M t)).norm
  have hsmall : ∀ᶠ s in 𝓝 t, ‖M t - M s‖ * ‖P t‖ ≤ 1 / 2 := by
    have hlim : Filter.Tendsto (fun s => ‖M t - M s‖ * ‖P t‖) (𝓝 t) (𝓝 0) := by
      simpa only [zero_mul] using hdelta.mul_const ‖P t‖
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hbound : ∀ᶠ s in 𝓝 t, ‖P s - P t‖ ≤ (2 * ‖P t‖ ^ 2) * ‖M t - M s‖ :=
    hsmall.mono fun s hs => local_difference_bound (P t) (P s) (M t) (M s) (hres s t) hs
  have hlim : Filter.Tendsto (fun s => (2 * ‖P t‖ ^ 2) * ‖M t - M s‖) (𝓝 t) (𝓝 0) := by
    simpa only [mul_zero] using hdelta.const_mul (2 * ‖P t‖ ^ 2)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

variable [NormedAlgebra ℝ R]

/-- Differentiating the actual resolvent identity gives the inverse derivative, after continuity has been proved from the same identity. -/
theorem hasDerivAt_of_resolvent (P M : ℝ → R)
    (hres : ∀ s t, P s - P t = P s * ((M t - M s) * P t))
    (t : ℝ) (M' : R) (hM : HasDerivAt M M' t) :
    HasDerivAt P (-(P t * (M' * P t))) t := by
  have hP := continuousAt_of_resolvent P M hres t hM.continuousAt
  have hshift : Filter.Tendsto (fun r => P (t + r)) (𝓝[≠] 0) (𝓝 (P t)) := by
    have h : Filter.Tendsto (fun r => P (t + r)) (𝓝 (0 : ℝ)) (𝓝 (P t)) := by
      have hadd : Filter.Tendsto (fun r : ℝ => t + r) (𝓝 (0 : ℝ)) (𝓝 t) := by
        simpa only [add_zero, id_eq] using (tendsto_const_nhds.add (Filter.tendsto_id : Filter.Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
      exact hP.tendsto.comp hadd
    exact h.mono_left nhdsWithin_le_nhds
  have hneg : Filter.Tendsto (fun r : ℝ => r⁻¹ • (M t - M (t + r))) (𝓝[≠] 0) (𝓝 (-M')) := by
    simpa only [← smul_neg, neg_sub] using hM.tendsto_slope_zero.neg
  have hlim : Filter.Tendsto (fun r : ℝ => P (t + r) * ((r⁻¹ • (M t - M (t + r))) * P t))
      (𝓝[≠] 0) (𝓝 (P t * ((-M') * P t))) := hshift.mul (hneg.mul tendsto_const_nhds)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have he : (fun r : ℝ => r⁻¹ • (P (t + r) - P t)) =
      fun r : ℝ => P (t + r) * ((r⁻¹ • (M t - M (t + r))) * P t) := by
    funext r
    rw [hres]
    simp only [smul_mul_assoc, mul_smul_comm]
  rw [he]
  simpa only [neg_mul, mul_neg] using hlim

end EulerResolventCalculus
end
end EulerChunkUnit

section EulerChunkUnit

/-! Time regularity of the actual Sobolev pressure inverse, derived from its genuine resolvent. -/

noncomputable section

namespace EulerSobolevCoefficientPressure

open InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerResolventCalculus
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The inherited normed group of Sobolev endomorphisms, named to keep instance inference shallow. -/
local instance sobolevEndNormedGroup (q : ℕ) :
    NormedAddCommGroup (SobolevSpace period q →L[ℝ] SobolevSpace period q) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The inherited real normed-space structure of Sobolev endomorphisms. -/
local instance sobolevEndNormedSpace (q : ℕ) :
    NormedSpace ℝ (SobolevSpace period q →L[ℝ] SobolevSpace period q) :=
  ContinuousLinearMap.toNormedSpace

/-- Coefficient-multiplier continuity implies continuity of the actual pressure operator in Hq norm. -/
theorem pressureSobolev_continuousAt {α : Type*} [TopologicalSpace α] {q : ℕ}
    (A : α → SmoothCoefficient period) (K : ∀ s, CoefficientJet period standardDirection q (A s))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ s x v, c * ‖v‖ ^ 2 ≤ ⟪(A s).coefficient x v, v⟫_ℝ) (t : α)
    (hM : ContinuousAt (fun s => coefficientSobolevOperator period (K s)) t) :
    ContinuousAt (fun s => pressureSobolevOperator period (K s) κ m c hc (hpos s)) t := by
  apply continuousAt_of_resolvent
    (fun s => pressureSobolevOperator period (K s) κ m c hc (hpos s))
    (fun s => coefficientSobolevOperator period (K s)) _ t hM
  intro s r
  exact pressure_resolvent period (K s) (K r) κ m c c hc hc (hpos s) (hpos r)

/-- The actual pressure-corrected source operator is continuous whenever the coefficient multiplier is continuous. -/
theorem projectedSource_continuousAt {α : Type*} [TopologicalSpace α] {q : ℕ}
    (A : α → SmoothCoefficient period) (K : ∀ s, CoefficientJet period standardDirection q (A s))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ s x v, c * ‖v‖ ^ 2 ≤ ⟪(A s).coefficient x v, v⟫_ℝ) (t : α)
    (hM : ContinuousAt (fun s => coefficientSobolevOperator period (K s)) t) :
    ContinuousAt (fun s => projectedSourceOperator period (K s) κ m c hc (hpos s)) t := by
  have hP := pressureSobolev_continuousAt period A K κ m c hc hpos t hM
  have hMP := hM.clm_comp hP
  exact hMP.const_sub (ContinuousLinearMap.id ℝ (SobolevSpace period q))

/-- Differentiating the genuine resolvent gives the actual Hq pressure derivative −P M′ P. -/
theorem pressureSobolev_hasDerivAt {q : ℕ}
    (A : ℝ → SmoothCoefficient period) (K : ∀ s, CoefficientJet period standardDirection q (A s))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ s x v, c * ‖v‖ ^ 2 ≤ ⟪(A s).coefficient x v, v⟫_ℝ)
    (t : ℝ) (M' : SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (hM : HasDerivAt (fun s => coefficientSobolevOperator period (K s)) M' t) :
    HasDerivAt (fun s => pressureSobolevOperator period (K s) κ m c hc (hpos s))
      (-((pressureSobolevOperator period (K t) κ m c hc (hpos t)).comp
        (M'.comp (pressureSobolevOperator period (K t) κ m c hc (hpos t))))) t := by
  apply hasDerivAt_of_resolvent
    (fun s => pressureSobolevOperator period (K s) κ m c hc (hpos s))
    (fun s => coefficientSobolevOperator period (K s)) _ t M' hM
  intro s r
  exact pressure_resolvent period (K s) (K r) κ m c c hc hc (hpos s) (hpos r)

/-- The complete Sobolev pressure-corrected source has the actual derivative obtained by the product rule. -/
theorem projectedSource_hasDerivAt {q : ℕ}
    (A : ℝ → SmoothCoefficient period) (K : ∀ s, CoefficientJet period standardDirection q (A s))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ s x v, c * ‖v‖ ^ 2 ≤ ⟪(A s).coefficient x v, v⟫_ℝ)
    (t : ℝ) (M' : SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (hM : HasDerivAt (fun s => coefficientSobolevOperator period (K s)) M' t) :
    HasDerivAt (fun s => projectedSourceOperator period (K s) κ m c hc (hpos s))
      (-(M'.comp (pressureSobolevOperator period (K t) κ m c hc (hpos t)) +
        (coefficientSobolevOperator period (K t)).comp
          (-((pressureSobolevOperator period (K t) κ m c hc (hpos t)).comp
            (M'.comp (pressureSobolevOperator period (K t) κ m c hc (hpos t))))))) t := by
  have hP := pressureSobolev_hasDerivAt period A K κ m c hc hpos t M' hM
  have hMP := hM.clm_comp hP
  simpa only [zero_sub, Pi.sub_def, projectedSourceOperator] using
    (hasDerivAt_const t (ContinuousLinearMap.id ℝ (SobolevSpace period q))).sub hMP

end EulerSobolevCoefficientPressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! Positive-time existence for the actual projected quadratic cylinder correction equation. -/

noncomputable section

namespace EulerQuadraticSource

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat
open scoped Topology

/-- Inclusion of a shorter initial time interval into a prescribed positive interval. -/
def timeInclusion {T S : ℝ} (hTS : T ≤ S) : C(Icc (0 : ℝ) T, Icc (0 : ℝ) S) where
  toFun t := ⟨t.val, t.property.1, t.property.2.trans hTS⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

variable (period : ℝ) [Fact (0 < period)]

local instance sobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance sobolevRealSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The genuine heat Duhamel expression for continuous projected quadratic coefficients. -/
def quadraticDuhamel {q : ℕ} (ν : ℝ) (hν : 0 < ν) {S T : ℝ} (hT : 0 ≤ T) (hTS : T ≤ S)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (u₀ : SobolevSpace period (q+1)) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (t : Icc (0 : ℝ) T) : SobolevSpace period (q+1) :=
  heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
    ∫ τ in (0 : ℝ)..t.val, heatKernel period q ν hν τ
      (C.apply (timeInclusion hTS (projIcc 0 T hT (t.val-τ))) (u (projIcc 0 T hT (t.val-τ))))

/-- Continuous actual linear and quadratic coefficients yield a mild solution on a strictly positive time interval. -/
theorem exists_local_quadratic_mild (q : ℕ) (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 < S)
    (u₀ : SobolevSpace period (q+1))
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q)) :
    ∃ (T : ℝ) (hT : 0 < T) (hTS : T ≤ S),
      ∃ u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)),
        ‖u‖ ≤ ‖u₀‖+1 ∧ u ⟨0, le_rfl, hT.le⟩ = u₀ ∧
        ∀ t, u t = quadraticDuhamel period ν hν hT.le hTS C u₀ u t := by
  let R := ‖u₀‖+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨T, hT, hTS, hb, hs⟩ := exists_positive_time_budget ν (C.ballBound R) (C.ballLipschitz R) 1 S (by norm_num) hS
  let F := (C.comp (timeInclusion hTS)).apply
  have hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q+1) => F p.1 p.2) :=
    (C.comp (timeInclusion hTS)).continuous
  have hFM (t : Icc (0 : ℝ) T) (u : SobolevSpace period (q+1)) (hu : ‖u‖ ≤ R) : ‖F t u‖ ≤ C.ballBound R :=
    C.apply_bound R hR (timeInclusion hTS t) u hu
  have hFL (t : Icc (0 : ℝ) T) (u v : SobolevSpace period (q+1)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      ‖F t u-F t v‖ ≤ C.ballLipschitz R*‖u-v‖ :=
    C.apply_sub_bound R hR (timeInclusion hTS t) u v hu hv
  have hbudget : ‖u₀‖+(T+2*parabolicConstant ν*Real.sqrt T)*C.ballBound R ≤ R := add_le_add (le_refl ‖u₀‖) hb.le
  obtain ⟨u, hu, hsol⟩ := exists_viscous_mild_solution period q ν hν T hT.le u₀ F hF R
    (C.ballBound R) (C.ballLipschitz R) hR (C.ballBound_nonneg R hR) (C.ballLipschitz_nonneg R hR)
    hFM hFL hbudget hs
  refine ⟨T, hT, hTS, u, hu, ?_, hsol⟩
  have hzero := hsol ⟨0, le_rfl, hT.le⟩
  simpa only [mul_zero, Real.toNNReal_zero, heatOperator_zero, intervalIntegral.integral_same, add_zero] using hzero

end EulerQuadraticSource
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual time-dependent coefficients and nonlinear source of the lifted Euler correction. -/

noncomputable section

namespace EulerCorrectionOperators

open MeasureTheory InnerProductSpace Set EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace
  EulerSobolevCoefficientPressure EulerQuadraticSource
open scoped Topology

variable {X Y T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace T]

/-- Continuous coefficient multipliers act continuously on any fixed genuine bilinear product. -/
theorem postcompose_continuous (A : T → Y →L[ℝ] Y) (hA : Continuous A)
    (B : X →L[ℝ] X →L[ℝ] Y) : Continuous (fun t => postcompose (A t) B) :=
  ((ContinuousLinearMap.compL ℝ X Y Y).continuous.comp hA).clm_comp_const B

variable (period : ℝ) [Fact (0 < period)]

local instance timeSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance timeSobolevRealSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance
local instance timeSobolevBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q) := inferInstance

/-- Time continuity of the actual order-zero quadratic terms. -/
theorem algebraicBilinear_continuous {q : ℕ} (hq : 6 ≤ q)
    (C : T → Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (hC : ∀ i, Continuous (fun t => C t i)) : Continuous (fun t => algebraicBilinear period hq (C t)) := by
  apply continuous_finsetSum
  intro i _
  exact postcompose_continuous (fun t => C t i) (hC i) (coordinateProduct period hq i)

/-- Time continuity of the literal transport-plus-algebraic Euler nonlinearity. -/
theorem eulerBilinear_continuous {q : ℕ} (hq : 6 ≤ q)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C : T → Fin 3 → SobolevSpace period q →L[ℝ] SobolevSpace period q)
    (hC : ∀ i, Continuous (fun t => C t i)) : Continuous (fun t => eulerBilinear period hq L hL (C t)) := by
  have ht : Continuous (fun _ : T => EulerSobolevTransport.transportBilinear period hq L hL) := continuous_const
  exact ht.add (algebraicBilinear_continuous period hq C hC)

/-- The actual Sobolev pressure projection as a continuous coefficient path. -/
def pressureProjectionPath {q : ℕ}
    (G : T → SmoothCoefficient period) (K : ∀ t, CoefficientJet period standardDirection q (G t))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G t).coefficient x v, v⟫_ℝ)
    (hG : Continuous (fun t => coefficientSobolevOperator period (K t))) :
    C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q) where
  toFun t := projectedSourceOperator period (K t) κ m c hc (hpos t)
  continuous_toFun := continuous_iff_continuousAt.mpr fun t =>
    projectedSource_continuousAt period G K κ m c hc hpos t hG.continuousAt

/-- Concrete coefficient data for equation (17): actual pressure, actual transport, and actual order-zero coefficient multipliers. -/
def correctionCoefficients {q : ℕ} (hq : 6 ≤ q)
    (G : T → SmoothCoefficient period) (K : ∀ t, CoefficientJet period standardDirection q (G t))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G t).coefficient x v, v⟫_ℝ)
    (hG : Continuous (fun t => coefficientSobolevOperator period (K t)))
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C₀ : C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q))
    (C : Fin 3 → C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q))
    (z : C(T, SobolevSpace period (q+1))) (r : C(T, SobolevSpace period q)) :
    Coefficients T (SobolevSpace period (q+1)) (SobolevSpace period q) where
  projection := pressureProjectionPath period G K κ m c hc hpos hG
  forcing := r
  linear := ⟨fun t => linearize (eulerBilinear period hq L hL (fun i => C i t))
      ((C₀ t).comp (truncateOperator period q)) (z t),
    linearize_continuous _ _ _ (eulerBilinear_continuous period hq L hL _ (fun i => (C i).continuous))
      (C₀.continuous.clm_comp_const (truncateOperator period q)) z.continuous⟩
  quadratic := ⟨fun t => eulerBilinear period hq L hL (fun i => C i t),
    eulerBilinear_continuous period hq L hL _ (fun i => (C i).continuous)⟩

/-- The correction is exactly pressure applied to the residual and the nonlinear increment about z. -/
theorem correction_source_identity {q : ℕ} (hq : 6 ≤ q)
    (G : T → SmoothCoefficient period) (K : ∀ t, CoefficientJet period standardDirection q (G t))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G t).coefficient x v, v⟫_ℝ)
    (hG : Continuous (fun t => coefficientSobolevOperator period (K t)))
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C₀ : C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q))
    (C : Fin 3 → C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q))
    (z : C(T, SobolevSpace period (q+1))) (r : C(T, SobolevSpace period q))
    (t : T) (e : SobolevSpace period (q+1)) :
    (correctionCoefficients period hq G K κ m c hc hpos hG L hL C₀ C z r).apply t e =
      -(projectedSourceOperator period (K t) κ m c hc (hpos t)
        (r t + C₀ t (truncateOperator period q e) +
          eulerBilinear period hq L hL (fun i => C i t) (z t+e) (z t+e) -
          eulerBilinear period hq L hL (fun i => C i t) (z t) (z t))) := by
  change -(projectedSourceOperator period (K t) κ m c hc (hpos t)
    (r t + linearize (eulerBilinear period hq L hL (fun i => C i t))
      ((C₀ t).comp (truncateOperator period q)) (z t) e +
      eulerBilinear period hq L hL (fun i => C i t) e e)) = _
  congr 2
  simp only [linearize_apply, map_add, add_apply, ContinuousLinearMap.comp_apply]
  abel

/-- The actual nonlinear correction source is divergence-free for every input. -/
theorem correction_source_gradient_zero {q : ℕ} (hq : 6 ≤ q)
    (G : T → SmoothCoefficient period) (K : ∀ t, CoefficientJet period standardDirection q (G t))
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ t x v, c*‖v‖^2 ≤ ⟪(G t).coefficient x v, v⟫_ℝ)
    (hG : Continuous (fun t => coefficientSobolevOperator period (K t)))
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C₀ : C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q))
    (C : Fin 3 → C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q))
    (z : C(T, SobolevSpace period (q+1))) (r : C(T, SobolevSpace period q))
    (t : T) (e : SobolevSpace period (q+1)) :
    gradientProjection period κ m (value period
      ((correctionCoefficients period hq G K κ m c hc hpos hG L hL C₀ C z r).apply t e)) = 0 := by
  rw [correction_source_identity]
  change gradientProjection period κ m (-value period (projectedSourceOperator period (K t) κ m c hc (hpos t) _)) = 0
  rw [map_neg, projectedSource_gradient_zero, neg_zero]

end EulerCorrectionOperators
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual Gaussian heat and Volterra integrals preserve the lifted divergence constraint. -/

noncomputable section

namespace EulerDivergenceFreeHeat

open MeasureTheory ProbabilityTheory EulerLiftedGradientSpace EulerGaussianCylinderHeat
  EulerCylinderSobolevSpace EulerSobolevHeat EulerVolterraConvolution EulerSobolevCoefficientPressure
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The actual lifted gradient projection commutes with each Gaussian directional heat average. -/
theorem gradientProjection_lineHeat (κ : ℝ) (m : Vector3) (a : LiftTangent) (v : ℝ≥0) (f : LiftL2 period) :
    gradientProjection period κ m (lineHeat period a v f) =
      lineHeat period a v (gradientProjection period κ m f) := by
  unfold lineHeat
  rw [← (gradientProjection period κ m).integral_comp_comm (lineOrbit_integrable period a f _)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r =>
    (gradientProjection_translation period κ m (EulerPressureSpatialRegularity.translationPath period a r) f).symm

/-- The lifted gradient projection commutes with every finite product of Gaussian heat averages. -/
theorem gradientProjection_heatList (κ : ℝ) (m : Vector3) (directions : List LiftTangent)
    (v : ℝ≥0) (f : LiftL2 period) :
    gradientProjection period κ m (heatList period directions v f) =
      heatList period directions v (gradientProjection period κ m f) := by
  induction directions with
  | nil => rfl
  | cons a tail ih => rw [heatList, heatList, gradientProjection_lineHeat, ih]

/-- The actual cylinder heat semigroup preserves the lifted gradient projection exactly. -/
theorem gradientProjection_cylinderHeat (κ : ℝ) (m : Vector3) (v : ℝ≥0) (f : LiftL2 period) :
    gradientProjection period κ m (cylinderHeat period v f) =
      cylinderHeat period v (gradientProjection period κ m f) :=
  gradientProjection_heatList period κ m cylinderDirections v f

/-- The continuous constraint map on an actual complete Sobolev space. -/
def gradientEvaluation (q : ℕ) (κ : ℝ) (m : Vector3) : SobolevSpace period q →L[ℝ] LiftL2 period :=
  (gradientProjection period κ m).comp (valueOperator period q)

/-- The Sobolev constraint is exactly the underlying lifted L² gradient projection. -/
@[simp]
theorem gradientEvaluation_apply {q : ℕ} (κ : ℝ) (m : Vector3) (u : SobolevSpace period q) :
    gradientEvaluation period q κ m u = gradientProjection period κ m (value period u) := rfl

/-- Vanishing of the continuous constraint map is exactly membership in the genuine divergence-free subspace. -/
theorem gradientEvaluation_zero_iff {q : ℕ} (κ : ℝ) (m : Vector3) (u : SobolevSpace period q) :
    gradientEvaluation period q κ m u = 0 ↔ value period u ∈ divergenceFreeSpace period κ m := by
  constructor
  · intro h
    apply (gradientSpace period κ m).orthogonalProjectionOnto_eq_zero_iff.mp
    apply Subtype.ext
    exact h
  · intro h
    have hz := (gradientSpace period κ m).orthogonalProjectionOnto_eq_zero_iff.mpr h
    exact congrArg Subtype.val hz

/-- The Sobolev heat flow evolves the divergence constraint by the same genuine L² heat semigroup. -/
theorem gradientEvaluation_heat {q : ℕ} (κ : ℝ) (m : Vector3) (v : ℝ≥0) (u : SobolevSpace period q) :
    gradientEvaluation period q κ m (heatOperator period q v u) =
      cylinderHeat period v (gradientEvaluation period q κ m u) := by
  rw [gradientEvaluation_apply, heatOperator_value, gradientProjection_cylinderHeat, gradientEvaluation_apply]

/-- The derivative-gaining heat operator preserves vanishing lifted divergence. -/
theorem heatGain_preserves_gradient_zero {q : ℕ} (κ : ℝ) (m : Vector3)
    (v : ℝ≥0) (hv : 0 < v) (u : SobolevSpace period q)
    (hu : gradientEvaluation period q κ m u = 0) :
    gradientEvaluation period (q + 1) κ m (heatGain period q v hv u) = 0 := by
  rw [gradientEvaluation_apply, heatGain_value, gradientProjection_cylinderHeat]
  change cylinderHeat period v (gradientEvaluation period q κ m u) = 0
  rw [hu, map_zero]

/-- The actual viscosity-scaled heat kernel preserves zero lifted divergence at every real time. -/
theorem heatKernel_preserves_gradient_zero {q : ℕ} (κ : ℝ) (m : Vector3) (ν : ℝ) (hν : 0 < ν)
    (r : ℝ) (u : SobolevSpace period q) (hu : gradientEvaluation period q κ m u = 0) :
    gradientEvaluation period (q + 1) κ m (heatKernel period q ν hν r u) = 0 := by
  by_cases hr : 0 < r
  · rw [heatKernel, dif_pos hr]
    exact heatGain_preserves_gradient_zero period κ m _ _ u hu
  · simp only [heatKernel, hr, dite_false, zero_apply, map_zero]

/-- The actual Bochner Volterra convolution of divergence-free forcing remains divergence-free. -/
theorem heatConvolution_preserves_gradient_zero {q : ℕ} (κ : ℝ) (m : Vector3)
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Set.Icc (0 : ℝ) T, SobolevSpace period q))
    (hf : ∀ t, gradientEvaluation period q κ m (f t) = 0) (t : Set.Icc (0 : ℝ) T) :
    gradientEvaluation period (q + 1) κ m
      (convolution T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
        (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
        (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
        (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t) = 0 := by
  let L := gradientEvaluation period (q + 1) κ m
  change L (∫ r in Set.Ioc 0 T, causalIntegrand T hT (heatKernel period q ν hν) f t r) = 0
  rw [← L.integral_comp_comm (causalIntegrand_integrable T hT (heatKernel period q ν hν)
    (parabolicKernelBound ν) (heatKernel_joint_continuous period q ν hν)
    (parabolicKernelBound_integrable ν T hT) (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
    (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t)]
  apply integral_eq_zero_of_ae
  exact Filter.Eventually.of_forall fun r => by
    by_cases hr : r ≤ t.val
    · simp only [causalIntegrand, Set.indicator, Set.mem_Iic, hr, ite_true]
      exact heatKernel_preserves_gradient_zero period κ m ν hν r _ (hf _)
    · simp only [causalIntegrand, Set.indicator, Set.mem_Iic, hr, ite_false, map_zero, Pi.zero_apply]

/-- Every actual heat mild solution with projected forcing preserves the initial lifted divergence constraint. -/
theorem mild_solution_preserves_gradient_zero {q : ℕ} (κ : ℝ) (m : Vector3)
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T) (u₀ : SobolevSpace period (q + 1))
    (hu₀ : gradientEvaluation period (q + 1) κ m u₀ = 0)
    (F : Set.Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Set.Icc (0 : ℝ) T × SobolevSpace period (q + 1) => F p.1 p.2))
    (hFzero : ∀ t u, gradientEvaluation period q κ m (F t u) = 0)
    (u : C(Set.Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Set.Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (Set.projIcc 0 T hT (t.val - r)) (u (Set.projIcc 0 T hT (t.val - r))))) :
    ∀ t, gradientEvaluation period (q + 1) κ m (u t) = 0 := by
  intro t
  let f := pathNonlinearity T F hF u
  have hconv := heatConvolution_preserves_gradient_zero period κ m ν hν T hT f (fun s => hFzero s (u s)) t
  have hci := convolution_eq_interval T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
    (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
    (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
    (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t
  rw [hci] at hconv
  rw [hsol t, map_add, gradientEvaluation_heat, hu₀, map_zero, zero_add]
  exact hconv

end EulerDivergenceFreeHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! The local quadratic heat construction preserves the actual lifted divergence constraint. -/

noncomputable section

namespace EulerQuadraticSource

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerDivergenceFreeHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance constraintSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance constraintSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- A local solution driven by the actual divergence-free projected source has zero lifted divergence at every time. -/
theorem exists_local_quadratic_divergenceFree (q : ℕ) (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 < S)
    (κ : ℝ) (m : Vector3) (u₀ : SobolevSpace period (q+1))
    (hu₀ : gradientProjection period κ m (value period u₀) = 0)
    (C : Coefficients (Icc (0 : ℝ) S) (SobolevSpace period (q+1)) (SobolevSpace period q))
    (hC : ∀ t u, gradientProjection period κ m (value period (C.apply t u)) = 0) :
    ∃ (T : ℝ) (hT : 0 < T) (hTS : T ≤ S),
      ∃ u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)),
        ‖u‖ ≤ ‖u₀‖+1 ∧ u ⟨0, le_rfl, hT.le⟩ = u₀ ∧
        (∀ t, value period (u t) ∈ divergenceFreeSpace period κ m) ∧
        ∀ t, u t = quadraticDuhamel period ν hν hT.le hTS C u₀ u t := by
  obtain ⟨T, hT, hTS, u, hu, hi, hsol⟩ := exists_local_quadratic_mild period q ν hν S hS u₀ C
  refine ⟨T, hT, hTS, u, hu, hi, ?_, hsol⟩
  let F := (C.comp (timeInclusion hTS)).apply
  have hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q+1) => F p.1 p.2) :=
    (C.comp (timeInclusion hTS)).continuous
  have hz := mild_solution_preserves_gradient_zero period κ m ν hν T hT.le u₀ hu₀ F hF
    (fun t v => hC (timeInclusion hTS t) v) u hsol
  intro t
  exact (gradientEvaluation_zero_iff period κ m (u t)).mp (hz t)

end EulerQuadraticSource
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine local divergence-free viscous correction for the transformed Euler equation. -/

noncomputable section

namespace EulerCorrectionOperators

open MeasureTheory InnerProductSpace Set EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevTransport
  EulerSobolevCoefficientPressure EulerQuadraticSource
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance dataSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance dataSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- An actual smooth spatial coefficient with its genuine finite Sobolev jet and continuous time action. -/
structure CoefficientPath (q : ℕ) (T : Type*) [TopologicalSpace T] where
  coefficient : T → SmoothCoefficient period
  jet : ∀ t, CoefficientJet period standardDirection q (coefficient t)
  continuous : Continuous (fun t => coefficientSobolevOperator period (jet t))

/-- The path acts by actual pointwise multiplication at each time. -/
def CoefficientPath.operatorPath {q : ℕ} {T : Type*} [TopologicalSpace T]
    (A : CoefficientPath period q T) : C(T, SobolevSpace period q →L[ℝ] SobolevSpace period q) :=
  ⟨fun t => coefficientSobolevOperator period (A.jet t), A.continuous⟩

/-- The concrete coefficient and approximate-solution data of the viscous Euler error equation. -/
structure CorrectionData (q : ℕ) (T : Type*) [TopologicalSpace T] where
  κ : ℝ
  direction : Vector3
  scale_bound : |κ| ≤ 1
  direction_bound : ‖direction‖ ≤ 1
  metric : CoefficientPath period q T
  coercivity : ℝ
  coercivity_pos : 0 < coercivity
  metric_pos : ∀ t x v, coercivity * ‖v‖^2 ≤ ⟪(metric.coefficient t).coefficient x v,v⟫_ℝ
  linear : CoefficientPath period q T
  quadratic : Fin 3 → CoefficientPath period q T
  approximation : C(T, SobolevSpace period (q+1))
  residual : C(T, SobolevSpace period q)

/-- The actual pressure-projected nonlinear correction source generated by the concrete data. -/
def CorrectionData.coefficients {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) :
    Coefficients T (SobolevSpace period (q+1)) (SobolevSpace period q) :=
  correctionCoefficients period hq D.metric.coefficient D.metric.jet D.κ D.direction D.coercivity
    D.coercivity_pos D.metric_pos D.metric.continuous (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear.operatorPath (fun i => (D.quadratic i).operatorPath) D.approximation D.residual

/-- The actual error source is exactly divergence-free; this property is derived from pressure coercivity. -/
theorem CorrectionData.source_gradient_zero {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (u : SobolevSpace period (q+1)) :
    gradientProjection period D.κ D.direction (value period ((D.coefficients period hq).apply t u)) = 0 :=
  correction_source_gradient_zero period hq D.metric.coefficient D.metric.jet D.κ D.direction D.coercivity
    D.coercivity_pos D.metric_pos D.metric.continuous (velocityComponents D.κ D.direction)
    (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
    D.linear.operatorPath (fun i => (D.quadratic i).operatorPath) D.approximation D.residual t u

/-- The actual Euler correction equation has a positive-time mild solution with zero initial error and the genuine divergence constraint. -/
theorem exists_local_euler_correction {q : ℕ} (hq : 6 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (S : ℝ) (hS : 0 < S) (D : CorrectionData period q (Icc (0 : ℝ) S)) :
    ∃ (T : ℝ) (hT : 0 < T) (hTS : T ≤ S),
      ∃ e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)),
        ‖e‖ ≤ 1 ∧ e ⟨0, le_rfl, hT.le⟩ = 0 ∧
        (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        ∀ t, e t = quadraticDuhamel period ν hν hT.le hTS (D.coefficients period hq) 0 e t := by
  have hzero : gradientProjection period D.κ D.direction (value period (0 : SobolevSpace period (q+1))) = 0 := map_zero _
  obtain ⟨T, hT, hTS, e, he, hi, hd, hsol⟩ := exists_local_quadratic_divergenceFree period q ν hν S hS
    D.κ D.direction 0 hzero (D.coefficients period hq) (D.source_gradient_zero period hq)
  exact ⟨T, hT, hTS, e, by simpa only [norm_zero, zero_add] using he, hi, hd, hsol⟩

end EulerCorrectionOperators
end
end EulerChunkUnit

section EulerChunkUnit

/-! The Gaussian variance generator is one half of the genuine squared translation derivative. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerLiftedWeakDerivative EulerClosedTranslationGraph
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A continuous real-parameter extension of the Gaussian average, constant for negative variance. -/
def realLineHeat (a : LiftTangent) (t : ℝ) (f : LiftL2 period) : LiftL2 period :=
  ∫ x : ℝ, lineOrbit period a f (Real.sqrt t * x) ∂gaussianReal 0 1

theorem realLineHeat_eq (a : LiftTangent) {t : ℝ} (ht : 0 ≤ t) (f : LiftL2 period) :
    realLineHeat period a t f = lineHeat period a ⟨t, ht⟩ f :=
  (lineHeat_eq_standardGaussian period a ⟨t, ht⟩ f).symm

@[simp] theorem realLineHeat_zero (a : LiftTangent) (f : LiftL2 period) : realLineHeat period a 0 f = f := by
  rw [realLineHeat_eq period a le_rfl]
  exact lineHeat_zero period a f

theorem realLineHeat_continuous (a : LiftTangent) (f : LiftL2 period) :
    Continuous (fun t : ℝ => realLineHeat period a t f) := by
  apply continuous_of_dominated (bound := fun _ : ℝ => ‖f‖)
  · intro t
    exact ((lineOrbit_continuous period a f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall (fun x => (lineOrbit_norm period a f _).le)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun x =>
      (lineOrbit_continuous period a f).comp (Real.continuous_sqrt.mul_const x))

/-- The chain-rule derivative of a scaled orbit, before Gaussian integration. -/
theorem scaledOrbit_hasDerivAt (a : LiftTangent) (f g : LiftL2 period)
    (hD : HasDerivAt (lineOrbit period a f) g 0) (x t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => lineOrbit period a f (Real.sqrt s * x))
      ((x / (2 * Real.sqrt t)) • lineOrbit period a g (Real.sqrt t * x)) t := by
  have ho := translation_hasDerivAt_all period a f g hD (Real.sqrt t * x)
  have hs := (Real.hasDerivAt_sqrt ht.ne').mul_const x
  have h := ho.scomp t hs
  convert! h using 1
  change (x / (2 * Real.sqrt t)) • lineOrbit period a g (Real.sqrt t * x) =
    (1 / (2 * Real.sqrt t) * x) • lineOrbit period a g (Real.sqrt t * x)
  congr 1
  ring

/-- Differentiation of the Gaussian average at positive variance is justified by an integrable first moment. -/
theorem realLineHeat_hasDerivAt_moment (a : LiftTangent) (f g : LiftL2 period)
    (hD : HasDerivAt (lineOrbit period a f) g 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => realLineHeat period a s f)
      (∫ x : ℝ, (x / (2 * Real.sqrt t)) • lineOrbit period a g (Real.sqrt t * x) ∂gaussianReal 0 1) t := by
  let F : ℝ → ℝ → LiftL2 period := fun s x => lineOrbit period a f (Real.sqrt s * x)
  let F' : ℝ → ℝ → LiftL2 period := fun s x => (x / (2 * Real.sqrt s)) • lineOrbit period a g (Real.sqrt s * x)
  let B : ℝ → ℝ := fun x => (‖x‖ / (2 * Real.sqrt (t/2))) * ‖g‖
  have hhalf : 0 < t/2 := by linarith
  have hder (x s : ℝ) (hs : s ∈ Set.Ioi (t/2)) : HasDerivAt (fun r => F r x) (F' s x) s :=
    scaledOrbit_hasDerivAt period a f g hD x s (hhalf.trans hs)
  have hbound : ∀ x s : ℝ, s ∈ Set.Ioi (t/2) → ‖F' s x‖ ≤ B x := by
    intro x s hs
    have hspos : 0 < s := hhalf.trans hs
    dsimp [F', B]
    rw [norm_smul, lineOrbit_norm, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hspos))]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (abs_nonneg x)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr hhalf))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.le) (by norm_num))) (norm_nonneg g)
  have hFint : Integrable (F t) (gaussianReal 0 1) :=
    Integrable.of_bound ((lineOrbit_continuous period a f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      ‖f‖ (Filter.Eventually.of_forall (fun x => (lineOrbit_norm period a f _).le))
  have hBint : Integrable B (gaussianReal 0 1) :=
    ((gaussianId_integrable 1).norm.div_const (2 * Real.sqrt (t/2))).mul_const ‖g‖
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := B) (Ioi_mem_nhds (by linarith : t/2 < t))
    (Filter.Eventually.of_forall (fun s =>
      ((lineOrbit_continuous period a f).comp (continuous_const.mul continuous_id)).aestronglyMeasurable))
    hFint
    (((continuous_id.div_const (2 * Real.sqrt t)).smul
      ((lineOrbit_continuous period a g).comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound) hBint (Filter.Eventually.of_forall hder)
  exact h.2

/-- Gaussian scaling rewrites the variance derivative as one half of the averaged orbit derivative. -/
theorem varianceMoment_eq_half_derivative (a : LiftTangent) {t : ℝ} (ht : 0 < t) (g : LiftL2 period) :
    (∫ x : ℝ, (x / (2 * Real.sqrt t)) • lineOrbit period a g (Real.sqrt t * x) ∂gaussianReal 0 1) =
      (1/2 : ℝ) • lineHeatDerivative period a ⟨t, ht.le⟩ g := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hmap : Measure.map (fun x => Real.sqrt t * x) (gaussianReal 0 1) = gaussianReal 0 ⟨t, ht.le⟩ := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := (1 : ℝ≥0)) (Real.sqrt t)
    have he : NNReal.mk (Real.sqrt t ^ 2) (sq_nonneg _) * 1 = (⟨t, ht.le⟩ : ℝ≥0) := by
      apply Subtype.ext
      change Real.sqrt t ^ 2 * 1 = t
      rw [mul_one, Real.sq_sqrt ht.le]
    rw [mul_zero, he] at h
    exact h
  change (∫ x : ℝ, (x / (2 * Real.sqrt t)) • lineOrbit period a g (Real.sqrt t * x) ∂gaussianReal 0 1) =
    (1/2 : ℝ) • (t⁻¹ • ∫ x : ℝ, x • lineOrbit period a g x ∂gaussianReal 0 ⟨t, ht.le⟩)
  have hm := integral_map_of_stronglyMeasurable
    (μ := gaussianReal 0 1) (φ := fun x : ℝ => Real.sqrt t * x)
    (f := fun x : ℝ => x • lineOrbit period a g x) (by fun_prop)
    ((continuous_id.smul (lineOrbit_continuous period a g)).stronglyMeasurable)
  rw [← hmap, hm, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (x / (2 * Real.sqrt t)) • lineOrbit period a g (Real.sqrt t * x) =
    (1/2 : ℝ) • t⁻¹ • (Real.sqrt t * x) • lineOrbit period a g (Real.sqrt t * x)
  simp only [smul_smul]
  congr 1
  field_simp
  rw [Real.sq_sqrt ht.le]

/-- At every positive variance, the generator is one half of the genuine second translation derivative. -/
theorem realLineHeat_generator_pos (a : LiftTangent) (f g h : LiftL2 period)
    (hD : HasDerivAt (lineOrbit period a f) g 0)
    (hDD : HasDerivAt (lineOrbit period a g) h 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => realLineHeat period a s f) ((1/2 : ℝ) • realLineHeat period a t h) t := by
  have hd := realLineHeat_hasDerivAt_moment period a f g hD ht
  rw [varianceMoment_eq_half_derivative period a ht g,
    ← lineHeat_derivative_identity period a (show (⟨t, ht.le⟩ : ℝ≥0) ≠ 0 by intro hz; have hzR := congrArg (fun z : ℝ≥0 => (z : ℝ)) hz; exact ht.ne' hzR) g h hDD,
    ← realLineHeat_eq period a ht.le h] at hd
  exact hd

/-- The generator formula also holds as a genuine right derivative at zero variance. -/
theorem realLineHeat_generator_zero (a : LiftTangent) (f g h : LiftL2 period)
    (hD : HasDerivAt (lineOrbit period a f) g 0)
    (hDD : HasDerivAt (lineOrbit period a g) h 0) :
    HasDerivWithinAt (fun s => realLineHeat period a s f) ((1/2 : ℝ) • h) (Set.Ici 0) 0 := by
  have hlim : Filter.Tendsto (fun s => (1/2 : ℝ) • realLineHeat period a s h)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1/2 : ℝ) • h)) := by
    have hc : ContinuousAt (fun s => (1/2 : ℝ) • realLineHeat period a s h) 0 :=
      ((realLineHeat_continuous period a h).const_smul (1/2 : ℝ)).continuousAt
    simpa only [realLineHeat_zero] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
    (fun t ht => (realLineHeat_generator_pos period a f g h hD hDD ht).differentiableAt.differentiableWithinAt)
    (realLineHeat_continuous period a f).continuousAt.continuousWithinAt self_mem_nhdsWithin
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (realLineHeat_generator_pos period a f g h hD hDD ht).deriv.symm

end EulerGaussianCylinderHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! Differentiation of jointly continuous operator families without operator-norm differentiability. -/

noncomputable section

namespace EulerStrongOperatorDerivative

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The exact slope decomposition for a varying bounded linear operator and a varying input. -/
theorem slope_apply (A : ℝ → E →L[ℝ] F) (u : ℝ → E) (t s : ℝ) :
    slope (fun r => A r (u r)) t s = A s (slope u t s) + slope (fun r => A r (u t)) t s := by
  simp only [slope, vsub_eq_sub, map_smul, map_sub]
  rw [← smul_add]
  congr 1
  abel

/-- A product rule requiring joint strong continuity only at the limiting derivative vector. -/
theorem hasDerivAt_apply (A : ℝ → E →L[ℝ] F) (u : ℝ → E) (t : ℝ) (u' : E) (a' : F)
    (hu : HasDerivAt u u' t) (ha : HasDerivAt (fun s => A s (u t)) a' t)
    (hc : ContinuousAt (fun p : ℝ × E => A p.1 p.2) (t, u')) :
    HasDerivAt (fun s => A s (u s)) (A t u' + a') t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hfirst : Tendsto (fun s => A s (slope u t s)) (𝓝[≠] t) (𝓝 (A t u')) :=
    hc.tendsto.comp ((show Tendsto (fun r : ℝ => r) (𝓝[≠] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds hu.tendsto_slope)
  exact (hfirst.add ha.tendsto_slope).congr'
    (Filter.Eventually.of_forall (fun s => (slope_apply A u t s).symm))

/-- The same product rule for a one-sided derivative. -/
theorem hasDerivWithinAt_apply (A : ℝ → E →L[ℝ] F) (u : ℝ → E) (t : ℝ) (s : Set ℝ) (u' : E) (a' : F)
    (hu : HasDerivWithinAt u u' s t) (ha : HasDerivWithinAt (fun r => A r (u t)) a' s t)
    (hc : ContinuousAt (fun p : ℝ × E => A p.1 p.2) (t, u')) :
    HasDerivWithinAt (fun r => A r (u r)) (A t u' + a') s t := by
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have hfirst : Tendsto (fun r => A r (slope u t r)) (𝓝[s \ {t}] t) (𝓝 (A t u')) :=
    hc.tendsto.comp ((show Tendsto (fun r : ℝ => r) (𝓝[s \ {t}] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds
      (hasDerivWithinAt_iff_tendsto_slope.mp hu))
  exact (hfirst.add (hasDerivWithinAt_iff_tendsto_slope.mp ha)).congr'
    (Filter.Eventually.of_forall (fun r => (slope_apply A u t r).symm))

end EulerStrongOperatorDerivative

namespace EulerGaussianCylinderHeat

open MeasureTheory ProbabilityTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerLiftedWeakDerivative EulerClosedTranslationGraph EulerStrongOperatorDerivative
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The real extension is the nonnegative-variance heat operator evaluated at the positive part. -/
theorem realLineHeat_eq_toNNReal (a : LiftTangent) (t : ℝ) (f : LiftL2 period) :
    realLineHeat period a t f = lineHeat period a t.toNNReal f := by
  rw [realLineHeat, lineHeat_eq_standardGaussian]
  have hs : Real.sqrt (t.toNNReal : ℝ) = Real.sqrt t := by simp only [Real.sqrt, Real.toNNReal_coe]
  rw [hs]

/-- Real-parameter version of the actual bounded heat operator. -/
def realLineHeatOperator (a : LiftTangent) (t : ℝ) : LiftL2 period →L[ℝ] LiftL2 period :=
  lineHeatOperator period a t.toNNReal

@[simp] theorem realLineHeatOperator_apply (a : LiftTangent) (t : ℝ) (f : LiftL2 period) :
    realLineHeatOperator period a t f = realLineHeat period a t f :=
  (realLineHeat_eq_toNNReal period a t f).symm

theorem realLineHeat_joint_continuous (a : LiftTangent) :
    Continuous (fun p : ℝ × LiftL2 period => realLineHeat period a p.1 p.2) := by
  simp_rw [realLineHeat_eq_toNNReal]
  exact (lineHeat_joint_continuous period a).comp
    ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)

/-- Product rule for the real heat operator applied to a differentiable input curve. -/
theorem realLineHeat_varying_input (a : LiftTangent) (u : ℝ → LiftL2 period) (t : ℝ)
    (u' g h : LiftL2 period) (ht : 0 < t) (hu : HasDerivAt u u' t)
    (hD : HasDerivAt (lineOrbit period a (u t)) g 0)
    (hDD : HasDerivAt (lineOrbit period a g) h 0) :
    HasDerivAt (fun s => realLineHeat period a s (u s))
      (realLineHeat period a t u' + (1/2 : ℝ) • realLineHeat period a t h) t := by
  have h := hasDerivAt_apply (realLineHeatOperator period a) u t u'
    ((1/2 : ℝ) • realLineHeat period a t h) hu
    (by simpa only [realLineHeatOperator_apply] using realLineHeat_generator_pos period a (u t) g h hD hDD ht)
    (by simpa only [realLineHeatOperator_apply] using (realLineHeat_joint_continuous period a).continuousAt (x := (t,u')))
  simpa only [realLineHeatOperator_apply] using h

end EulerGaussianCylinderHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! Dissipation of the genuine cylinder Laplacian in a variable positive metric. -/

noncomputable section

namespace EulerMetricHeatEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerLiftedWeakDerivative EulerLiftedPressure
  EulerPressureSpatialRegularity EulerSpatialSobolevInverse EulerCylinderSobolev
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual multiplier by a directional derivative of a smooth metric coefficient. -/
def directionalCoefficientOperator (K : SmoothCoefficient period) (a : LiftTangent) :
    LiftL2 period →L[ℝ] LiftL2 period :=
  coefficientOperator (translatedCoefficientDerivative period a K.coefficient 0)
    (translatedCoefficientDerivative_measurable period a K.coefficient K.smooth)
    (K.firstBound * ‖a‖₊)
    (fun x => translatedCoefficientDerivative_bound period a K.coefficient K.firstBound K.norm_first x)

/-- The directional coefficient multiplier has the expected first-derivative norm bound. -/
theorem directionalCoefficientOperator_bound (K : SmoothCoefficient period) (a : LiftTangent)
    (f : LiftL2 period) :
    ‖directionalCoefficientOperator period K a f‖ ≤ (K.firstBound : ℝ) * ‖a‖ * ‖f‖ := by
  have h := coefficientOperator_norm_le (translatedCoefficientDerivative period a K.coefficient 0)
    (translatedCoefficientDerivative_measurable period a K.coefficient K.smooth)
    (K.firstBound * ‖a‖₊)
    (fun x => translatedCoefficientDerivative_bound period a K.coefficient K.firstBound K.norm_first x)
  have h' : ‖directionalCoefficientOperator period K a‖ ≤ (K.firstBound : ℝ) * ‖a‖ := by
    simpa only [directionalCoefficientOperator, NNReal.coe_mul, coe_nnnorm] using h
  exact ((directionalCoefficientOperator period K a).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right h' (norm_nonneg f))

/-- Strong translation differentiation of an actual coefficient product. -/
theorem metric_product_hasDerivAt (K : SmoothCoefficient period) (a : LiftTangent)
    (f f' : LiftL2 period)
    (hf : HasDerivAt (fun t => translation period (translationPath period a t) f) f' 0) :
    HasDerivAt (fun t => translation period (translationPath period a t) (K.operator f))
      (K.operator f' + directionalCoefficientOperator period K a f) 0 := by
  have hprod := (K.operator_translation_hasDerivAt a).clm_apply hf
  have hcov : (fun t => coefficientOperator
      (translatedCoefficient period (translationPath period a t) K.coefficient)
      (translatedCoefficient_measurable period (translationPath period a t) K.coefficient K.measurable)
      K.bound (fun x => K.norm_bound (x + translationPath period a t))
      (translation period (translationPath period a t) f)) =
      fun t => translation period (translationPath period a t) (K.operator f) := by
    funext t
    exact (coefficientOperator_translation period (translationPath period a t) K.coefficient
      K.measurable K.bound K.norm_bound f).symm
  rw [hcov] at hprod
  have hop0 : coefficientOperator
      (translatedCoefficient period (translationPath period a 0) K.coefficient)
      (translatedCoefficient_measurable period (translationPath period a 0) K.coefficient K.measurable)
      K.bound (fun x => K.norm_bound (x + translationPath period a 0)) = K.operator := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [coefficientOperator_ae
      (translatedCoefficient period (translationPath period a 0) K.coefficient)
      (translatedCoefficient_measurable period (translationPath period a 0) K.coefficient K.measurable)
      K.bound (fun x => K.norm_bound (x + translationPath period a 0)) u,
      K.operator_ae u] with x hx hy
    rw [hx, hy]
    simp [translatedCoefficient]
  rw [hop0] at hprod
  simp only [translationPath_zero, translation_zero] at hprod
  convert hprod using 1 <;> first | rfl | exact add_comm _ _

/-- Exact metric integration by parts for one genuine second translation derivative. -/
theorem metric_second_derivative_identity (K : SmoothCoefficient period) (a : LiftTangent)
    (f f' f'' : LiftL2 period)
    (hf : HasDerivAt (fun t => translation period (translationPath period a t) f) f' 0)
    (hf' : HasDerivAt (fun t => translation period (translationPath period a t) f') f'' 0) :
    ⟪K.operator f, f''⟫_ℝ = -⟪K.operator f', f'⟫_ℝ -
      ⟪directionalCoefficientOperator period K a f, f'⟫_ℝ := by
  have h := translation_derivative_pairing period a (K.operator f)
    (K.operator f' + directionalCoefficientOperator period K a f) f' f''
    (metric_product_hasDerivAt period K a f f' hf) hf'
  rw [inner_add_left] at h
  linarith

omit [Fact (0 < period)] in
/-- The scalar Young inequality with the precise coercivity constant used in heat energy. -/
theorem metric_cross_young (c D x y : ℝ) (hc : 0 < c) :
    D * x * y ≤ (c ^ 2 / 2) * y ^ 2 + (D ^ 2 / (2 * c ^ 2)) * x ^ 2 := by
  have hs := sq_nonneg (c ^ 2 * y - D * x)
  have hden : 0 < 2 * c ^ 2 := by positivity
  have heq : (c ^ 2 / 2) * y ^ 2 + (D ^ 2 / (2 * c ^ 2)) * x ^ 2 - D * x * y =
      (c ^ 2 * y - D * x) ^ 2 / (2 * c ^ 2) := by
    field_simp
    ring
  have h := div_nonneg hs hden.le
  rw [← heq] at h
  linarith

/-- A positive metric absorbs half of the second-derivative dissipation, leaving an explicit L² error. -/
theorem metric_second_derivative_bound (K : SmoothCoefficient period) (a : LiftTangent)
    (f f' f'' : LiftL2 period)
    (hf : HasDerivAt (fun t => translation period (translationPath period a t) f) f' 0)
    (hf' : HasDerivAt (fun t => translation period (translationPath period a t) f') f'' 0)
    (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K.coefficient x v, v⟫_ℝ) :
    ⟪K.operator f, f''⟫_ℝ ≤ -(c ^ 2 / 2) * ‖f'‖ ^ 2 +
      (((K.firstBound : ℝ) * ‖a‖) ^ 2 / (2 * c ^ 2)) * ‖f‖ ^ 2 := by
  rw [metric_second_derivative_identity period K a f f' f'' hf hf']
  have hcoer : c ^ 2 * ‖f'‖ ^ 2 ≤ ⟪K.operator f', f'⟫_ℝ :=
    coefficientOperator_coercive K.coefficient K.measurable K.bound K.norm_bound (c ^ 2) hpos f'
  have hcross : -⟪directionalCoefficientOperator period K a f, f'⟫_ℝ ≤
      ((K.firstBound : ℝ) * ‖a‖) * ‖f‖ * ‖f'‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (directionalCoefficientOperator period K a f) f'
    have hb := mul_le_mul_of_nonneg_right (directionalCoefficientOperator_bound period K a f)
      (norm_nonneg f')
    have ha := neg_le_abs ⟪directionalCoefficientOperator period K a f, f'⟫_ℝ
    rw [Real.norm_eq_abs] at h
    exact ha.trans (h.trans hb)
  have hy := metric_cross_young c ((K.firstBound : ℝ) * ‖a‖) ‖f‖ ‖f'‖ hc
  linarith

/-- Every standard angular or spatial cylinder coordinate vector has norm one. -/
theorem standardDirection_norm (i : Fin 4) : ‖standardDirection i‖ = 1 := by
  cases i using Fin.cases <;> simp [Prod.norm_def]

/-- The actual cylinder Laplacian assembled from strong second coordinate derivatives. -/
def jetLaplacian {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f) : LiftL2 period :=
  ∑ i : Fin 4, J.word (fun _ : Fin 2 => i)

/-- The L² metric heat estimate for an actual second-order cylinder jet. -/
theorem metric_heat_bound (K : SmoothCoefficient period) (f : LiftL2 period)
    (J : SpatialJet period standardDirection 2 f) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K.coefficient x v, v⟫_ℝ) :
    ⟪K.operator f, jetLaplacian period J⟫_ℝ ≤
      -(c ^ 2 / 2) * ∑ i : Fin 4, ‖J.word (fun _ : Fin 1 => i)‖ ^ 2 +
      (2 * (K.firstBound : ℝ) ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by
  have hfirst (i : Fin 4) : HasDerivAt
      (fun t => translation period (translationPath period (standardDirection i) t) f)
      (J.word (fun _ : Fin 1 => i)) 0 := by
    have hw : Fin.cons i (Fin.elim0 : Fin 0 → Fin 4) = (fun _ : Fin 1 => i) := by
      funext j
      fin_cases j
      rfl
    simpa only [SpatialJet.word_zero, hw] using
      J.word_hasDerivAt (by omega : 0 < 2) (Fin.elim0 : Fin 0 → Fin 4) i
  have hsecond (i : Fin 4) : HasDerivAt
      (fun t => translation period (translationPath period (standardDirection i) t)
        (J.word (fun _ : Fin 1 => i))) (J.word (fun _ : Fin 2 => i)) 0 := by
    convert J.word_hasDerivAt (by omega : 1 < 2) (fun _ : Fin 1 => i) i using 1
    congr 1
    funext j
    cases j using Fin.cases <;> rfl
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    metric_second_derivative_bound period K (standardDirection i) f
      (J.word (fun _ : Fin 1 => i)) (J.word (fun _ : Fin 2 => i)) (hfirst i) (hsecond i) c hc hpos)
  simp only [standardDirection_norm, mul_one] at hsum
  simp only [jetLaplacian, inner_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum ⊢
  have harith : (K.firstBound : ℝ) ^ 2 / (2 * c ^ 2) * ((4 : ℝ) * ‖f‖ ^ 2) =
      (2 * (K.firstBound : ℝ) ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by ring
  simpa only [Nat.cast_ofNat, harith] using hsum

/-- The sum of the four actual classical second coordinate derivatives on the cylinder. -/
def classicalLaplacian (g : LiftDomain period → Vector3) : LiftDomain period → Vector3 :=
  fun x => ∑ i : Fin 4, fieldDerivative period (standardDirection i)
    (fieldDerivative period (standardDirection i) g) x

/-- The jet Laplacian is represented by the actual classical Laplacian of every smooth representative. -/
theorem jetLaplacian_ae {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f)
    (g : LiftDomain period → Vector3)
    (hrep : (f : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (jetLaplacian period J : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      classicalLaplacian period g := by
  have hword (i : Fin 4) : (J.word (fun _ : Fin 2 => i) : LiftDomain period → Vector3)
      =ᵐ[liftMeasure period] fieldDerivative period (standardDirection i)
        (fieldDerivative period (standardDirection i) g) := by
    simpa only [iteratedFieldDerivative_succ, iteratedFieldDerivative_zero, Fin.tail]
      using EulerStrongSmoothJet.jet_word_ae period (le_refl 2) f J (fun _ : Fin 2 => i) g hrep hg
  have hall : ∀ᵐ x ∂liftMeasure period, ∀ i : Fin 4,
      (J.word (fun _ : Fin 2 => i)) x = fieldDerivative period (standardDirection i)
        (fieldDerivative period (standardDirection i) g) x := ae_all_iff.mpr hword
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin 4))
    (fun i => J.word (fun _ : Fin 2 => i)), hall] with x hx hh
  rw [jetLaplacian, hx]
  exact Finset.sum_congr rfl (fun i _ => hh i)

/-- The metric heat bound is an actual integral estimate for a smooth cylinder representative. -/
theorem classical_metric_heat_bound (K : SmoothCoefficient period) (f : LiftL2 period)
    (J : SpatialJet period standardDirection 2 f) (g : LiftDomain period → Vector3)
    (hrep : (f : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K.coefficient x v, v⟫_ℝ) :
    (∫ x, ⟪K.coefficient x (g x), classicalLaplacian period g x⟫_ℝ ∂liftMeasure period) ≤
      -(c ^ 2 / 2) * ∑ i : Fin 4, ‖J.word (fun _ : Fin 1 => i)‖ ^ 2 +
      (2 * (K.firstBound : ℝ) ^ 2 / c ^ 2) * ‖f‖ ^ 2 := by
  have hi : ⟪K.operator f, jetLaplacian period J⟫_ℝ =
      ∫ x, ⟪K.coefficient x (g x), classicalLaplacian period g x⟫_ℝ ∂liftMeasure period := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [K.operator_ae f, jetLaplacian_ae period J g hrep hg, hrep] with x hK hΔ he
    rw [hK, hΔ, he]
  rw [← hi]
  exact metric_heat_bound period K f J c hc hpos

end EulerMetricHeatEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine cylinder heat semigroup solves the Laplacian evolution equation. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerMetricHeatEnergy EulerStrongOperatorDerivative
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The real extension of a finite commuting heat product. -/
def realHeatList (directions : List LiftTangent) (t : ℝ) (f : LiftL2 period) : LiftL2 period :=
  match directions with
  | [] => f
  | a :: tail => realLineHeat period a t (realHeatList tail t f)

theorem realHeatList_eq (directions : List LiftTangent) {t : ℝ} (ht : 0 ≤ t) (f : LiftL2 period) :
    realHeatList period directions t f = heatList period directions ⟨t, ht⟩ f := by
  induction directions with
  | nil => rfl
  | cons a tail ih =>
    change realLineHeat period a t (realHeatList period tail t f) =
      lineHeat period a ⟨t, ht⟩ (heatList period tail ⟨t, ht⟩ f)
    rw [realLineHeat_eq period a ht, ih]

theorem realLineHeat_add (a : LiftTangent) (t : ℝ) (f g : LiftL2 period) :
    realLineHeat period a t (f+g) = realLineHeat period a t f + realLineHeat period a t g := by
  simp only [realLineHeat_eq_toNNReal, lineHeat_add]

theorem realLineHeat_smul (a : LiftTangent) (t c : ℝ) (f : LiftL2 period) :
    realLineHeat period a t (c • f) = c • realLineHeat period a t f := by
  simp only [realLineHeat_eq_toNNReal, lineHeat_smul]

theorem realHeatList_add (directions : List LiftTangent) (t : ℝ) (f g : LiftL2 period) :
    realHeatList period directions t (f+g) = realHeatList period directions t f + realHeatList period directions t g := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp only [realHeatList, ih, realLineHeat_add]

theorem realHeatList_smul (directions : List LiftTangent) (t c : ℝ) (f : LiftL2 period) :
    realHeatList period directions t (c • f) = c • realHeatList period directions t f := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp only [realHeatList, ih, realLineHeat_smul]

@[simp] theorem realHeatList_zero_field (directions : List LiftTangent) (t : ℝ) :
    realHeatList period directions t 0 = 0 := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp only [realHeatList, ih, realLineHeat_eq_toNNReal, ← lineHeatOperator_apply, map_zero]

@[simp] theorem realHeatList_zero_time (directions : List LiftTangent) (f : LiftL2 period) :
    realHeatList period directions 0 f = f := by
  induction directions with
  | nil => rfl
  | cons a tail ih => simp only [realHeatList, realLineHeat_zero, ih]

theorem realHeatList_eq_toNNReal (directions : List LiftTangent) (t : ℝ) (f : LiftL2 period) :
    realHeatList period directions t f = heatList period directions t.toNNReal f := by
  induction directions with
  | nil => rfl
  | cons a tail ih =>
    change realLineHeat period a t (realHeatList period tail t f) =
      lineHeat period a t.toNNReal (heatList period tail t.toNNReal f)
    rw [realLineHeat_eq_toNNReal, ih]

theorem realHeatList_continuous (directions : List LiftTangent) (f : LiftL2 period) :
    Continuous (fun t : ℝ => realHeatList period directions t f) := by
  simp_rw [realHeatList_eq_toNNReal]
  exact (heatList_continuous period directions f).comp continuous_real_toNNReal

/-- Every strong coordinate derivative commutes with every finite heat product. -/
theorem realHeatList_strongDerivative (directions : List LiftTangent) (a : LiftTangent) (t : ℝ)
    (f g : LiftL2 period) (hD : HasDerivAt (lineOrbit period a f) g 0) :
    HasDerivAt (lineOrbit period a (realHeatList period directions t f))
      (realHeatList period directions t g) 0 := by
  induction directions with
  | nil => exact hD
  | cons b tail ih =>
    simp only [realHeatList, realLineHeat_eq_toNNReal]
    exact lineHeat_strongDerivative period b a t.toNNReal _ _ ih

/-- The finite directional heat product has the sum of its actual second derivatives as generator. -/
theorem realHeatList_generator_pos {ι : Type*} (indices : List ι) (direction : ι → LiftTangent)
    (f : LiftL2 period) (df ddf : ι → LiftL2 period)
    (hD : ∀ i ∈ indices, HasDerivAt (lineOrbit period (direction i) f) (df i) 0)
    (hDD : ∀ i ∈ indices, HasDerivAt (lineOrbit period (direction i) (df i)) (ddf i) 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => realHeatList period (indices.map direction) s f)
      ((1/2 : ℝ) • realHeatList period (indices.map direction) t ((indices.map ddf).sum)) t := by
  induction indices with
  | nil => simpa only [List.map_nil, List.sum_nil, realHeatList, smul_zero] using hasDerivAt_const t f
  | cons i tail ih =>
    have htailD := fun j hj => hD j (List.mem_cons_of_mem i hj)
    have htailDD := fun j hj => hDD j (List.mem_cons_of_mem i hj)
    have hinput := ih htailD htailDD
    have hfirst := realHeatList_strongDerivative period (tail.map direction) (direction i) t f (df i)
      (hD i (List.mem_cons_self ..))
    have hsecond := realHeatList_strongDerivative period (tail.map direction) (direction i) t (df i) (ddf i)
      (hDD i (List.mem_cons_self ..))
    have h := realLineHeat_varying_input period (direction i)
      (fun s => realHeatList period (tail.map direction) s f) t _ _ _ ht hinput hfirst hsecond
    have halg : realLineHeat period (direction i) t
          ((1/2 : ℝ) • realHeatList period (tail.map direction) t ((tail.map ddf).sum)) +
        (1/2 : ℝ) • realLineHeat period (direction i) t (realHeatList period (tail.map direction) t (ddf i)) =
        (1/2 : ℝ) • realHeatList period ((i::tail).map direction) t (((i::tail).map ddf).sum) := by
      rw [realLineHeat_smul, ← smul_add, ← realLineHeat_add, ← realHeatList_add]
      simp only [List.map_cons, List.sum_cons, realHeatList]
      rw [add_comm ((tail.map ddf).sum)]
    rw [halg] at h
    exact h

/-- The full directional generator identity holds as a right derivative at zero as well. -/
theorem realHeatList_generator_zero {ι : Type*} (indices : List ι) (direction : ι → LiftTangent)
    (f : LiftL2 period) (df ddf : ι → LiftL2 period)
    (hD : ∀ i ∈ indices, HasDerivAt (lineOrbit period (direction i) f) (df i) 0)
    (hDD : ∀ i ∈ indices, HasDerivAt (lineOrbit period (direction i) (df i)) (ddf i) 0) :
    HasDerivWithinAt (fun s => realHeatList period (indices.map direction) s f)
      ((1/2 : ℝ) • (indices.map ddf).sum) (Set.Ici 0) 0 := by
  have hlim : Filter.Tendsto (fun s => (1/2 : ℝ) • realHeatList period (indices.map direction) s ((indices.map ddf).sum))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1/2 : ℝ) • (indices.map ddf).sum)) := by
    have hc : ContinuousAt (fun s => (1/2 : ℝ) • realHeatList period (indices.map direction) s ((indices.map ddf).sum)) 0 :=
      ((realHeatList_continuous period _ _).const_smul (1/2 : ℝ)).continuousAt
    simpa only [realHeatList_zero_time] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
    (fun t ht => (realHeatList_generator_pos period indices direction f df ddf hD hDD ht).differentiableAt.differentiableWithinAt)
    (realHeatList_continuous period _ _).continuousAt.continuousWithinAt self_mem_nhdsWithin
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (realHeatList_generator_pos period indices direction f df ddf hD hDD ht).deriv.symm

end EulerGaussianCylinderHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact identification of the Gaussian cylinder generator with the actual strong-jet Laplacian. -/

noncomputable section

namespace EulerGaussianCylinderHeat

open MeasureTheory EulerLiftedGradientSpace EulerPressureSpatialRegularity EulerSpatialSobolevInverse
  EulerCylinderSobolev EulerMetricHeatEnergy
open scoped ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every existing strong Sobolev jet is transported by the genuine heat operator. -/
def cylinderHeatJet {q : ℕ} {f : LiftL2 period} (J : SpatialJet period standardDirection q f) (v : ℝ≥0) :
    SpatialJet period standardDirection q (cylinderHeat period v f) :=
  EulerPressureJetIdentities.SpatialJet.map (cylinderHeat period v)
    (fun a f => (cylinderHeat_translation period v a f).symm) J

/-- Heat preserves every actual derivative coordinate. -/
theorem cylinderHeatJet_word {q n : ℕ} {f : LiftL2 period}
    (J : SpatialJet period standardDirection q f) (v : ℝ≥0) (w : Fin n → Fin 4) :
    (cylinderHeatJet period J v).word w = cylinderHeat period v (J.word w) :=
  EulerPressureJetIdentities.SpatialJet.map_word J (cylinderHeat period v) _ w

/-- The actual heat operator commutes with the true strong-jet Laplacian. -/
theorem cylinderHeatJet_laplacian {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f) (v : ℝ≥0) :
    jetLaplacian period (cylinderHeatJet period J v) = cylinderHeat period v (jetLaplacian period J) := by
  simp only [jetLaplacian, cylinderHeatJet_word, map_sum]

/-- Real-time extension of the cylinder heat semigroup. -/
def realCylinderHeat (t : ℝ) : LiftL2 period →L[ℝ] LiftL2 period := cylinderHeat period t.toNNReal

theorem realCylinderHeat_apply (t : ℝ) (f : LiftL2 period) :
    realCylinderHeat period t f = realHeatList period cylinderDirections t f :=
  (realHeatList_eq_toNNReal period cylinderDirections t f).symm

/-- The actual cylinder heat generator at positive variance is one half of the Laplacian. -/
theorem realCylinderHeat_generator_pos {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => realCylinderHeat period s f)
      ((1/2 : ℝ) • realCylinderHeat period t (jetLaplacian period J)) t := by
  let df : Fin 4 → LiftL2 period := fun i => J.word (fun _ : Fin 1 => i)
  let ddf : Fin 4 → LiftL2 period := fun i => J.word (fun _ : Fin 2 => i)
  have hD (i : Fin 4) : HasDerivAt (lineOrbit period (standardDirection i) f) (df i) 0 := by
    have h := J.word_hasDerivAt (show 0 < 2 by omega) Fin.elim0 i
    have he : Fin.cons i Fin.elim0 = (fun _ : Fin 1 => i) := by
      funext j
      fin_cases j
      rfl
    rw [he, SpatialJet.word_zero] at h
    exact h
  have hDD (i : Fin 4) : HasDerivAt (lineOrbit period (standardDirection i) (df i)) (ddf i) 0 := by
    have h := J.word_hasDerivAt (show 1 < 2 by omega) (fun _ : Fin 1 => i) i
    have he : Fin.cons i (fun _ : Fin 1 => i) = (fun _ : Fin 2 => i) := by
      funext j
      fin_cases j <;> rfl
    rw [he] at h
    exact h
  have h := realHeatList_generator_pos period (List.ofFn (fun i : Fin 4 => i)) standardDirection f df ddf
    (fun i _ => hD i) (fun i _ => hDD i) ht
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn, realCylinderHeat_apply,
    cylinderDirections, jetLaplacian, ddf] using h

/-- The actual cylinder heat generator at zero variance is a right Laplacian derivative. -/
theorem realCylinderHeat_generator_zero {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f) :
    HasDerivWithinAt (fun s => realCylinderHeat period s f)
      ((1/2 : ℝ) • jetLaplacian period J) (Set.Ici 0) 0 := by
  have hc : Continuous (fun t : ℝ => realCylinderHeat period t (jetLaplacian period J)) :=
    (cylinderHeat_continuous period _).comp continuous_real_toNNReal
  have hlim : Filter.Tendsto (fun s => (1/2 : ℝ) • realCylinderHeat period s (jetLaplacian period J))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1/2 : ℝ) • jetLaplacian period J)) := by
    have h := (hc.const_smul (1/2 : ℝ)).continuousAt (x := 0)
    simpa only [Pi.smul_def, realCylinderHeat, Real.toNNReal_zero, cylinderHeat_zero] using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
    (fun t ht => (realCylinderHeat_generator_pos period J ht).differentiableAt.differentiableWithinAt)
    (((cylinderHeat_continuous period f).comp continuous_real_toNNReal).continuousAt.continuousWithinAt)
    self_mem_nhdsWithin
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (realCylinderHeat_generator_pos period J ht).deriv.symm

/-- Variance2νt is the genuine viscosity-ν heat evolution. -/
def viscousCylinderHeat (ν t : ℝ) : LiftL2 period →L[ℝ] LiftL2 period := realCylinderHeat period (2*ν*t)

/-- The constructed heat evolution solves u_t=νΔu, with the actual strong spatial Laplacian. -/
theorem viscousCylinderHeat_equation {f : LiftL2 period} (J : SpatialJet period standardDirection 2 f)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun s => viscousCylinderHeat period ν s f)
      (ν • jetLaplacian period (cylinderHeatJet period J (2*ν*t).toNNReal)) t := by
  have hp : 0 < 2*ν*t := by positivity
  have h := (realCylinderHeat_generator_pos period J hp).scomp t
    ((hasDerivAt_id t).const_mul (2*ν))
  simp only [mul_one] at h
  change HasDerivAt (fun s => viscousCylinderHeat period ν s f)
    ((2*ν) • ((1/2 : ℝ) • realCylinderHeat period (2*ν*t) (jetLaplacian period J))) t at h
  rw [smul_smul, show (2*ν)*(1/2 : ℝ)=ν by ring] at h
  rw [cylinderHeatJet_laplacian]
  exact h

end EulerGaussianCylinderHeat
end
end EulerChunkUnit

section EulerChunkUnit

/-! A bounded actual Laplacian evaluation and the genuine heat generator on finite Sobolev data. -/

noncomputable section

namespace EulerSobolevHeatGenerator

open MeasureTheory EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerCylinderSobolevSpace EulerGaussianCylinderHeat EulerMetricHeatEnergy EulerSobolevHeat
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The actual spatial Laplacian evaluated as a bounded map from Hq to L², q≥2. -/
def laplacianEvaluation (q : ℕ) (hq : 2 ≤ q) : SobolevSpace period q →L[ℝ] LiftL2 period :=
  ∑ i : Fin 4, wordOperator period (⟨⟨2, Nat.lt_succ_of_le hq⟩, fun _ : Fin 2 => i⟩ : SobolevWord q)

/-- The Laplacian evaluation is the sum of the four genuine second derivative coordinates. -/
theorem laplacianEvaluation_apply {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q) :
    laplacianEvaluation period q hq u =
      ∑ i : Fin 4, word period u hq (fun _ : Fin 2 => i) := by
  simp only [laplacianEvaluation, sum_apply]
  rfl

/-- The actual Laplacian is bounded by four times the complete Sobolev norm. -/
theorem laplacianEvaluation_bound {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q) :
    ‖laplacianEvaluation period q hq u‖ ≤ 4 * ‖u‖ := by
  rw [laplacianEvaluation_apply]
  have h := norm_sum_le (Finset.univ : Finset (Fin 4))
    (fun i => word period u hq (fun _ : Fin 2 => i))
  apply h.trans
  calc
    _ ≤ ∑ _i : Fin 4, ‖u‖ := Finset.sum_le_sum fun i _ =>
      word_norm_le period u ⟨⟨2, Nat.lt_succ_of_le hq⟩, fun _ : Fin 2 => i⟩
    _ = _ := by simp

/-- Bounded Laplacian evaluation agrees exactly with the existing genuine strong-jet Laplacian. -/
theorem laplacianEvaluation_eq_jet {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q) :
    laplacianEvaluation period q hq u =
      jetLaplacian period (EulerH6Pressure.SpatialJet.restrict (toJet period u) 2 hq) := by
  rw [laplacianEvaluation_apply, jetLaplacian]
  apply Finset.sum_congr rfl
  intro i _
  rw [EulerPressureJetIdentities.SpatialJet.word_unique
    (EulerH6Pressure.SpatialJet.restrict (toJet period u) 2 hq) (toJet period u) rfl le_rfl hq]
  exact (toJet_word period u hq _).symm

/-- The actual Laplacian evaluation commutes with Gaussian heat. -/
theorem laplacianEvaluation_heat {q : ℕ} (hq : 2 ≤ q) (v : ℝ≥0) (u : SobolevSpace period q) :
    laplacianEvaluation period q hq (heatOperator period q v u) =
      cylinderHeat period v (laplacianEvaluation period q hq u) := by
  rw [laplacianEvaluation_apply, laplacianEvaluation_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

/-- Actual viscous heat on the complete Sobolev space, extended constantly to negative physical time. -/
def heatFlow (q : ℕ) (ν t : ℝ) : SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  heatOperator period q (2 * ν * t).toNNReal

/-- The Sobolev flow has exactly the original genuine L² viscous heat value. -/
@[simp]
theorem heatFlow_value {q : ℕ} (ν t : ℝ) (u : SobolevSpace period q) :
    value period (heatFlow period q ν t u) = viscousCylinderHeat period ν t (value period u) := rfl

/-- Positive-time heat is differentiable in L² with the actual bounded Laplacian evaluation. -/
theorem heatFlow_value_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (u : SobolevSpace period q) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => value period (heatFlow period q ν s u))
      (ν • laplacianEvaluation period q hq (heatFlow period q ν t u)) t := by
  have h := viscousCylinderHeat_equation period (EulerH6Pressure.SpatialJet.restrict (toJet period u) 2 hq) hν ht
  rw [cylinderHeatJet_laplacian, ← laplacianEvaluation_eq_jet period hq u] at h
  change HasDerivAt (fun s => viscousCylinderHeat period ν s (value period u))
    (ν • laplacianEvaluation period q hq (heatOperator period q (2 * ν * t).toNNReal u)) t
  rw [laplacianEvaluation_heat]
  exact h

/-- The actual L² heat orbit has the half-Laplacian derivative on the nonnegative variance half-line. -/
theorem realHeat_value_hasDerivWithinAt {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => realCylinderHeat period s (value period u))
      ((1 / 2 : ℝ) • realCylinderHeat period t (laplacianEvaluation period q hq u)) (Set.Ici 0) t := by
  let J := EulerH6Pressure.SpatialJet.restrict (toJet period u) 2 hq
  by_cases hzero : t = 0
  · subst t
    have h := realCylinderHeat_generator_zero period J
    rw [← laplacianEvaluation_eq_jet period hq u] at h
    simpa only [realCylinderHeat, Real.toNNReal_zero, cylinderHeat_zero] using h
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    have h := (realCylinderHeat_generator_pos period J hp).hasDerivWithinAt (s := Set.Ici 0)
    rw [← laplacianEvaluation_eq_jet period hq u] at h
    exact h

/-- The heat orbit is Lipschitz in nonnegative variance with a bound from the actual Hq norm. -/
theorem heat_value_lipschitz {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q) :
    LipschitzWith (Real.nnabs (2 * ‖u‖)) (fun v : ℝ≥0 => cylinderHeat period v (value period u)) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  have hb : ∀ t ∈ Set.Ici (0 : ℝ),
      ‖(1 / 2 : ℝ) • realCylinderHeat period t (laplacianEvaluation period q hq u)‖ ≤ 2 * ‖u‖ := by
    intro t _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := (cylinderHeat_norm_le period t.toNNReal _).trans (laplacianEvaluation_bound period hq u)
    change (1 / 2 : ℝ) * ‖cylinderHeat period t.toNNReal (laplacianEvaluation period q hq u)‖ ≤ _
    linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => realHeat_value_hasDerivWithinAt period hq u t ht) hb (convex_Ici (0 : ℝ))
    (show (w : ℝ) ∈ Set.Ici 0 from w.property) (show (v : ℝ) ∈ Set.Ici 0 from v.property)
  change dist (cylinderHeat period v (value period u)) (cylinderHeat period w (value period u)) ≤
    (Real.nnabs (2 * ‖u‖) : ℝ) * dist (v : ℝ) (w : ℝ)
  simpa only [realCylinderHeat, Real.toNNReal_coe, dist_eq_norm, Real.coe_nnabs,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg u))] using h

/-- The constantly extended real-variance heat orbit is globally Lipschitz in L². -/
theorem realHeat_value_lipschitz {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period q) :
    LipschitzWith (Real.nnabs (2 * ‖u‖)) (fun t : ℝ => realCylinderHeat period t (value period u)) := by
  simpa only [mul_one, Function.comp_def, realCylinderHeat] using
    (heat_value_lipschitz period hq u).comp Real.lipschitzWith_toNNReal

/-- The actual viscous heat orbit is globally Lipschitz in L², uniformly in time. -/
theorem heatFlow_value_norm_sub_le {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (u : SobolevSpace period q) (s t : ℝ) :
    ‖value period (heatFlow period q ν s u) - value period (heatFlow period q ν t u)‖ ≤
      (4 * ν * ‖u‖) * |s - t| := by
  have h := (realHeat_value_lipschitz period hq u).dist_le_mul (2 * ν * s) (2 * ν * t)
  simp only [dist_eq_norm, Real.coe_nnabs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg u))] at h
  change ‖realCylinderHeat period (2 * ν * s) (value period u) -
    realCylinderHeat period (2 * ν * t) (value period u)‖ ≤ _
  have he : |2 * ν * s - 2 * ν * t| = (2 * ν) * |s - t| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * ν)]
  exact h.trans_eq (by rw [he]; ring)

end EulerSobolevHeatGenerator
end
end EulerChunkUnit

section EulerChunkUnit

/-! Differentiation of the actual heat Duhamel integral in L² from finite Sobolev forcing. -/

noncomputable section

namespace EulerDuhamelDifferentiation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerVolterraConvolution
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The actual Sobolev heat flow is jointly continuous in real time and its initial field. -/
theorem heatFlow_joint_continuous (q : ℕ) (ν : ℝ) :
    Continuous (fun p : ℝ × SobolevSpace period q => heatFlow period q ν p.1 p.2) := by
  have hp : Continuous (fun p : ℝ × SobolevSpace period q => ((2 * ν * p.1).toNNReal, p.2)) :=
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_fst)).prodMk continuous_snd
  exact Continuous.comp
    (g := fun p : ℝ≥0 × SobolevSpace period q => heatOperator period q p.1 p.2)
    (f := fun p : ℝ × SobolevSpace period q => ((2 * ν * p.1).toNNReal, p.2))
    (heatOperator_joint_continuous period q) hp

/-- The chosen real-time extension is exactly the identity at nonpositive times. -/
theorem heatFlow_nonpositive {q : ℕ} (ν : ℝ) (hν : 0 < ν) (t : ℝ) (ht : t ≤ 0)
    (u : SobolevSpace period q) : heatFlow period q ν t u = u := by
  rw [heatFlow, Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht), heatOperator_zero]

/-- At negative times the actual clamped heat orbit has zero L² derivative. -/
theorem heatFlow_value_hasDerivAt_negative {q : ℕ} (ν : ℝ) (hν : 0 < ν)
    (u : SobolevSpace period q) (t : ℝ) (ht : t < 0) :
    HasDerivAt (fun s => value period (heatFlow period q ν s u)) 0 t := by
  apply (hasDerivAt_const t (value period u)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with s hs
  rw [heatFlow_nonpositive period ν hν s hs.le]

/-- The full fixed-interval heat integrand is continuous, with the source path extended by clamping. -/
theorem shiftedHeat_continuous {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    Continuous (fun s : ℝ => heatFlow period q ν (t - s) (extendPath T hT f s)) := by
  have hp : Continuous (fun s : ℝ => (t - s, extendPath T hT f s)) :=
    (continuous_const.sub continuous_id).prodMk (extendPath_continuous T hT f)
  exact Continuous.comp
    (g := fun p : ℝ × SobolevSpace period q => heatFlow period q ν p.1 p.2)
    (f := fun s : ℝ => (t - s, extendPath T hT f s)) (heatFlow_joint_continuous period q ν) hp

/-- The ordinary, actual Sobolev heat Duhamel integral. -/
def duhamel {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) : SobolevSpace period q :=
  ∫ s in (0 : ℝ)..t, heatFlow period q ν (t - s) (extendPath T hT f s)

/-- A fixed-interval heat integral whose L² derivative can be taken under the integral sign. -/
def fullDuhamel {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) : SobolevSpace period q :=
  ∫ s in (0 : ℝ)..T, heatFlow period q ν (t - s) (extendPath T hT f s)

/-- The underlying L² full integral is the genuine Bochner integral of the underlying heat fields. -/
theorem fullDuhamel_value {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    value period (fullDuhamel period ν T hT f t) =
      ∫ s in Ioc 0 T, value period (heatFlow period q ν (t - s) (extendPath T hT f s)) := by
  change (valueOperator period q) (∫ s in (0 : ℝ)..T,
    heatFlow period q ν (t - s) (extendPath T hT f s)) = _
  rw [← (valueOperator period q).intervalIntegral_comp_comm ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable 0 T),
    intervalIntegral.integral_of_le hT]
  rfl

/-- The actual parameter derivative of the full heat integrand away from its measure-zero diagonal. -/
def derivativeIntegrand {q : ℕ} (hq : 2 ≤ q) (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t s : ℝ) : LiftL2 period :=
  (Iic t).indicator (fun s => ν • laplacianEvaluation period q hq
    (heatFlow period q ν (t - s) (extendPath T hT f s))) s

/-- The actual parameter derivative is measurable despite its jump across the time diagonal. -/
theorem derivativeIntegrand_measurable {q : ℕ} (hq : 2 ≤ q) (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    AEStronglyMeasurable (derivativeIntegrand period hq ν T hT f t) (volume.restrict (Ioc 0 T)) := by
  have hc : Continuous (fun s => ν • laplacianEvaluation period q hq
      (heatFlow period q ν (t - s) (extendPath T hT f s))) :=
    ((laplacianEvaluation period q hq).continuous.comp (shiftedHeat_continuous period ν T hT f t)).const_smul ν
  exact hc.aestronglyMeasurable.indicator measurableSet_Iic

/-- The full integrand is uniformly Lipschitz in time in L², using two genuine source derivatives. -/
theorem shiftedHeat_value_lipschitz {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (r : ℝ) :
    LipschitzWith (Real.nnabs (4 * ν * ‖f‖))
      (fun t : ℝ => value period (heatFlow period q ν (t - r) (extendPath T hT f r))) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (by positivity : 0 ≤ 4 * ν * ‖f‖)]
  have h := heatFlow_value_norm_sub_le period hq ν hν (extendPath T hT f r) (s - r) (t - r)
  rw [show (s - r) - (t - r) = s - t by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (extendPath_norm_le T hT f r) (by positivity : 0 ≤ 4 * ν)) (abs_nonneg _))

/-- The actual off-diagonal parameter derivative is the positive-time heat Laplacian and zero before the source time. -/
theorem shiftedHeat_value_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (t s : ℝ) (hst : s ≠ t) :
    HasDerivAt (fun r => value period (heatFlow period q ν (r - s) (extendPath T hT f s)))
      (derivativeIntegrand period hq ν T hT f t s) t := by
  rcases lt_or_gt_of_ne hst with hst | hts
  · have hd := (heatFlow_value_hasDerivAt period hq ν hν (extendPath T hT f s) (t - s) (sub_pos.mpr hst)).scomp t
      ((hasDerivAt_id t).sub_const s)
    simpa only [derivativeIntegrand, indicator, mem_Iic, hst.le, ite_true, one_smul, Function.comp_def, id_eq] using hd
  · have hd := (heatFlow_value_hasDerivAt_negative period ν hν (extendPath T hT f s) (t - s) (sub_neg.mpr hts)).scomp t
      ((hasDerivAt_id t).sub_const s)
    simpa only [derivativeIntegrand, indicator, mem_Iic, not_le.mpr hts, ite_false, smul_zero, Function.comp_def, id_eq] using hd

/-- Differentiation under the actual Bochner integral gives the L² derivative of the fixed-interval heat convolution. -/
theorem fullDuhamel_value_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    HasDerivAt (fun r => value period (fullDuhamel period ν T hT f r))
      (∫ s in Ioc 0 T, derivativeIntegrand period hq ν T hT f t s) t := by
  have hmeas (r : ℝ) : AEStronglyMeasurable
      (fun s => value period (heatFlow period q ν (r - s) (extendPath T hT f s)))
      (volume.restrict (Ioc 0 T)) :=
    ((valueOperator period q).continuous.comp (shiftedHeat_continuous period ν T hT f r)).aestronglyMeasurable
  have hint : Integrable (fun s => value period (heatFlow period q ν (t - s) (extendPath T hT f s)))
      (volume.restrict (Ioc 0 T)) := by
    apply Integrable.of_bound (hmeas t) ‖f‖
    exact Filter.Eventually.of_forall fun s =>
      (value_norm_le period _).trans ((heatOperator_bound period _ _).trans (extendPath_norm_le T hT f s))
  have hdiff : ∀ᵐ s : ℝ ∂volume.restrict (Ioc 0 T),
      HasDerivAt (fun r => value period (heatFlow period q ν (r - s) (extendPath T hT f s)))
        (derivativeIntegrand period hq ν T hT f t s) t := by
    have hne : ∀ᵐ s : ℝ ∂volume.restrict (Ioc 0 T), s ≠ t :=
      compl_mem_ae_iff.mpr (measure_singleton _)
    exact hne.mono fun s hs => shiftedHeat_value_hasDerivAt period hq ν hν T hT f t s hs
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip (s := univ) (bound := fun _ : ℝ => 4 * ν * ‖f‖)
    (μ := volume.restrict (Ioc 0 T)) Filter.univ_mem (Filter.Eventually.of_forall hmeas) hint
    (derivativeIntegrand_measurable period hq ν T hT f t)
    (Filter.Eventually.of_forall fun s => (shiftedHeat_value_lipschitz period hq ν hν T hT f s).lipschitzOnWith)
    (integrable_const _) hdiff).2
  have he : (fun r => value period (fullDuhamel period ν T hT f r)) =
      fun r => ∫ s in Ioc 0 T, value period (heatFlow period q ν (r - s) (extendPath T hT f s)) := by
    funext r
    exact fullDuhamel_value period ν T hT f r
  rw [he]
  exact h

end EulerDuhamelDifferentiation
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual heat Duhamel integral satisfies the inhomogeneous equation in L². -/

noncomputable section

namespace EulerDuhamelDifferentiation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The causal Duhamel integral is the full clamped heat integral minus the unevolved source tail. -/
theorem duhamel_eq_full_sub_tail {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    duhamel period ν T hT f t = fullDuhamel period ν T hT f t - ∫ s in t..T, extendPath T hT f s := by
  have hc := shiftedHeat_continuous period ν T hT f t
  have htail : (∫ s in t..T, heatFlow period q ν (t - s) (extendPath T hT f s)) =
      ∫ s in t..T, extendPath T hT f s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with s hs
    rw [uIoc_of_le ht.2] at hs
    exact heatFlow_nonpositive period ν hν (t - s) (sub_nonpos.mpr hs.1.le) _
  have h := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 t) (hc.intervalIntegrable (μ := volume) t T)
  rw [htail] at h
  exact eq_sub_iff_add_eq.mpr h

/-- The source tail has its genuine L² derivative by the fundamental theorem of calculus. -/
theorem source_tail_value_hasDerivAt {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    HasDerivAt (fun r => value period (∫ s in r..T, extendPath T hT f s))
      (-value period (extendPath T hT f t)) t := by
  have hc := (valueOperator period q).continuous.comp (extendPath_continuous T hT f)
  have hd := (hc.integral_hasStrictDerivAt T t).hasDerivAt.fun_neg
  have he : (fun r => value period (∫ s in r..T, extendPath T hT f s)) =
      fun r => -(∫ s in T..r, value period (extendPath T hT f s)) := by
    funext r
    change (valueOperator period q) (∫ s in r..T, extendPath T hT f s) = _
    rw [← (valueOperator period q).intervalIntegral_comp_comm ((extendPath_continuous T hT f).intervalIntegrable r T),
      intervalIntegral.integral_symm]
    rfl
  rw [he]
  exact hd

/-- The differentiated full convolution is the actual Laplacian of the causal Duhamel integral. -/
theorem derivativeIntegral_eq_laplacian {q : ℕ} (hq : 2 ≤ q) (ν T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    (∫ s in Ioc 0 T, derivativeIntegrand period hq ν T hT f t s) =
      ν • laplacianEvaluation period q hq (duhamel period ν T hT f t) := by
  rw [← intervalIntegral.integral_of_le hT]
  change (∫ s in (0 : ℝ)..T, (Iic t).indicator
    (fun s => ν • laplacianEvaluation period q hq (heatFlow period q ν (t - s) (extendPath T hT f s))) s) = _
  calc
    _ = ∫ s in (0 : ℝ)..t, ν • laplacianEvaluation period q hq
        (heatFlow period q ν (t - s) (extendPath T hT f s)) :=
      intervalIntegral.integral_indicator ht
    _ = _ := (ν • laplacianEvaluation period q hq).intervalIntegral_comp_comm
      ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable 0 t)

/-- The actual Sobolev Duhamel integral is differentiable in L² and solves w′=νΔw+f. -/
theorem duhamel_value_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (duhamel period ν T hT f r))
      (ν • laplacianEvaluation period q hq (duhamel period ν T hT f t) +
        value period (extendPath T hT f t)) t := by
  have hfull := fullDuhamel_value_hasDerivAt period hq ν hν T hT f t
  rw [derivativeIntegral_eq_laplacian period hq ν T hT f t ⟨ht.1.le, ht.2.le⟩] at hfull
  have htail := source_tail_value_hasDerivAt period T hT f t
  have hd := hfull.fun_sub htail
  simp only [sub_neg_eq_add] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  rw [duhamel_eq_full_sub_tail period ν hν T hT f r ⟨hr.1.le, hr.2.le⟩]
  rfl

/-- The genuine free heat plus Duhamel candidate satisfies the actual inhomogeneous L² PDE. -/
theorem inhomogeneous_heat_value_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u₀ : SobolevSpace period q) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (heatFlow period q ν r u₀ + duhamel period ν T hT f r))
      (ν • laplacianEvaluation period q hq (heatFlow period q ν t u₀ + duhamel period ν T hT f t) +
        value period (extendPath T hT f t)) t := by
  have hh := heatFlow_value_hasDerivAt period hq ν hν u₀ t ht.1
  have hd := duhamel_value_hasDerivAt period hq ν hν T hT f t ht
  have h := hh.fun_add hd
  change HasDerivAt (fun r => value period (heatFlow period q ν r u₀) + value period (duhamel period ν T hT f r)) _ t
  simpa only [map_add, smul_add, add_assoc] using h

end EulerDuhamelDifferentiation
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed gained-derivative heat fixed point satisfies the actual differential PDE in L². -/

noncomputable section

namespace EulerMildEquationBridge

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerVolterraConvolution EulerDuhamelDifferentiation
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Ordinary Sobolev heat commutes with forgetting the highest derivative level. -/
theorem truncate_heatOperator {q : ℕ} (v : ℝ≥0) (u : SobolevSpace period (q + 1)) :
    truncateOperator period q (heatOperator period (q + 1) v u) =
      heatOperator period q v (truncateOperator period q u) := by
  apply value_injective period
  simp only [value_truncateOperator, heatOperator_value]

/-- The actual Laplacian agrees under Sobolev truncation whenever both sides have two derivatives. -/
theorem laplacian_truncate {q : ℕ} (hq : 2 ≤ q) (u : SobolevSpace period (q + 1)) :
    laplacianEvaluation period q hq (truncateOperator period q u) =
      laplacianEvaluation period (q + 1) (Nat.le_trans hq (Nat.le_succ q)) u := by
  rw [laplacianEvaluation_apply, laplacianEvaluation_apply]
  rfl

/-- Forgetting the gained derivative of the genuine positive-time heat kernel gives the ordinary heat flow. -/
theorem truncate_heatKernel {q : ℕ} (ν : ℝ) (hν : 0 < ν) (r : ℝ) (hr : 0 < r)
    (u : SobolevSpace period q) :
    truncateOperator period q (heatKernel period q ν hν r u) = heatFlow period q ν r u := by
  rw [heatKernel, dif_pos hr]
  let v : ℝ≥0 := ⟨2 * ν * r, by positivity⟩
  have hv : 0 < v := by change (0 : ℝ) < 2 * ν * r; positivity
  have he : v = (2 * ν * r).toNNReal := by
    apply Subtype.ext
    simp only [Real.toNNReal_of_nonneg (by positivity : 0 ≤ 2 * ν * r)]
    rfl
  exact (truncate_heatGain period v hv u).trans (congrArg (fun v => heatOperator period q v u) he)

/-- The genuine singular gained-derivative convolution becomes the ordinary Duhamel integral after truncation. -/
theorem truncate_heatConvolution {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : Icc (0 : ℝ) T) :
    truncateOperator period q
      (convolution T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
        (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
        (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
        (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t) =
      duhamel period ν T hT f t.val := by
  let L := truncateOperator period q
  change L (∫ r in Ioc 0 T, causalIntegrand T hT (heatKernel period q ν hν) f t r) = _
  rw [← L.integral_comp_comm (causalIntegrand_integrable T hT (heatKernel period q ν hν)
    (parabolicKernelBound ν) (heatKernel_joint_continuous period q ν hν)
    (parabolicKernelBound_integrable ν T hT) (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
    (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t)]
  have he : (∫ r in Ioc 0 T, L (causalIntegrand T hT (heatKernel period q ν hν) f t r)) =
      ∫ r in Ioc 0 T, (Iic t.val).indicator (fun r => heatFlow period q ν r (extendPath T hT f (t.val - r))) r := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr
    by_cases hrt : r ≤ t.val
    · simp only [causalIntegrand, indicator, mem_Iic, hrt, ite_true]
      exact truncate_heatKernel period ν hν r hr.1 _
    · simp only [causalIntegrand, indicator, mem_Iic, hrt, ite_false, map_zero]
  rw [he, ← intervalIntegral.integral_of_le hT]
  calc
    _ = ∫ r in (0 : ℝ)..t.val, heatFlow period q ν r (extendPath T hT f (t.val - r)) :=
      intervalIntegral.integral_indicator t.property
    _ = duhamel period ν T hT f t.val := by
      have hs := intervalIntegral.integral_comp_sub_left
        (fun s => heatFlow period q ν (t.val - s) (extendPath T hT f s)) t.val (a := 0) (b := t.val)
      simpa only [sub_sub_cancel, sub_self, sub_zero, duhamel] using hs

/-- A continuous Sobolev path satisfying the actual ordinary Duhamel formula solves the inhomogeneous L² equation. -/
theorem ordinary_mild_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (u₀ : SobolevSpace period q)
    (f u : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (hsol : ∀ t : Icc (0 : ℝ) T, u t = heatFlow period q ν t.val u₀ + duhamel period ν T hT f t.val)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT u r))
      (ν • laplacianEvaluation period q hq (u ⟨t, ht.1.le, ht.2.le⟩) +
        value period (f ⟨t, ht.1.le, ht.2.le⟩)) t := by
  have hd := inhomogeneous_heat_value_hasDerivAt period hq ν hν T hT f u₀ t ht
  rw [← hsol ⟨t, ht.1.le, ht.2.le⟩] at hd
  have hf : extendPath T hT f t = f ⟨t, ht.1.le, ht.2.le⟩ := by
    exact congrArg f (projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩)
  rw [hf] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  have he : extendPath T hT u r = u ⟨r, hr.1.le, hr.2.le⟩ :=
    congrArg u (projIcc_of_mem hT ⟨hr.1.le, hr.2.le⟩)
  rw [he, hsol]

/-- Every actual gained-derivative viscous mild solution satisfies u′=νΔu+F(t,u) in L² at interior times. -/
theorem viscous_mild_hasDerivAt {q : ℕ} (hq : 2 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (T : ℝ) (hT : 0 ≤ T) (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) => F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT u r))
      (ν • laplacianEvaluation period (q + 1) (Nat.le_trans hq (Nat.le_succ q))
          (u ⟨t, ht.1.le, ht.2.le⟩) + value period (F ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩))) t := by
  let f := pathNonlinearity T F hF u
  let v : C(Icc (0 : ℝ) T, SobolevSpace period q) :=
    ⟨fun s => truncateOperator period q (u s), (truncateOperator period q).continuous.comp u.continuous⟩
  have hv : ∀ s : Icc (0 : ℝ) T, v s =
      heatFlow period q ν s.val (truncateOperator period q u₀) + duhamel period ν T hT f s.val := by
    intro s
    have hc := truncate_heatConvolution period ν hν T hT f s
    rw [convolution_eq_interval T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
      (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
      (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
      (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f s] at hc
    change truncateOperator period q (u s) = _
    rw [hsol s, map_add, truncate_heatOperator]
    change heatFlow period q ν s.val (truncateOperator period q u₀) +
      truncateOperator period q (∫ r in (0 : ℝ)..s.val,
        heatKernel period q ν hν r (extendPath T hT f (s.val - r))) = _
    rw [hc]
  have hd := ordinary_mild_hasDerivAt period hq ν hν T hT (truncateOperator period q u₀) f v hv t ht
  change HasDerivAt (fun r => value period (truncateOperator period q (extendPath T hT u r)))
    (ν • laplacianEvaluation period q hq (truncateOperator period q (u ⟨t, ht.1.le, ht.2.le⟩)) +
      value period (F ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩))) t at hd
  simpa only [value_truncateOperator, laplacian_truncate] using hd

end EulerMildEquationBridge
end
end EulerChunkUnit

section EulerChunkUnit

/-! The constructed local viscous Euler correction satisfies the actual differential equation and pressure constraint. -/

noncomputable section

namespace EulerCorrectionOperators

open MeasureTheory InnerProductSpace Set EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevTransport
  EulerSobolevCoefficientPressure EulerQuadraticSource EulerMildEquationBridge
  EulerSobolevHeatGenerator EulerDuhamelDifferentiation EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance equationSobolevGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance equationSobolevSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual non-pressure residual and nonlinear increment in equation (17). -/
def CorrectionData.rawSource {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (e : SobolevSpace period (q+1)) : SobolevSpace period q :=
  (D.coefficients period hq).forcing t + (D.coefficients period hq).linear t e +
    (D.coefficients period hq).quadratic t e e

/-- The correction pressure is the actual unique coercive gradient solution with the sign of equation (17). -/
def CorrectionData.pressure {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (e : SobolevSpace period (q+1)) : SobolevSpace period q :=
  -(pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos
    (D.metric_pos t) (D.rawSource period hq t e))

/-- The actual pressure belongs to the closed lifted gradient space. -/
theorem CorrectionData.pressure_mem_gradient {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (e : SobolevSpace period (q+1)) :
    value period (D.pressure period hq t e) ∈ gradientSpace period D.κ D.direction := by
  change -value period (pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity
    D.coercivity_pos (D.metric_pos t) _) ∈ _
  exact (gradientSpace period D.κ D.direction).neg_mem
    (pressureSobolev_mem_gradient period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t) _)

/-- The projected source equals the literal non-pressure source plus the actual coefficient-weighted pressure. -/
theorem CorrectionData.source_value {q : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period q T) (hq : 6 ≤ q) (t : T) (e : SobolevSpace period (q+1)) :
    value period ((D.coefficients period hq).apply t e) =
      -value period (D.rawSource period hq t e) -
        (D.metric.coefficient t).operator (value period (D.pressure period hq t e)) := by
  change -value period (projectedSourceOperator period (D.metric.jet t) D.κ D.direction D.coercivity
    D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e)) = _
  rw [projectedSourceOperator_value]
  change -(value period (D.rawSource period hq t e) -
    (D.metric.coefficient t).operator ((D.metric.coefficient t).pressure D.κ D.direction D.coercivity D.coercivity_pos
      (D.metric_pos t) (value period (D.rawSource period hq t e)))) =
    -value period (D.rawSource period hq t e) - (D.metric.coefficient t).operator
      (-value period (pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity
        D.coercivity_pos (D.metric_pos t) (D.rawSource period hq t e)))
  rw [map_neg, pressureSobolevOperator_value]
  abel

/-- The constructed actual local Euler correction has zero initial error, zero lifted divergence, and satisfies equation (17) in L² at every interior time. -/
theorem exists_local_euler_correction_PDE {q : ℕ} (hq : 6 ≤ q) (ν : ℝ) (hν : 0 < ν)
    (S : ℝ) (hS : 0 < S) (D : CorrectionData period q (Icc (0 : ℝ) S)) :
    ∃ (T : ℝ) (hT : 0 < T) (hTS : T ≤ S),
      ∃ e : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)),
        ‖e‖ ≤ 1 ∧ e ⟨0, le_rfl, hT.le⟩ = 0 ∧
        (∀ t, value period (e t) ∈ divergenceFreeSpace period D.κ D.direction) ∧
        ∀ t (ht : t ∈ Ioo 0 T),
          HasDerivAt (fun r => value period (extendPath T hT.le e r))
            (ν • laplacianEvaluation period (q+1) (by omega) (e ⟨t,ht.1.le,ht.2.le⟩) -
              value period (D.rawSource period hq (timeInclusion hTS ⟨t,ht.1.le,ht.2.le⟩) (e ⟨t,ht.1.le,ht.2.le⟩)) -
              (D.metric.coefficient (timeInclusion hTS ⟨t,ht.1.le,ht.2.le⟩)).operator
                (value period (D.pressure period hq (timeInclusion hTS ⟨t,ht.1.le,ht.2.le⟩) (e ⟨t,ht.1.le,ht.2.le⟩)))) t := by
  obtain ⟨T, hT, hTS, e, he, hi, hd, hsol⟩ := exists_local_euler_correction period hq ν hν S hS D
  refine ⟨T, hT, hTS, e, he, hi, hd, ?_⟩
  let F := ((D.coefficients period hq).comp (timeInclusion hTS)).apply
  have hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q+1) => F p.1 p.2) :=
    ((D.coefficients period hq).comp (timeInclusion hTS)).continuous
  intro t ht
  have hp := viscous_mild_hasDerivAt period (by omega : 2 ≤ q) ν hν T hT.le 0 F hF e hsol t ht
  change HasDerivAt _ (ν • laplacianEvaluation period (q+1) _ (e ⟨t,ht.1.le,ht.2.le⟩) +
    value period ((D.coefficients period hq).apply (timeInclusion hTS ⟨t,ht.1.le,ht.2.le⟩) (e ⟨t,ht.1.le,ht.2.le⟩))) t at hp
  rw [D.source_value period hq] at hp
  convert hp using 1
  abel

end EulerCorrectionOperators
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact transport/order-zero splitting of the constructed correction source and its actual pressure. -/

noncomputable section

namespace EulerGevreyOrderZero

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevL2Product EulerH6Nonlinear EulerH6Pressure EulerJetProductBounds
  EulerPacketWeights EulerSobolevGevreyOperators EulerSobolevCoefficientPressure EulerVectorCylinder
  EulerCorrectionOperators EulerSobolevTransport
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance splitGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance splitSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance
local instance splitBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period (q+1) →L[ℝ] SobolevSpace period (q+1) →L[ℝ] SobolevSpace period q) := inferInstance

/-- The fixed-level algebraic expression is exactly the algebraic term used in the mild solver. -/
theorem algebraicAt_eq {s : ℕ} (hs : 6 ≤ s)
    (C : Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (u v : SobolevSpace period (s+1)) :
    algebraicAt period hs C (truncateOperator period s u) (truncateOperator period s v) =
      algebraicBilinear period hs C u v := by
  rw [algebraicBilinear_apply]
  rfl

/-- The order-zero background transport is exactly e·D z_a in the mild solver. -/
theorem backgroundDrift_eq {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u background : SobolevSpace period (s+1)) :
    backgroundDrift period hs L hL background (truncateOperator period s u) =
      transportBilinear period hs L hL u background := by
  rw [transportBilinear_apply]
  rfl

/-- Exact splitting of the actual nonlinear increment into top transport plus the order-zero source. -/
theorem correction_split_identity {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (C : Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s)
    (background e : SobolevSpace period (s+1)) (r : SobolevSpace period s) :
    r + linearize (eulerBilinear period hs L hL C) (C0.comp (truncateOperator period s)) background e +
      eulerBilinear period hs L hL C e e =
      transportBilinear period hs L hL (background+e) e +
        orderZeroSource period hs L hL C0 C background r (truncateOperator period s e) := by
  have hzero : orderZeroSource period hs L hL C0 C background r (truncateOperator period s e) =
      r + transportBilinear period hs L hL e background + C0 (truncateOperator period s e) +
        algebraicBilinear period hs C background e + algebraicBilinear period hs C e background +
          algebraicBilinear period hs C e e := by
    simp only [orderZeroSource, backgroundDrift, algebraicAt, transportBilinear_apply,
      algebraicBilinear_apply, coordinateProduct_apply]
  have halg : r + linearize (eulerBilinear period hs L hL C) (C0.comp (truncateOperator period s)) background e +
      eulerBilinear period hs L hL C e e =
      transportBilinear period hs L hL (background+e) e +
        (r + transportBilinear period hs L hL e background + C0 (truncateOperator period s e) +
          algebraicBilinear period hs C background e + algebraicBilinear period hs C e background +
            algebraicBilinear period hs C e e) := by
    simp only [linearize_apply, eulerBilinear, add_apply, map_add, ContinuousLinearMap.comp_apply]
    abel
  exact halg.trans (congrArg (fun a => transportBilinear period hs L hL (background+e) e + a) hzero.symm)

/-- Actual finite weighted Sobolev norms are invariant under sign. -/
theorem weightedNorm_neg {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (u : SobolevSpace period s) :
    weightedNorm period q N ρ (-u) = weightedNorm period q N ρ u := by
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  unfold blockNorm
  apply Finset.sum_congr rfl
  intro r hr
  rw [levelNorm_eq_words, levelNorm_eq_words]
  apply Finset.sum_congr rfl
  intro w _
  have hnr : n+r ≤ s := by have := Finset.mem_range.mp hn; have := Finset.mem_range.mp hr; omega
  rw [toJet_word period (-u) hnr, toJet_word period u hnr]
  change ‖-u.val ⟨⟨n+r, by omega⟩,w⟩‖ = ‖u.val ⟨⟨n+r, by omega⟩,w⟩‖
  exact norm_neg _

/-- The actual order-zero pressure bound follows from the genuine projected inverse and the derived nonlinear estimate. -/
theorem orderZeroPressure_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (G : SmoothCoefficient period) (KG : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s G)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪G.coefficient x v,v⟫_ℝ)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict KG 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period KG 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (C0 : SmoothCoefficient period) (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s C0)
    (C : Fin 3 → SmoothCoefficient period)
    (K : ∀ i, EulerSpatialSobolevInverse.CoefficientJet period standardDirection s (C i))
    (background : SobolevSpace period (s+1)) (r e : SobolevSpace period s) :
    weightedNorm period 6 N ρ (-(pressureSobolevOperator period KG κ m c hc hpos
      (orderZeroSource period hs L hL (coefficientSobolevOperator period K0)
        (fun i => coefficientSobolevOperator period (K i)) background r e))) ≤
      2*M*(weightedNorm period 6 N ρ r +
      (productConstant period 3 * (∑ i : Fin 4, weightedNorm period 6 N ρ (derivativeOperator period s i background)) +
        weightedCoefficient period K0 6 N ρ +
        2 * (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) * productConstant period 3 *
          weightedNorm period 6 N ρ (truncateOperator period s background)) * weightedNorm period 6 N ρ e +
      (∑ i : Fin 3, weightedCoefficient period (K i) 6 N ρ) * productConstant period 3 * (weightedNorm period 6 N ρ e)^2) := by
  rw [weightedNorm_neg period 6 N hN]
  exact (weightedNorm_pressure period KG κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff _).trans
    (mul_le_mul_of_nonneg_left (orderZeroSource_bound period hs N hN ρ hρ L hL C0 K0 C K background r e)
      (by linarith : 0 ≤ 2*M))

/-- The solver's actual raw source has exactly the transport/order-zero decomposition used by the energy estimate. -/
theorem correctionData_rawSource_split {s : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period s T) (hs : 6 ≤ s) (t : T) (e : SobolevSpace period (s+1)) :
    D.rawSource period hs t e =
      transportBilinear period hs (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) (D.approximation t+e) e +
      orderZeroSource period hs (velocityComponents D.κ D.direction)
        (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
        (coefficientSobolevOperator period (D.linear.jet t))
        (fun i => coefficientSobolevOperator period ((D.quadratic i).jet t))
        (D.approximation t) (D.residual t) (truncateOperator period s e) :=
  correction_split_identity period hs _ _ _ _ _ _ _

/-- The actual signed correction pressure is the sum of its order-zero and transport pressure solves. -/
theorem correctionData_pressure_split {s : ℕ} {T : Type*} [TopologicalSpace T]
    (D : CorrectionData period s T) (hs : 6 ≤ s) (t : T) (e : SobolevSpace period (s+1)) :
    D.pressure period hs t e =
      -(pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t)
        (transportBilinear period hs (velocityComponents D.κ D.direction)
          (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound) (D.approximation t+e) e)) +
      -(pressureSobolevOperator period (D.metric.jet t) D.κ D.direction D.coercivity D.coercivity_pos (D.metric_pos t)
        (orderZeroSource period hs (velocityComponents D.κ D.direction)
          (velocityComponents_norm D.κ D.direction D.scale_bound D.direction_bound)
          (coefficientSobolevOperator period (D.linear.jet t))
          (fun i => coefficientSobolevOperator period ((D.quadratic i).jet t))
          (D.approximation t) (D.residual t) (truncateOperator period s e))) := by
  unfold CorrectionData.pressure
  simp only [correctionData_rawSource_split period D hs t e, map_add, neg_add]

end EulerGevreyOrderZero
end
end EulerChunkUnit


