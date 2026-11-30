-- Prove2me | Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:25:14.582312+00:00
-- url     : https://prove2.me/theorems/21c4d4c3-45d0-534b-b450-7bcefdf555ac
-- title:
--   MCoord Ideal Le Of Homog
-- statement:
--   Definitions and structural lemmas for MCoord Ideal Le Of Homog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MCoordIdealLeOfHomog.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_4c.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_C_zero_b41b49555e2b
import Theorems.hex_c4.hex_10.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_add_95ee52bfb1b9
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_8a.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_one_0a1e8350c35d
import Theorems.hex_d5.hex_86.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_sub_d1cc7c10540b
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.Xgp.W
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
def IsPt (y : (Σ k, ι k) → Φ) (z : (Σ k, ι k) → L) : Prop :=
  (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) ∧ ∀ f ∈ mCoordIdeal y, aeval z f = 0
def HasVal (y : (Σ k, ι k) → Φ) (z : (Σ k, ι k) → L) (s : Φ) (v : L) : Prop :=
  ∃ (d : K → ℕ) (g h : MRing ι), IsMultiHomog g d ∧ IsMultiHomog h d ∧ aeval z h ≠ 0 ∧
    aeval y g = s * aeval y h ∧ aeval z g = v * aeval z h
def penCo (y : (Σ k, ι k) → Φ) (k₀ : K) (A B : ι k₀ → Φ) (t : RatFunc Φ) :
    (Σ o : Option K, ι (o.getD k₀)) → RatFunc Φ
  | ⟨some k, m⟩ => algebraMap Φ (RatFunc Φ) (y ⟨k, m⟩)
  | ⟨none, m⟩ => algebraMap Φ (RatFunc Φ) (A m) + t * algebraMap Φ (RatFunc Φ) (B m)
structure PenFrame (y : (Σ k, ι k) → Φ) (k₀ : K) (B : ι k₀ → Φ) (cf : Φ) (e : K → ℤ)
    (z : (Σ k, ι k) → L) (c : ∀ k, ι k) where
  p : ι k₀ → Φ
  r : ι k₀ → Φ
  α : ι k₀ → Φ
  β : ι k₀ → Φ
  pv : ι k₀ → L
  rv : ι k₀ → L
  αv : ι k₀ → L
  βv : ι k₀ → L
  ε : Φ
  γ : Φ
  δ : Φ
  sv : L
  hp : ∀ m, HasVal y z (p m) (pv m)
  hr : ∀ m, HasVal y z (r m) (rv m)
  hα : ∀ m, HasVal y z (α m) (αv m)
  hβ : ∀ m, HasVal y z (β m) (βv m)
  ε_ne : ε ≠ 0
  γ_ne : γ ≠ 0
  p_eq : ∀ m, p m = ε * y ⟨k₀, m⟩
  r_eq : ∀ m, r m = γ * B m + δ * y ⟨k₀, m⟩
  αp : ∑ m, α m * p m = 1
  αr : ∑ m, α m * r m = 0
  βp : ∑ m, β m * p m = 0
  βr : ∑ m, β m * r m = 1
  hs : HasVal y z (cf * ε * γ / chartMono y c e) sv
  sv_ne : sv ≠ 0
theorem aeval_eq_zero_of_mem {y : (Σ k, ι k) → Φ} {f : MRing ι} (hf : f ∈ mCoordIdeal y) : aeval y f = 0 := by
  have h0 : mConeMap y f = 0 := hf
  have e : (eval fun _ : K => (1 : Φ)).comp (mConeMap y).toRingHom = (aeval y : MRing ι →ₐ[ℤ] Φ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun p => by simp [mConeMap]
  have := RingHom.congr_fun e f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, map_zero] at this
  exact this.symm
theorem mem_iff_of_homog {y : (Σ k, ι k) → Φ} {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d) :
    f ∈ mCoordIdeal y ↔ aeval y f = 0 :=
  ⟨aeval_eq_zero_of_mem, mem_mCoordIdeal_of_aeval_eq_zero y hf⟩
variable {y : (Σ k, ι k) → Φ} {z : (Σ k, ι k) → L}
theorem HasVal.unique (hz : IsPt y z) {s : Φ} {v w : L} (hv : HasVal y z s v) (hw : HasVal y z s w) : v = w := by
  obtain ⟨d, g, h, hg, hh, h0, e, ev⟩ := hv
  obtain ⟨d', g', h', hg', hh', h0', e', ev'⟩ := hw
  have hsub : IsMultiHomog (g * h' - g' * h) (d + d') := by
    refine isMultiHomog_sub (isMultiHomog_mul hg hh') ?_
    rw [add_comm]
    exact isMultiHomog_mul hg' hh
  have h1 := hz.2 _ ((mem_iff_of_homog hsub).2 (by rw [map_sub, map_mul, map_mul, e, e']; ring))
  rw [map_sub, map_mul, map_mul, ev, ev'] at h1
  have h2 : (v - w) * (aeval z h * aeval z h') = 0 := by linear_combination h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (mul_ne_zero h0 h0'))
theorem HasVal.mul {s t : Φ} {v w : L} (hv : HasVal y z s v) (hw : HasVal y z t w) : HasVal y z (s * t) (v * w) := by
  obtain ⟨d, g, h, hg, hh, h0, e, ev⟩ := hv
  obtain ⟨d', g', h', hg', hh', h0', e', ev'⟩ := hw
  refine ⟨d + d', g * g', h * h', isMultiHomog_mul hg hg', isMultiHomog_mul hh hh', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero h0 h0'
  · rw [map_mul, map_mul, e, e']; ring
  · rw [map_mul, map_mul, ev, ev']; ring
theorem HasVal.add {s t : Φ} {v w : L} (hv : HasVal y z s v) (hw : HasVal y z t w) : HasVal y z (s + t) (v + w) := by
  obtain ⟨d, g, h, hg, hh, h0, e, ev⟩ := hv
  obtain ⟨d', g', h', hg', hh', h0', e', ev'⟩ := hw
  refine ⟨d + d', g * h' + g' * h, h * h', isMultiHomog_add (isMultiHomog_mul hg hh') ?_, isMultiHomog_mul hh hh',
    ?_, ?_, ?_⟩
  · rw [add_comm]; exact isMultiHomog_mul hg' hh
  · rw [map_mul]; exact mul_ne_zero h0 h0'
  · rw [map_add, map_mul, map_mul, map_mul, e, e']; ring
  · rw [map_add, map_mul, map_mul, map_mul, ev, ev']; ring
theorem hasVal_intCast (n : ℤ) : HasVal y z (n : Φ) (n : L) :=
  ⟨0, C n, 1, isMultiHomog_C_zero n, isMultiHomog_one, by simp, by simp, by simp⟩
theorem hasVal_zero : HasVal y z 0 0 := by simpa using hasVal_intCast (y := y) (z := z) 0
theorem hasVal_one : HasVal y z 1 1 := by simpa using hasVal_intCast (y := y) (z := z) 1
theorem HasVal.neg {s : Φ} {v : L} (hv : HasVal y z s v) : HasVal y z (-s) (-v) := by
  simpa using (hasVal_intCast (y := y) (z := z) (-1)).mul hv
def regO (y : (Σ k, ι k) → Φ) (z : (Σ k, ι k) → L) : Subring Φ where
  carrier := {s | ∃ v, HasVal y z s v}
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  one_mem' := ⟨_, hasVal_one⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  zero_mem' := ⟨_, hasVal_zero⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩
def valO (hz : IsPt y z) : regO y z →+* L where
  toFun s := s.2.choose
  map_one' := (Exists.choose_spec (1 : regO y z).2).unique hz hasVal_one
  map_mul' s t := (Exists.choose_spec (s * t).2).unique hz (s.2.choose_spec.mul t.2.choose_spec)
  map_zero' := (Exists.choose_spec (0 : regO y z).2).unique hz hasVal_zero
  map_add' s t := (Exists.choose_spec (s + t).2).unique hz (s.2.choose_spec.add t.2.choose_spec)
section Flag
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
def colsB (N j : ℕ) (a ca cb : Fin N) : Finset (Fin N) := insert cb ((stepCols N j a).erase ca)
def vecB (τ : Ψ) (a : Fin N) (k₀ : K) (ca cb : Fin N) (m : ι k₀) : Φ :=
  ∑ I, algebraMap M.Ω Φ (M.coef ⟨k₀, m⟩ I) * minorIJ (M.g τ) I (colsB N j a ca cb)
def cFac (τ : Ψ) (a : Fin N) : Φ :=
  ∏ p, (if IsProperStep N j p.2 then 1 else algebraMap M.Ω Φ (M.lam p) * (if (p.2 : ℕ) + 1 = j then
    (if (a : ℕ) < j then minorIJ (M.g p.1) (wIdx N j) (wIdx N j) else 1) else
      minorIJ (M.g p.1) (omIdx N j) (omIdx N j))) ^ xiCoef τ a p
def eDeg (τ : Ψ) (a : Fin N) (k₀ : K) (k : K) : ℤ :=
  -(∑ p, xiCoef τ a p * M.dy p k) - if k = k₀ then 2 else 0
end Flag
end PositivityTheory.Xgp.W


