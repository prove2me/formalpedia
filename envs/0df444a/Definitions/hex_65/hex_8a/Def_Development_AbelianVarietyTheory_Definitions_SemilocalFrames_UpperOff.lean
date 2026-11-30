-- Prove2me | Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:57:46.01417+00:00
-- url     : https://prove2.me/theorems/658a07b6-61c1-4e46-a49c-f37b47600cb1
-- title:
--   Upper Off
-- statement:
--   Definitions and structural lemmas for Upper Off, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/UpperOff.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp
abbrev UT (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
def upper {r : ℕ} (x : UT r → ℂ) : Matrix (Fin r) (Fin r) ℂ := fun a b =>
  if h : a < b then x ⟨(a, b), h⟩ else if a = b then 1 else 0
abbrev UTin {r : ℕ} (β : Fin r → ℕ) := {p : UT r // β p.1.1 = β p.1.2}
abbrev UToff {r : ℕ} (β : Fin r → ℕ) := {p : UT r // β p.1.1 ≠ β p.1.2}
def upperIn {r : ℕ} (β : Fin r → ℕ) (x : UTin β → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  upper fun p => if h : β p.1.1 = β p.1.2 then x ⟨p, h⟩ else 0
def upperOff {r : ℕ} (β : Fin r → ℕ) (x : UToff β → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  upper fun p => if h : β p.1.1 ≠ β p.1.2 then x ⟨p, h⟩ else 0
def skewM {r : ℕ} (s : UT r → ℂ) (t : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ := fun a b =>
  if h : a < b then s ⟨(a, b), h⟩ else if h' : b < a then -star (s ⟨(b, a), h'⟩) else (t a : ℂ) * Complex.I
def uEmb (k r : ℕ) (u : Matrix (Fin r) (Fin r) ℂ) : Mat k r := fun i j =>
  if h : i.val < r ∧ j.val < r then u ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
  else if h' : r + k < i.val ∧ r + k < j.val then
    star (u⁻¹ ⟨2 * r + k - j.val, by omega⟩ ⟨2 * r + k - i.val, by omega⟩)
  else if i = j then 1 else 0
def pEl (k r : ℕ) (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) : Mat k r := fun i j =>
  if i = j then 1
  else if h : i.val < r ∧ r ≤ j.val ∧ j.val ≤ r + k then
    -herm (Hb k) (bvec ⟨j.val - r, by omega⟩) (B ⟨i.val, h.1⟩)
  else if h' : r ≤ i.val ∧ i.val ≤ r + k ∧ r + k < j.val then
    B ⟨2 * r + k - j.val, by omega⟩ ⟨i.val - r, by omega⟩
  else if h'' : i.val < r ∧ r + k < j.val then
    S ⟨i.val, h''.1⟩ ⟨2 * r + k - j.val, by omega⟩ -
      herm (Hb k) (B ⟨2 * r + k - j.val, by omega⟩) (B ⟨i.val, h''.1⟩) / 2
  else 0
abbrev PPar (k r : ℕ) := (Fin r → Fin (k + 1) → ℂ) × (UT r → ℂ) × (Fin r → ℝ)
def pOf (k r : ℕ) (q : PPar k r) : Mat k r := pEl k r q.1 (skewM q.2.1 q.2.2)
def lebN (k r : ℕ) : Measure (Mt k r) :=
  (volume : Measure ((UT r → ℂ) × PPar k r)).map fun q => Matrix.of.symm (uEmb k r (upper q.1) * pOf k r q.2)
def mEmb (k r : ℕ) (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Mat k r := fun i j =>
  if h : (r ≤ i.val ∧ i.val ≤ r + k) ∧ (r ≤ j.val ∧ j.val ≤ r + k) then m ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩
  else if i = j then 1 else 0
def Xsp (k r : ℕ) : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) :=
  Submodule.span ℂ (Set.range fun a : Fin r => bvec (eI k r a))
def Xst (k r : ℕ) : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) :=
  Submodule.span ℂ (Set.range fun a : Fin r => bvec (esI k r a))
def Hcom (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r) : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) where
  carrier := {w | ∀ a : Fin (r + 1), herm (Hpk k r) w (fvec k r z' a) = 0 ∧ herm (Hpk k r) w (γ⁻¹ *ᵥ fvec k r z a) = 0}
  zero_mem' := by intro a; simp [herm]
  add_mem' := by
    intro v w hv hw a
    have h1 := hv a; have h2 := hw a
    simp only [herm, Matrix.mulVec_add, dotProduct_add] at *
    exact ⟨by rw [h1.1, h2.1, add_zero], by rw [h1.2, h2.2, add_zero]⟩
  smul_mem' := by
    intro c v hv a
    have h1 := hv a
    simp only [herm, Matrix.mulVec_smul, dotProduct_smul] at *
    exact ⟨by rw [h1.1, smul_zero], by rw [h1.2, smul_zero]⟩
def Ppos (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ x : Mat k r) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (2 * r + k + 1))) :=
  (LinearMap.ker (Matrix.toLin' (Hpk k r - 1)) ⊓ (Hcom k r z z' γ ⊔ Xsp k r).comap (Matrix.toLin' x)).comap
    (WithLp.linearEquiv 2 ℂ (Fin (2 * r + k + 1) → ℂ)).toLinearMap
def gramProj {n r : ℕ} (P : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (v : Fin r → Fin n → ℂ) : ℝ :=
  Real.sqrt ‖(Matrix.gram ℂ fun a => P.starProjection (WithLp.toLp 2 (v a))).det‖
def Dr (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r) : ℝ := ‖Dmin k r z z' γ ⟨r, by omega⟩‖
def Yv (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ x : Mat k r) : ℝ :=
  gramProj (Ppos k r z z' γ x) (fun a : Fin r => x⁻¹ *ᵥ (γ⁻¹ *ᵥ bvec (eI k r a))) / Dr k r z z' γ
def Sg (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (x : Mat k r) : ℝ :=
  Finset.univ.fold max 1 fun a : Fin (r + 1) => lA k r z x a
def DeOK (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r) (De : ℝ) : Prop :=
  1 ≤ De ∧ ∀ l : Fin (r + 2), l.val ≤ r → Dmin k r z z' γ l ≠ 0 → ‖Dmin k r z z' γ l‖⁻¹ ≤ De
def TwoFl (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r) : Prop :=
  inWb k r z ∧ inWb k r z' ∧ 0 < Tz k r z ∧ 0 < Tz k r z' ∧ γ ∈ GG k r ∧ Gf k r z z' γ ≠ 0 ∧ Dr k r z z' γ ≠ 0
def Eset (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : Mat k r) (R₀ y : ℝ) : Set (Mt k r) :=
  {x | Matrix.of x ∈ GG k r ∧ Sg k r z' (Matrix.of x) ≤ R₀ ∧ Sg k r z (γ * Matrix.of x) ≤ R₀ ∧
    y < Yv k r z z' γ (Matrix.of x) ∧ Yv k r z z' γ (Matrix.of x) ≤ 2 * y}
def fibVol (k r : ℕ) (R₀ De y : ℝ) : ℝ :=
  (4 * r : ℝ) ^ (11 * r ^ 2) * R₀ ^ (20 * r ^ 3) * De ^ (12 * r ^ 2) *
    (Real.pi * Real.exp 1 / ((k - 2 - r : ℕ) : ℝ)) ^ (r * (k - 2 - r)) * (2 * y) ^ (2 * (k - 2 - r))
def SubCut {k r : ℕ} (G : Set (Mat k r)) (μR : Measure (Mt k r)) (φ : Mt k r → ℝ≥0∞) : Prop :=
  Measurable φ ∧ ∀ x : Mt k r, Matrix.of x ∈ G → ∫⁻ ρ, φ (lmulM (Matrix.of ρ) x) ∂μR ≤ 1
def expSet {m : ℕ} (S : Set (Matrix (Fin m) (Fin m) ℂ)) (A : Set (lieE S)) : Set (Fin m → Fin m → ℂ) :=
  (fun X : lieE S => Matrix.of.symm (NormedSpace.exp (unrealify (X : EuclideanSpace ℝ _)))) '' A
def HasDens {m : ℕ} (S : Set (Matrix (Fin m) (Fin m) ℂ)) (μ : Measure (Fin m → Fin m → ℂ)) (c : ℝ≥0∞) : Prop :=
  Filter.Tendsto (fun ρ : ℝ => μ (expSet S (Metric.ball 0 ρ)) / volume (Metric.ball (0 : lieE S) ρ))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds c)
def volUn (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, (2 * Real.pi) ^ (i + 1) / (i.factorial : ℝ)
example : upper (r := 2) (fun _ => 3) = !![1, 3; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upper]
example : volUn 1 = 2 * Real.pi := by simp [volUn]
end GlobalTheory.Amp


