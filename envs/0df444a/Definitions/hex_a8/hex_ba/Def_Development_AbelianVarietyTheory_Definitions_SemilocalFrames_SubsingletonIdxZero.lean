-- Prove2me | Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:34:27.041546+00:00
-- url     : https://prove2.me/theorems/a8ba89b9-9e9f-4431-ad8d-beb37f0acf62
-- title:
--   Subsingleton Idx Zero
-- statement:
--   Definitions and structural lemmas for Subsingleton Idx Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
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
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.Mom
abbrev Mat (k r : ℕ) := Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
def sgnCN (k r : ℕ) : Fin (2 * r + k + 1) → Bool := fun i =>
  if i.val < k - 1 then true else decide ((i.val - (k - 1)) % 2 = 0)
def IsShape (k r : ℕ) (lam : Fin (2 * r + k + 1) → ℝ) (bv : ℝ) : Prop :=
  IsHCParam lam ∧ (∀ i, i.val < k - 1 → 0 ≤ lam i ∧ lam i ≤ bv / 8) ∧
    ∀ i, k - 1 ≤ i.val → -(2 * bv) ≤ lam i ∧ lam i ≤ -bv
def IsRange (k r : ℕ) (lam : Fin (2 * r + k + 1) → ℝ) (c h q : ℝ) : Prop :=
  0 < c ∧ GapAtLeast (sgnCN k r) lam h ∧ 100 * max 1 c * q * Real.sqrt (2 * r + 2) ≤ c * h ∧
    ∀ i j : Fin (2 * r + k + 1), i < j → j.val < k - 1 → 100 * max 1 c * q ≤ lam i - lam j
def dist1 {n : ℕ} (μ lam : Fin n → ℝ) : ℝ := ∑ a, |μ a - lam a|
def InPP {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) (μ : Fin n → ℝ) : Prop :=
  (∀ a, ∃ m : ℤ, μ a - lam a = (m : ℝ)) ∧ dist1 μ lam ≤ t
structure HRep (k r : ℕ) where
  H : Type
  [nG : NormedAddCommGroup H]
  [iP : InnerProductSpace ℂ H]
  σ : Mat k r → (H →L[ℂ] H)
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
def HRep.onJ (A : HRep k r) (P : Mat k r) : Mat k r → (A.H →L[ℂ] A.H) := fun g => A.σ (P⁻¹ * g * P)
def HRep.IsDSAt (A : HRep k r) (P : Mat k r) (μ : Fin (2 * r + k + 1) → ℝ) : Prop :=
  IsDS (sgnCN k r) μ (A.onJ P)
def HRep.gl (A : HRep k r) (X : Mat k r) (v : A.H) : A.H :=
  dsig A.σ ((1 / 2 : ℂ) • (X - Hpk k r * Xᴴ * Hpk k r)) v +
    Complex.I • dsig A.σ ((-Complex.I / 2) • (X + Hpk k r * Xᴴ * Hpk k r)) v
def HRep.E (A : HRep k r) (P : Mat k r) (a b : Fin (2 * r + k + 1)) (v : A.H) : A.H :=
  A.gl (P⁻¹ * Matrix.single a b (1 : ℂ) * P) v
def HRep.Ew (A : HRep k r) (P : Mat k r) (w : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) (v : A.H) : A.H :=
  w.foldr (fun e x => A.E P e.1 e.2 x) v
def HRep.iso (A : HRep k r) (P : Mat k r) (ν : Fin (2 * r + k + 1) → ℝ) : Submodule ℂ A.H :=
  sSup {S | IsKTypeOf (sgnCN k r) (A.onJ P) ν S}
def HRep.filt (A : HRep k r) (P : Mat k r) (μ : Fin (2 * r + k + 1) → ℝ) (j : ℕ) : Submodule ℂ A.H :=
  Submodule.span ℂ {v | ∃ ν ω, dist1 ν (lowK (sgnCN k r) μ) ≤ j ∧ dist1 ω (lowK (sgnCN k r) μ) ≤ j ∧
    v ∈ A.iso P ν ∧ IsWtOn (Formalism.REAL.Kset (sgnCN k r)) (A.onJ P) ω v}
def IsMeasSG (z : Fin (2 * r + k + 1) → ℂ) (μG μS ν : Measure (Mt k r)) : Prop :=
  IsHaarOn (UH (Hpk k r)) μG ∧ IsHaarOn (Sset k r z) μS ∧ IsQuotMeas μG μS ν
def HRep.mass (A : HRep k r) {W : Type} [NormedAddCommGroup W] (ν : Measure (Mt k r)) (B : A.H → W)
    (φ : Mat k r → ℝ) (w : A.H) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (φ (Matrix.of x)) * ‖B (A.σ (Matrix.of x) w)‖ₑ ^ 2 ∂ν
def HRep.IsIsoB (A : HRep k r) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (z : Fin (2 * r + k + 1) → ℂ)
    (c : ℂ) (π : Mat k r → (W →L[ℂ] W)) (ν : Measure (Mt k r)) (B : A.H → W) : Prop :=
  IsBesselMapSm z (psi k r z c) A.σ π B ∧
    ∀ w ∈ smoothVecs (k := k) (r := r) A.σ, A.mass ν B (fun _ => 1) w = ‖w‖ₑ ^ 2
abbrev Idx (k r l : ℕ) := {I : Finset (Fin (2 * r + k + 1)) // I.card = l}
def minorIJ {l : ℕ} (M : Mat k r) (I J : Idx k r l) : ℂ :=
  (M.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det
def stdMat (dual : Bool) (P g : Mat k r) : Mat k r := if dual then ((P * g * P⁻¹)⁻¹)ᵀ else P * g * P⁻¹
def wtI (dual : Bool) {l : ℕ} (I : Idx k r l) : Fin (2 * r + k + 1) → ℝ :=
  fun a => if a ∈ I.1 then (if dual then -1 else 1) else 0
def epsI {l : ℕ} (I : Idx k r l) : ℝ := ∏ a ∈ I.1, (if sgnCN k r a then (1 : ℝ) else -1)
def HRep.tens (A : HRep k r) (dual : Bool) (P : Mat k r) {l : ℕ} (g : Mat k r) (x : Idx k r l → A.H) :
    Idx k r l → A.H :=
  fun I => ∑ J, minorIJ (stdMat dual P g) I J • A.σ g (x J)
def HRep.hh (A : HRep k r) {l : ℕ} (x y : Idx k r l → A.H) : ℂ := ∑ I, (epsI I : ℂ) * ⟪y I, x I⟫_ℂ
def HRep.SmT (A : HRep k r) {l : ℕ} (x : Idx k r l → A.H) : Prop := ∀ I, x I ∈ smoothVecs (k := k) (r := r) A.σ
structure IsTensDec (R : (Fin (2 * r + k + 1) → ℝ) → HRep k r) (dual : Bool) (P : Mat k r) (l : ℕ)
    (μ : Fin (2 * r + k + 1) → ℝ)
    (ι : ∀ I : Idx k r l, (R (μ + wtI dual I)).H → Idx k r l → (R μ).H)
    (p : ∀ I : Idx k r l, (Idx k r l → (R μ).H) → (R (μ + wtI dual I)).H) : Prop where
  ι_smooth : ∀ I, ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ, (R μ).SmT (ι I y)
  p_smooth : ∀ I x, (R μ).SmT x → p I x ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ
  ι_lin : ∀ I (a : ℂ), ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ,
    ∀ y' ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ, ι I (a • y + y') = a • ι I y + ι I y'
  p_lin : ∀ I (a : ℂ) x x', (R μ).SmT x → (R μ).SmT x' → p I (a • x + x') = a • p I x + p I x'
  ι_equiv : ∀ I, ∀ g ∈ UH (Hpk k r), ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ,
    ι I ((R (μ + wtI dual I)).σ g y) = (R μ).tens dual P g (ι I y)
  sum_ι_p : ∀ x, (R μ).SmT x → ∑ I, ι I (p I x) = x
  p_ι_self : ∀ I, ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ, p I (ι I y) = y
  p_ι_ne : ∀ I J, I ≠ J → ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual J)).σ, p I (ι J y) = 0
  ι_cont : ∀ I J (w : List (Mat k r)), (∀ X ∈ w, InLieHpk k r X) →
    IsCWCont (k := k) (r := r) (R (μ + wtI dual I)).σ (fun y => dsigW (R μ).σ w (ι I y J))
  p_cont : ∀ I (w : List (Mat k r)), (∀ X ∈ w, InLieHpk k r X) → ∃ (C : ℝ) (Ws : List (List (Mat k r))),
    (∀ w' ∈ Ws, ∀ X ∈ w', InLieHpk k r X) ∧ ∀ x, (R μ).SmT x →
      ‖dsigW (R (μ + wtI dual I)).σ w (p I x)‖ ≤ C * (Ws.map fun w' => ∑ J, ‖dsigW (R μ).σ w' (x J)‖).sum
def IsHHNorm (R : (Fin (2 * r + k + 1) → ℝ) → HRep k r) (dual : Bool) (l : ℕ) (μ : Fin (2 * r + k + 1) → ℝ)
    (ι : ∀ I : Idx k r l, (R (μ + wtI dual I)).H → Idx k r l → (R μ).H) (ep : Idx k r l → ℝ) : Prop :=
  (∀ I, ep I = 1 ∨ ep I = -1) ∧
  (∀ I, ∀ x ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ,
    ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ, (R μ).hh (ι I x) (ι I y) = (ep I : ℂ) * ⟪y, x⟫_ℂ) ∧
  ∀ I J, I ≠ J → ∀ x ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ,
    ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual J)).σ, (R μ).hh (ι I x) (ι J y) = 0
def omCoord (P : Mat k r) (z : Fin (2 * r + k + 1) → ℂ) {l : ℕ} (hl : l ≤ r + 1) (I : Idx k r l) : ℂ :=
  (Matrix.of fun a b : Fin l => (P *ᵥ fvec k r z (Fin.castLE hl b)) (I.1.orderEmbOfFin I.2 a)).det
def omCov (dual : Bool) (P : Mat k r) (z : Fin (2 * r + k + 1) → ℂ) {l : ℕ} (hl : l ≤ r + 1) (I : Idx k r l) : ℂ :=
  if dual then omCoord P z hl I else (epsI I : ℂ) * star (omCoord P z hl I)
def omB {H W : Type} [AddCommMonoid W] [Module ℂ W] (dual : Bool) (P : Mat k r) (z : Fin (2 * r + k + 1) → ℂ)
    {l : ℕ} (hl : l ≤ r + 1) (B : H → W) (x : Idx k r l → H) : W :=
  ∑ I, omCov dual P z hl I • B (x I)
def Amax (r : ℕ) (T κ b CA : ℝ) : ℝ := T * max κ κ⁻¹ ^ (2 * r) * b ^ CA
def H0 (k r : ℕ) (T κ b CA bv : ℝ) : ℝ :=
  (2 * r + k + 1 : ℕ) * Real.sqrt (Amax r T κ b CA) * (6 * bv) ^ (2 * r + 2)
def H1 (k r : ℕ) (T κ b CA bv : ℝ) : ℝ := H0 k r T κ b CA bv * max 1 (9 * (2 * r + k + 1 : ℕ) * bv / κ) ^ r
def Gam (k r : ℕ) (T T' κ b CA bv : ℝ) : ℝ :=
  2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * H1 k r T κ b CA bv * H1 k r T' κ b CA bv
namespace Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def stdRep (k r : ℕ) : HRep k r where
  H := EuclideanSpace ℂ (Fin (2 * r + k + 1))
  σ := fun g => Matrix.toEuclideanCLM (𝕜 := ℂ) g
def detRep (k r : ℕ) (μ : Fin (2 * r + k + 1) → ℝ) : HRep k r where
  H := ℂ
  σ := fun g => (g.det ^ ⌊μ 0⌋₊) • ContinuousLinearMap.id ℂ ℂ
theorem subsingleton_idx_top : Subsingleton (Idx k r (2 * r + k + 1)) :=
  ⟨fun I J => Subtype.ext (by
    rw [(Finset.card_eq_iff_eq_univ I.1).1 (by simpa using I.2),
      (Finset.card_eq_iff_eq_univ J.1).1 (by simpa using J.2)])⟩
attribute [local instance] subsingleton_idx_top
theorem subsingleton_idx_zero : Subsingleton (Idx k r 0) :=
  ⟨fun I J => Subtype.ext ((Finset.card_eq_zero.mp I.2).trans (Finset.card_eq_zero.mp J.2).symm)⟩
attribute [local instance] subsingleton_idx_zero
example : (List.finRange 5).map (sgnCN 2 1) = [true, true, false, true, false] := by decide
end Ex
end GlobalTheory.Mom


