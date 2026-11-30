-- Prove2me | Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:38:34.529076+00:00
-- url     : https://prove2.me/theorems/ee1e4ed5-1c3d-52d0-a51e-01ad433c413c
-- title:
--   Matrix Of Bessel Two Sided Action
-- statement:
--   Definitions and structural lemmas for Matrix Of Bessel Two Sided Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MatrixOfBesselTwoSidedAction.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace
namespace GlobalTheory.SgInf
abbrev Mat (k r : ℕ) := Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
abbrev GG (k r : ℕ) : Set (Mat k r) := UH (Hpk k r)
def opn {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) g‖
def IsClosedSub (k r : ℕ) (S : Set (Mat k r)) : Prop :=
  S ⊆ GG k r ∧ IsClosed S ∧ (1 : Mat k r) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ ∀ a ∈ S, a⁻¹ ∈ S
def rmulM {k r : ℕ} (a : Mat k r) (x : Mt k r) : Mt k r := Matrix.of x * a
def invM {k r : ℕ} (x : Mt k r) : Mt k r := ((Matrix.of x : Mat k r)⁻¹ : Mat k r)
def IsUnimod {k r : ℕ} (S : Set (Mat k r)) (μ : Measure (Mt k r)) : Prop :=
  (∀ s ∈ S, μ.map (rmulM s) = μ) ∧ μ.map invM = μ
def normInt {k r : ℕ} (μ : Measure (Mt k r)) (A : ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (opn (Matrix.of x) ^ (-A)) ∂μ
def hPart (k r : ℕ) (s : Mat k r) : Mat k r := fun i j =>
  if (r ≤ i.val ∧ i.val ≤ r + k) ∧ (r ≤ j.val ∧ j.val ≤ r + k) then s i j else if i = j then 1 else 0
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
def PiS (ψ : Mat k r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (s : Mat k r) : Wp →L[ℂ] Wp :=
  ψ ((hPart k r s)⁻¹ * s) • π (hPart k r s)
def coef (σ : Mat k r → (H →L[ℂ] H)) (u v : H) (g : Mat k r) : ℂ := ⟪v, σ g u⟫_ℂ
def SchurH (μ : Measure (Mt k r)) (σ : Mat k r → (H →L[ℂ] H)) (d : ℝ) : Prop :=
  0 < d ∧ ∀ v w v' w' : H,
    Integrable (fun g : Mt k r => coef σ v w (Matrix.of g) * star (coef σ v' w' (Matrix.of g))) μ ∧
    ∫ g, coef σ v w (Matrix.of g) * star (coef σ v' w' (Matrix.of g)) ∂μ = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ)
def DD (σ : Mat k r → (H →L[ℂ] H)) (w : H) : Submodule ℂ H :=
  Submodule.span ℂ {v | ∃ g ∈ GG k r, v = σ g w}
def Decay (σ : Mat k r → (H →L[ℂ] H)) (V : Set H) (a : ℝ) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, ∃ C : ℝ, ∀ g ∈ GG k r, ‖coef σ u v g‖ ≤ C * opn g ^ (-a)
def Std (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) : Prop :=
  1 ≤ k ∧ IsURepOn (GG k r) σ ∧ IsIrredOn (GG k r) σ ∧ ‖w‖ = 1 ∧ IsHaarOn (GG k r) μG ∧ SchurH μG σ d ∧
    2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 5 ≤ a ∧ Decay σ (DD σ w) a ∧ CompleteSpace H
def StdSm (σ : Mat k r → (H →L[ℂ] H)) (w : H) (a : ℝ) (μG : Measure (Mt k r)) (d : ℝ) : Prop :=
  Std σ w a μG d ∧ IsSmoothVec σ w
def Side (z : Fin (2 * r + k + 1) → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)) : Prop :=
  inWb k r z ∧ 0 < Tz k r z ∧ IsURepOn (UWset k r z) π ∧ IsHaarOn (Sset k r z) μS ∧
    FiniteDimensional ℂ Wp
def SideIrr (z : Fin (2 * r + k + 1) → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r)) : Prop :=
  Side z π μS ∧ IsIrredOn (UWset k r z) π ∧ Nontrivial Wp
def be [CompleteSpace Wp] (ψ : Mat k r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r))
    (σ : Mat k r → (H →L[ℂ] H)) (u u' : H) : Wp →L[ℂ] Wp :=
  ∫ s, coef σ u u' (Matrix.of s) • PiS ψ π (Matrix.of s)⁻¹ ∂μS
def Afun [CompleteSpace Wp] (ψ : Mat k r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (μS : Measure (Mt k r))
    (σ : Mat k r → (H →L[ℂ] H)) (u v : H) (ξ : Wp) (x : Mat k r) : Wp :=
  be ψ π μS σ (σ x u) v ξ
def rk1 (a : Wp) (b : Wq) : Wq →L[ℂ] Wp := (innerSL ℂ b).smulRight a
def Greg (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) : Set (Mat k r) :=
  {γ | γ ∈ GG k r ∧ (∀ l : Fin (r + 2), l.val ≤ r → Dmin k r z z' γ l ≠ 0) ∧ Gf k r z z' γ ≠ 0}
def act2 (γ : Mat k r) (p : Mt k r × Mt k r) : Mt k r := Matrix.of p.1 * γ * (Matrix.of p.2)⁻¹
def IsDis (Ω : Set (Mat k r)) (μG μS μS' ν : Measure (Mt k r)) : Prop :=
  SigmaFinite ν ∧ ν {x | Matrix.of x ∉ Ω} = 0 ∧ ∀ f : Mt k r → ENNReal, Measurable f →
    ∫⁻ x, f x ∂μG = ∫⁻ γ, (∫⁻ p, f (act2 (Matrix.of γ) p) ∂(μS.prod μS')) ∂ν
def orbNormInt (μS μS' : Measure (Mt k r)) (b : ℝ) (γ : Mat k r) : ENNReal :=
  ∫⁻ p, ENNReal.ofReal (opn (Matrix.of (act2 γ p)) ^ (-b)) ∂(μS.prod μS')
def Iint [CompleteSpace Wp] (ψ ψ' : Mat k r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp))
    (π' : Mat k r → (Wq →L[ℂ] Wq)) (μS μS' : Measure (Mt k r)) (σ : Mat k r → (H →L[ℂ] H)) (x y : H)
    (ξ : Wp) (ξ' : Wq) (γ : Mat k r) : Wq →L[ℂ] Wp :=
  ∫ p, coef σ x y (Matrix.of (act2 γ p)) •
    rk1 (PiS ψ π (Matrix.of p.1)⁻¹ ξ) (PiS ψ' π' (Matrix.of p.2)⁻¹ ξ') ∂(μS.prod μS')
def OO [CompleteSpace Wp] (μ : Measure (Mt k r)) (Φ : Mat k r → Wp) (Φ' : Mat k r → Wq) (γ : Mat k r) :
    Wq →L[ℂ] Wp :=
  ∫ x, rk1 (Φ (Matrix.of x)) (Φ' (γ⁻¹ * Matrix.of x)) ∂μ
def IsFolner (S : Set (Mat k r)) (μ : Measure (Mt k r)) (Om : ℕ → Set (Mt k r)) : Prop :=
  (∀ j, MeasurableSet (Om j) ∧ (∀ x ∈ Om j, Matrix.of x ∈ S) ∧ Bornology.IsBounded (Om j) ∧
    0 < μ (Om j) ∧ μ (Om j) < ⊤) ∧
  ∀ C : Set (Mat k r), IsCompact C → C ⊆ S → ∃ Oc : ℕ → Set (Mt k r),
    (∀ j, MeasurableSet (Oc j) ∧ Oc j ⊆ Om j ∧ ∀ c ∈ C, ∀ x ∈ Oc j, lmulM c x ∈ Om j) ∧
    Filter.Tendsto (fun j => μ (Oc j) / μ (Om j)) Filter.atTop (nhds 1)
def MultOne (z : Fin (2 * r + k + 1) → ℂ) (ψ : Mat k r → ℂ) (σ : Mat k r → (H →L[ℂ] H))
    (π : Mat k r → (Wp →L[ℂ] Wp)) : Prop :=
  ∀ B B' : H → Wp, IsBesselMapSm z ψ σ π B → IsBesselMapSm z ψ σ π B' →
    ∃ a : ℂ, (∀ x ∈ smoothVecs (k := k) (r := r) σ, B x = a • B' x) ∨
      (∀ x ∈ smoothVecs (k := k) (r := r) σ, B' x = a • B x)
def NonVan [CompleteSpace Wp] (z : Fin (2 * r + k + 1) → ℂ) (ψ : Mat k r → ℂ) (σ : Mat k r → (H →L[ℂ] H))
    (π : Mat k r → (Wp →L[ℂ] Wp)) (w : H) (μG ν : Measure (Mt k r)) : Prop :=
  ∃ W : Mat k r → Wp,
    AEStronglyMeasurable (fun x => W (Matrix.of x)) μG ∧ AEStronglyMeasurable (fun x => W (Matrix.of x)) ν ∧
    IsSPsiEquiv z ψ π W ∧ l2SG ν W < ⊤ ∧ l2SG ν W ≠ 0 ∧
    ∀ x ∈ GG k r, rconv μG (eFun μG σ w) W x = W x
def IsEll [CompleteSpace Wp] (z : Fin (2 * r + k + 1) → ℂ) (ψ : Mat k r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp))
    (μS : Measure (Mt k r)) (σ : Mat k r → (H →L[ℂ] H)) (V : Set H) (l : H → Wp) : Prop :=
  IsBesselMapSm z ψ σ π l ∧ (∃ u ∈ V, l u ≠ 0) ∧ ∀ u ∈ V, ∀ u' ∈ V, be ψ π μS σ u u' = rk1 (l u) (l u')
def Vinf (σ : Mat k r → (H →L[ℂ] H)) (w : H) : Submodule ℂ H :=
  Submodule.span ℂ {v | ∃ (Ys : List (Mat k r)) (g : Mat k r), (∀ Y ∈ Ys, InLieHpk k r Y) ∧ g ∈ GG k r ∧
    v = dsigW σ Ys (σ g w)}
def dil (k r : ℕ) (τ : ℝ) : Mat k r := Matrix.diagonal fun i =>
  if i.val < r then (τ : ℂ) ^ (r - i.val) else if i.val ≤ r + k then 1 else ((τ : ℂ) ^ (i.val - (r + k)))⁻¹
theorem rankOneInnerOperator_apply (a : Wp) (b η : Wq) : rk1 a b η = ⟪b, η⟫_ℂ • a := rfl
example : invM (k := 1) (r := 0) !![1, 2; 0, 1] = !![1, -2; 0, 1] := by
  show ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = _
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
example (x : Mt k r) : invM x = @Inv.inv (Mat k r) Matrix.inv (Matrix.of x) := rfl
example : dil 1 1 2 = Matrix.diagonal ![2, 1, 1, 2⁻¹] := by
  unfold dil
  congr 1; funext i
  fin_cases i <;> simp
example : rk1 (1 : ℂ) (Complex.I : ℂ) (1 : ℂ) = -Complex.I := by simp [rankOneInnerOperator_apply]
end GlobalTheory.SgInf


