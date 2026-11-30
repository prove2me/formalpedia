-- Prove2me | Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:23:58.813806+00:00
-- url     : https://prove2.me/theorems/5b553185-6ece-5005-8f8b-ffde7f93411c
-- title:
--   Hermitian Form Unitary One One
-- statement:
--   Definitions and structural lemmas for Hermitian Form Unitary One One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.Dec
def IsURep {G H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : G → (H →L[ℂ] H)) : Prop :=
  σ 1 = 1 ∧ (∀ a b, σ (a * b) = (σ a).comp (σ b)) ∧ (∀ g v, ‖σ g v‖ = ‖v‖) ∧ ∀ v, Continuous fun g => σ g v
def IsIrr {G H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : G → (H →L[ℂ] H)) : Prop :=
  ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, σ g v ∈ S) → S = ⊥ ∨ S = ⊤
def IsFdegG {G H : Type} [MeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure G)
    (σ : G → (H →L[ℂ] H)) (d : ℝ) : Prop :=
  0 < d ∧ ∀ v w v' w' : H, Integrable (fun g => ⟪w, σ g v⟫_ℂ * star ⟪w', σ g v'⟫_ℂ) μ ∧
    ∫ g, ⟪w, σ g v⟫_ℂ * star ⟪w', σ g v'⟫_ℂ ∂μ = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ)
def IsOpOf {G H : Type} [MeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure G)
    (π : G → (H →L[ℂ] H)) (φ : G → ℂ) (T : H →L[ℂ] H) : Prop :=
  Integrable φ μ ∧ ∀ x y : H, ⟪x, T y⟫_ℂ = ∫ g, φ g * ⟪x, π g y⟫_ℂ ∂μ
def IsHaarSub {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (N : Set G) (ν : Measure G) : Prop :=
  ν ≠ 0 ∧ IsFiniteMeasureOnCompacts ν ∧ ν Nᶜ = 0 ∧ ∀ m ∈ N, ν.map (fun x => m * x) = ν
def IsIsoC {n : ℕ} (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) : Prop :=
  W ≠ ⊥ ∧ ∀ x ∈ W, ∀ y ∈ W, herm (Jm ε) x y = 0
def NW {n : ℕ} (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) : Set (UJ ε) :=
  {g | (∀ x ∈ W, (umat g - 1) *ᵥ x = 0) ∧
    (∀ y, (∀ x ∈ W, herm (Jm ε) x y = 0) → (umat g - 1) *ᵥ y ∈ W) ∧
    ∀ y, ∀ x ∈ W, herm (Jm ε) x ((umat g - 1) *ᵥ y) = 0}
def muInf (I : AutInst) : Measure I.Ginf := Measure.pi fun v => muG (I.ε v)
def dSum (I : AutInst) (g : I.Ginf) : ℝ := ∑ v, dOp (uMat (g v))
def SmoothInf (I : AutInst) (a : I.Ginf → ℂ) : Prop :=
  ∀ x : I.Ginf, ∃ F : (InfinitePlace I.F → Fin I.n → Fin I.n → ℂ) → ℂ,
    ContDiffAt ℝ ∞ F (fun v i j => uMat (x v) i j) ∧ ∀ᶠ g in nhds x, a g = F (fun v i j => uMat (g v) i j)
open Classical in

def slice (I : AutInst) (f : I.GA → ℂ) (x : I.GA) (v : InfinitePlace I.F) : Matrix (Fin I.n) (Fin I.n) ℂ → ℂ :=
  fun y => if h : ∃ g : UJ (I.ε v), uMat g = y then f (x * (Pi.mulSingle v h.choose, 1)) else 0
def zOp (I : AutInst) (v : InfinitePlace I.F) (m : ℕ) (f : I.GA → ℂ) : I.GA → ℂ :=
  fun x => gelf (I.ε v) m (slice I f x v) 1
def IsSmoothMG (I : AutInst) (g : ℕ) (f : I.GA → ℂ) : Prop :=
  (∀ γ ∈ I.GFset, ∀ x, f (γ * x) = f x) ∧ (∀ k ∈ I.Kg g, ∀ x, f (x * (1, k)) = f x) ∧
    ∀ xf : I.Gf, SmoothInf I (fun y => f (y, xf)) ∧
      ∃ C N : ℝ, ∀ y : I.Ginf, ‖f (y, xf)‖ ≤ C * Real.exp (N * dSum I y)
abbrev Kinf (I : AutInst) : Type := ∀ v : InfinitePlace I.F, KG (I.ε v)
def majPh (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (h : ℝ) (g : B.I.Ginf) : ℝ :=
  (∏ v, d v) * ∏ v, decE (rkR (B.I.ε v)) h (dOp (uMat (g v)))
def LocDec (B : RowsAut) (h : ℝ) : Prop :=
  ∀ v (g : UJ (B.I.ε v)), ‖⟪B.w v, B.σ v (uMat g) (B.w v)⟫_ℂ‖ ≤ decE (rkR (B.I.ε v)) h (dOp (uMat g))
def HBig (B : RowsAut) (c h : ℝ) : Prop :=
  ∀ v, c * (B.I.n : ℝ) ^ 2 * Real.sqrt (rkR (B.I.ε v)) ≤ h
def kerC (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) : ℝ :=
  (∏ v, d v) * (B.e 1).re * (3 * Real.sqrt B.I.n) ^ (2 * B.I.n ^ 2 * B.I.f) * (2 * Real.exp (2 * (B.I.n : ℝ) ^ 2)) ^ B.I.f
def IsContRep (B : RowsAut) (y : B.I.L2 B.μf B.fund) (f : B.I.GA → ℂ) : Prop :=
  Continuous f ∧ (∀ γ ∈ B.I.GFset, ∀ x, f (γ * x) = f x) ∧
    (y : B.I.GA → ℂ) =ᵐ[(B.I.muA B.μf).restrict B.fund] f
def phG {G : Type*} [Group G] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (d : ℝ)
    (σ : G →* (H →L[ℂ] H)) (w : H) : G → ℂ :=
  fun g => (d : ℂ) * star ⟪w, σ g w⟫_ℂ
def IsOpIntG {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) {Hp : Type*} [NormedAddCommGroup Hp]
    [InnerProductSpace ℂ Hp] (π : G →* (Hp →L[ℂ] Hp)) (φ : G → ℂ) (P : Hp →L[ℂ] Hp) : Prop :=
  Integrable φ μ ∧ ∀ x y : Hp, ⟪x, P y⟫_ℂ = ∫ g, φ g * ⟪x, π g y⟫_ℂ ∂μ
def slopeD {K V : Type} [Field K] [AddCommGroup V] [Module K V] (d : Submodule K V → ℝ) (A B : Submodule K V) : ℝ :=
  (d B - d A) / ((Module.finrank K B : ℝ) - (Module.finrank K A : ℝ))
def IsChainD {K V : Type} [Field K] [AddCommGroup V] [Module K V] (d : Submodule K V → ℝ) (s : ℕ)
    (W : ℕ → Submodule K V) : Prop :=
  FiniteDimensional K V ∧ W 0 = ⊥ ∧ W s = ⊤ ∧ (∀ i < s, W i < W (i + 1)) ∧
    (∀ i, i + 2 ≤ s → slopeD d (W (i + 1)) (W (i + 2)) < slopeD d (W i) (W (i + 1))) ∧
    ∀ i < s, ∀ U : Submodule K V, W i < U → U ≤ W (i + 1) → slopeD d (W i) U ≤ slopeD d (W i) (W (i + 1))
theorem isOpIntG_iff_isOpOf {G H : Type} [Group G] [MeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (μ : Measure G) (π : G →* (H →L[ℂ] H)) (φ : G → ℂ) (P : H →L[ℂ] H) :
    IsOpIntG μ π φ P ↔ IsOpOf μ π φ P := by
  exact Iff.rfl
def nwSub {n : ℕ} (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) : Subgroup (UJ ε) where
  carrier := NW ε W
  one_mem' := by
    have e : umat (1 : UJ ε) = 1 := rfl
    refine ⟨fun x _ => ?_, fun y _ => ?_, fun y x _ => ?_⟩ <;> simp [e, herm]
  mul_mem' := by
    intro g h hg hh
    have e : ∀ y, (umat (g * h) - 1) *ᵥ y = (umat g - 1) *ᵥ y + (umat g - 1) *ᵥ ((umat h - 1) *ᵥ y) +
        (umat h - 1) *ᵥ y := by
      intro y
      have : umat (g * h) = umat g * umat h := rfl
      rw [this, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec]
      congr 1
      noncomm_ring
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun y x hx => ?_⟩
    · rw [e, hh.1 x hx, hg.1 x hx]; simp
    · rw [e, hg.1 _ (hh.2.1 y hy), add_zero]
      exact W.add_mem (hg.2.1 y hy) (hh.2.1 y hy)
    · have h1 := hg.2.2 y x hx
      have h2 := hg.2.2 ((umat h - 1) *ᵥ y) x hx
      have h3 := hh.2.2 y x hx
      rw [e]
      simp only [herm, star_add, add_dotProduct] at *
      rw [h1, h2, h3]; simp
  inv_mem' := by
    intro g hg
    have i1 : umat g⁻¹ * umat g = 1 := Units.inv_mul _
    have i2 : umat g * umat g⁻¹ = 1 := Units.mul_inv _
    have e1 : ∀ y, (umat g⁻¹ - 1) *ᵥ y = -((umat g - 1) *ᵥ y) - (umat g⁻¹ - 1) *ᵥ ((umat g - 1) *ᵥ y) := by
      intro y
      rw [Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← Matrix.sub_mulVec]
      congr 1
      rw [sub_mul, mul_sub, i1]
      noncomm_ring
    have e2 : ∀ y, (umat g⁻¹ - 1) *ᵥ y = -((umat g - 1) *ᵥ (umat g⁻¹ *ᵥ y)) := by
      intro y
      rw [Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, sub_mul, i2]
      congr 1
      noncomm_ring
    have f : ∀ x ∈ W, (umat g⁻¹ - 1) *ᵥ x = 0 := by
      intro x hx
      rw [e1, hg.1 x hx]; simp
    refine ⟨f, fun y hy => ?_, fun y x hx => ?_⟩
    · rw [e1, f _ (hg.2.1 y hy), sub_zero]
      exact W.neg_mem (hg.2.1 y hy)
    · have h1 := hg.2.2 (umat g⁻¹ *ᵥ y) x hx
      rw [e2]
      simp only [herm, star_neg, neg_dotProduct] at *
      rw [h1, neg_zero]
@[simp] theorem coe_nwSub {n : ℕ} (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) :
    ((nwSub ε W : Subgroup (UJ ε)) : Set (UJ ε)) = NW ε W := rfl
namespace ProjEx
def circRep (z : Circle) : ℂ →L[ℂ] ℂ := (z : ℂ) • ContinuousLinearMap.id ℂ ℂ
theorem isURep_circRep : IsURep circRep := by
  refine ⟨?_, fun a b => ?_, fun g v => ?_, fun v => ?_⟩
  · ext
    simp [circRep]
  · ext
    simp [circRep, mul_comm]
  · simp [circRep, Circle.norm_coe]
  · unfold circRep
    fun_prop
theorem isIrr_circRep : IsIrr circRep := by
  intro S _ _
  exact Ideal.eq_bot_or_top S
theorem isFdegG_circRep [MeasurableSpace Circle] (μ : Measure Circle) [IsProbabilityMeasure μ] :
    IsFdegG μ circRep 1 := by
  refine ⟨one_pos, fun v w v' w' => ?_⟩
  have key : (fun z : Circle => ⟪w, circRep z v⟫_ℂ * star ⟪w', circRep z v'⟫_ℂ) =
      fun _ => ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ := by
    funext z
    have hz : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    simp only [circRep, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      RCLike.inner_apply, Complex.star_def, map_mul, Complex.conj_conj]
    linear_combination ((starRingEnd ℂ) w * v * w' * (starRingEnd ℂ) v') * hz
  rw [key]
  refine ⟨integrable_const _, ?_⟩
  simp
def circHom : Circle →* (ℂ →L[ℂ] ℂ) where
  toFun := circRep
  map_one' := isURep_circRep.1
  map_mul' := isURep_circRep.2.1
theorem phG_circHom (z : Circle) : phG 1 circHom 1 z = star (z : ℂ) := by
  simp [phG, circHom, circRep]
theorem isOpIntG_circHom [MeasurableSpace Circle] [BorelSpace Circle] (μ : Measure Circle) [IsProbabilityMeasure μ] :
    IsOpIntG μ circHom (phG 1 circHom 1) 1 ∧ IsOpOf μ circRep (phG 1 circHom 1) 1 := by
  have hphi : ∀ z : Circle, phG 1 circHom 1 z = star (z : ℂ) := phG_circHom
  have hcont : Continuous fun z : Circle => phG 1 circHom 1 z := by
    simp only [hphi]
    fun_prop
  have hint : Integrable (phG 1 circHom 1) μ := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
    rw [hphi]
    simp [Circle.norm_coe]
  have h2 : IsOpOf μ circRep (phG 1 circHom 1) 1 := by
    refine ⟨hint, fun x y => ?_⟩
    have key : (fun z : Circle => phG 1 circHom 1 z * ⟪x, circRep z y⟫_ℂ) = fun _ => ⟪x, y⟫_ℂ := by
      funext z
      have hz : (starRingEnd ℂ) (z : ℂ) * (z : ℂ) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
        norm_num
      rw [hphi]
      simp only [circRep, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Complex.star_def, RCLike.inner_apply]
      linear_combination ((starRingEnd ℂ) x * y) * hz
    rw [key]
    simp
  exact ⟨(isOpIntG_iff_isOpOf μ circHom _ 1).mpr h2, h2⟩
example : ∃ (_ : MeasurableSpace Circle) (_ : BorelSpace Circle) (μ : Measure Circle), μ.IsHaarMeasure ∧
    IsURep circRep ∧ IsIrr circRep ∧ IsFdegG μ circRep 1 ∧ IsOpIntG μ circHom (phG 1 circHom 1) 1 := by
  borelize Circle
  haveI : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))⟩
  exact ⟨_, inferInstance, Measure.haarMeasure ⊤, inferInstance, isURep_circRep, isIrr_circRep, isFdegG_circRep _,
    (isOpIntG_circHom _).1⟩
example (T : ℂ →L[ℂ] ℂ) : ¬ IsOpOf (volume : Measure ℝ) (fun _ => (1 : ℂ →L[ℂ] ℂ)) (fun _ => 1) T := by
  intro h
  simpa [integrable_const_iff, not_isFiniteMeasure_iff.2 Real.volume_univ] using h.1
def e11 : Fin 2 → Bool := ![true, false]
def isotropicLineOneOne : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![1, 1]}
def nElt : UJ e11 :=
  ⟨⟨!![1 + Complex.I, -Complex.I; Complex.I, 1 - Complex.I], !![1 - Complex.I, Complex.I; -Complex.I, 1 + Complex.I],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp⟩,
   by
    show inUJ e11 _
    unfold inUJ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Jm, e11, Matrix.diagonal_apply] <;>
      ring_nf <;> simp⟩
def ax : Submodule ℚ (ℚ × ℚ) := Submodule.span ℚ {(1, 0)}
open Classical in

def dg (U : Submodule ℚ (ℚ × ℚ)) : ℝ := if U = ax then 1 else 0
example (d : Submodule ℚ (ℕ →₀ ℚ) → ℝ) (s : ℕ) (W : ℕ → Submodule ℚ (ℕ →₀ ℚ)) : ¬ IsChainD d s W := fun h => by
  haveI := h.1
  exact Module.Finite.not_linearIndependent_of_infinite _ (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)).linearIndependent
end ProjEx
end GlobalTheory.Dec


