-- Prove2me | Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:52:50.814117+00:00
-- url     : https://prove2.me/theorems/f9c3071f-88a7-58d7-bfd8-592d294dd16a
-- title:
--   Lowest KType Multiplicity
-- statement:
--   Definitions and structural lemmas for Lowest KType Multiplicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul
import Theorems.hex_e4.hex_df.Thm_Formalism_REAL_compact_haar_holds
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
section PieceA0
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceA0
section PieceA1
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [-instance] instTopologicalSpaceMatrix
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def Smooth2 (H : Matrix (Fin n) (Fin n) ℂ) (Ψ : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → E) : Prop :=
  ∀ p₀ : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ, inUH H p₀.1 → inUH H p₀.2 →
    ∃ (U : Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ))
      (F : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → E),
      IsOpen U ∧ p₀ ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ ∀ p ∈ U, inUH H p.1 → inUH H p.2 → Ψ p = F p
def mulL (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ a)
def mulR (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ a)
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceA1
section PieceA2
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Grp
variable {k r : ℕ}
theorem UH_mul {a b : Mx k r} (ha : a ∈ UH (Hpk k r)) (hb : b ∈ UH (Hpk k r)) : a * b ∈ UH (Hpk k r) := by
  have ha' : aᴴ * Hpk k r * a = Hpk k r := ha
  have hb' : bᴴ * Hpk k r * b = Hpk k r := hb
  show (a * b)ᴴ * Hpk k r * (a * b) = Hpk k r
  rw [Matrix.conjTranspose_mul]
  calc bᴴ * aᴴ * Hpk k r * (a * b) = bᴴ * (aᴴ * Hpk k r * a) * b := by simp only [mul_assoc]
    _ = Hpk k r := by rw [ha', hb']
end Grp
section Rep
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {σ : Mx k r → (H →L[ℂ] H)}
theorem smooth_orbit (hσ : IsURepOn (UH (Hpk k r)) σ) {v : H} (hv : IsSmoothVec (k := k) (r := r) σ v)
    {g : Mx k r} (hg : g ∈ UH (Hpk k r)) : IsSmoothVec (k := k) (r := r) σ (σ g v) := by
  intro x₀ hx₀
  obtain ⟨U, F, hU, hx, hF, hE⟩ := hv (x₀ * g) (UH_mul hx₀ hg)
  have hc : ContDiff ℝ ∞ (fun x : Mx k r => x * g) := (mulR g).contDiff
  refine ⟨(fun x : Mx k r => x * g) ⁻¹' U, fun x => F (x * g), hU.preimage hc.continuous, hx,
    hF.comp hc.contDiffOn (fun x hx => hx), ?_⟩
  intro x hxU hxH
  have := hE (x * g) hxU (UH_mul hxH hg)
  show σ x (σ g v) = F (x * g)
  rw [← this]
  show σ x (σ g v) = σ (x * g) v
  rw [hσ.1.2 x hxH g hg]
  rfl
end Rep
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceA2
section PieceA3
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Rep
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx k r → (H →L[ℂ] H)}
end Rep
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceA3
section PieceR
section PartRP
open Matrix
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section aux
variable {k r : ℕ}
def rp_Mid (k r : ℕ) (i : Fin (2 * r + k + 1)) : Prop := r ≤ i.val ∧ i.val < r + k
def rp_ι (k r : ℕ) (i : Fin k) : Fin (2 * r + k + 1) := ⟨r + i.val, by have := i.2; omega⟩
def rp_blk (k r : ℕ) (m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => m (rp_ι k r i) (rp_ι k r j)
def rp_Std (k r : ℕ) (m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Prop :=
  ∀ i, ¬ rp_Mid k r i → (∀ j, m i j = if i = j then 1 else 0) ∧ (∀ j, m j i = if j = i then 1 else 0)
end aux
end Formalism.MainNotions.LowestKTypeMultiplicity
end PartRP
end PieceR
section PieceB1
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
def InA (k r : ℕ) (X : Mx k r) : Prop :=
  (∀ (a : Fin r) (i : Fin (2 * r + k + 1)), a.val ≤ i.val → X i (eI k r a) = 0) ∧
    ∀ i j : Fin (2 * r + k + 1), r ≤ j.val → j.val ≤ r + k → r ≤ i.val → X i j = 0
def InLieN (k r : ℕ) (X : Mx k r) : Prop := InLieHpk k r X ∧ InA k r X
theorem unrealify_add (x y : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) :
    unrealify (x + y) = unrealify x + unrealify y := by
  ext i j
  apply Complex.ext <;> simp [unrealify]
theorem unrealify_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) :
    unrealify (c • x) = (c : ℂ) • unrealify x := by
  ext i j
  apply Complex.ext <;> simp [unrealify]
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceB1
section PieceB2
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
def unrealL (k r : ℕ) : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool) →ₗ[ℝ] Mx k r where
  toFun := unrealify
  map_add' := unrealify_add
  map_smul' := by
    intro c x
    rw [unrealify_smul]
    exact Complex.coe_smul c _
instance (S : Set (Mx k r)) (κ : ENNReal) : SFinite (haarLie S κ) := by
  unfold haarLie
  infer_instance
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceB2
section PieceB3
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
abbrev Q4 (k r : ℕ) := (Mt k r × Mt k r) × (Mt k r × Mt k r)
def S4 (z z' : Fin (2 * r + k + 1) → ℂ) : Set (Q4 k r) :=
  {q | Matrix.of q.1.1 ∈ UWset k r z ∧ Matrix.of q.1.2 ∈ Nset k r ∧ Matrix.of q.2.1 ∈ UWset k r z' ∧
    Matrix.of q.2.2 ∈ Nset k r}
section Integrand
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
def integrand (z z' : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (π' : Mx k r → (Wq →L[ℂ] Wq))
    (F : Mx k r → (Wq →L[ℂ] Wp)) (g : Mx k r) (p : Q4 k r) : Wq →L[ℂ] Wp :=
  (psi k r z c (Matrix.of p.1.2) * star (psi k r z' c (Matrix.of p.2.2))) •
    ((π (Matrix.of p.1.1)).comp
      ((F ((Matrix.of p.1.1)⁻¹ * (Matrix.of p.1.2)⁻¹ * g * Matrix.of p.2.2 * Matrix.of p.2.1)).comp
        (π' (Matrix.of p.2.1)⁻¹)))
end Integrand
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceB3
section PieceB4
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
def Om (z z' : Fin (2 * r + k + 1) → ℂ) : Set ((Fin r → ℂ) × ℂ) :=
  {p | (∀ i, p.1 i ≠ 0) ∧ Tz k r z * Tz k r z' < Complex.normSq p.2}
instance instOMS : OpensMeasurableSpace (((Fin r → ℂ) × ℂ) × Q4 k r) := by
  have h1 : SecondCountableTopology (Q4 k r) := inferInstance
  have h2 : SecondCountableTopology ((Fin r → ℂ) × ℂ) := inferInstance
  have h3 : OpensMeasurableSpace (Q4 k r) := inferInstance
  have h4 : OpensMeasurableSpace ((Fin r → ℂ) × ℂ) := inferInstance
  exact Prod.opensMeasurableSpace
section Gen
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq]
  [NormedSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def Ibc (z z' : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (π' : Mx k r → (Wq →L[ℂ] Wq))
    (F : Mx k r → (Wq →L[ℂ] Wp)) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (y : ((Fin r → ℂ) × ℂ) × Q4 k r) : Wq →L[ℂ] Wp :=
  integrand z z' c π π' F (bigCell k r y.1.1 (μsec y.1.2)) y.2
end Gen
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceB4
section PieceC1
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
section Shift
variable {n : ℕ}
end Shift
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceC1
section PieceC2
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
def UnitDich (D : D7) (Ch Cg Cq : ℝ) : Prop :=
  ∀ (L : LocBessel D.R.k D.R.rS) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (ka b κ : ℝ) (p : ℕ),
    (κ = 1 ∨ κ = ka) → LocOk0 D Ch Cg L L.lam ka b κ → Formalism.MainNotions.OnePlaceEstimates.GapAndSizeRange D Cg Cq L p →
    IsSection D.R.k D.R.rS L.z L.z' μsec →
    ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ, ∑ s, |(ν s : ℝ)| ≤ ((D.R.rS + 1) * p : ℕ) →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ' : Mx D.R.k D.R.rS → (H →L[ℂ] H)), IsDSHpk D.R.k D.R.rS L.ε (L.lam + fun a => (ν a : ℝ)) σ' →
    ∀ f' : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp), IsKFinCoefH σ' f' →
      (∃ q : (Fin D.R.rS → ℂ) × ℂ, Formalism.MainNotions.OnePlaceEstimates.InBig L q ∧ L.J f' (bigCell D.R.k D.R.rS q.1 (μsec q.2)) ≠ 0) →
      ∃ f'' : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp), IsKFinCoefH σ' f'' ∧ jNorm2 L f'' μsec ≠ 0 ∧ jNorm2 L f'' μsec ≠ ⊤
structure DSPk {k r : ℕ} (L : LocBessel k r) where
  H : Type
  [i1 : NormedAddCommGroup H]
  [i2 : InnerProductSpace ℂ H]
  [i3 : CompleteSpace H]
  σ : Mx k r → (H →L[ℂ] H)
  f : Mx k r → (L.Wq →L[ℂ] L.Wp)
attribute [instance] DSPk.i1 DSPk.i2 DSPk.i3
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceC2
section PieceL0
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
def QuotRightInv : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μG μS νq : Measure (Mt k r)), inWb k r z → 0 < Tz k r z →
    IsHaarOn (UH (Hpk k r)) μG → IsHaarOn (Sset k r z) μS → IsQuotMeas μG μS νq →
    ∀ κ ∈ UH (Hpk k r), ∀ F : Mt k r → ENNReal, Measurable F →
      (∀ s ∈ Sset k r z, ∀ x : Mt k r, Matrix.of x ∈ UH (Hpk k r) → F (fun i j => (s * Matrix.of x) i j) = F x) →
      ∫⁻ x, F (fun i j => (Matrix.of x * κ) i j) ∂νq = ∫⁻ x, F x ∂νq
def LALeftS : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), inWb k r z → ∀ s ∈ Sset k r z, ∀ g ∈ UH (Hpk k r), ∀ a : Fin (r + 1),
    lA k r z (s * g) a = lA k r z g a
def LARightK : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ),
    ∀ κ ∈ UH (Hpk k r) ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set _), ∀ g ∈ UH (Hpk k r), ∀ a : Fin (r + 1),
      lA k r z (g * κ) a = lA k r z g a
def DSConjK : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (κ : Matrix (Fin n) (Fin n) ℂ), κ ∈ Formalism.REAL.Kset ε →
    IsDS ε lam σ → IsDS ε lam (fun g => σ (κ⁻¹ * g * κ))
def KFinSmooth : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)), IsHCParam lam → IsDSHpk k r ε lam σ →
    ∀ v : H, IsKFinHpk (k := k) (r := r) σ v → v ∈ smoothVecs (k := k) (r := r) σ
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL0
section PieceL1
open MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.MainNotions.BridgeCSchur
section Avg
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {μ : Measure G} {ρ : G → (V →L[ℂ] V)}
end Avg
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL1
section PieceL2
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL2
section PieceL3
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
section KP
variable {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r}
def kp (P : Mx k r) (κ : Formalism.REAL.KG ε) : Mx k r := P⁻¹ * Formalism.REAL.toMK κ * P
instance : (Formalism.REAL.muK ε).IsInvInvariant := ⟨(Formalism.REAL.compact_haar_holds _ ε).2.2.2⟩
instance : IsProbabilityMeasure (Formalism.REAL.muK ε) := (Formalism.REAL.compact_haar_holds _ ε).1
end KP
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL3
section PieceL4
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
section KInv
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r} {σ : Mx k r → (H →L[ℂ] H)}
def rhoS (P : Mx k r) (σ : Mx k r → (H →L[ℂ] H)) (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (hst : IsKStableOn ε (fun g => σ (P⁻¹ * g * P)) S) (κ : Formalism.REAL.KG ε) : S →L[ℂ] S :=
  LinearMap.toContinuousLinearMap ((σ (kp P κ)).toLinearMap.restrict (fun v hv => hst _ κ.2 v hv))
def Tx {z : Fin (2 * r + k + 1) → ℂ} {ψ : Mx k r → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {B : H → Wp}
    (hσ : IsURepOn (UH (Hpk k r)) σ) (hB : IsBesselMapSm z ψ σ π B) (S : Submodule ℂ H)
    (hsm : ∀ u ∈ S, IsSmoothVec (k := k) (r := r) σ u) (x : Mx k r) (hx : x ∈ UH (Hpk k r)) : S →ₗ[ℂ] Wp where
  toFun u := B (σ x u)
  map_add' u v := by
    show B (σ x ((u : H) + v)) = _
    rw [map_add]
    exact hB.1 _ (smooth_orbit hσ (hsm u u.2) hx) _ (smooth_orbit hσ (hsm v v.2) hx)
  map_smul' c u := by
    show B (σ x (c • (u : H))) = _
    rw [map_smul]
    exact hB.2.1 c _ (smooth_orbit hσ (hsm u u.2) hx)
def Fu (σ : Mx k r → (H →L[ℂ] H)) (z : Fin (2 * r + k + 1) → ℂ) (B : H → Wp) (Φ : (Fin (r + 1) → ℝ) → ENNReal) (u : H)
    (x : Mt k r) : ENNReal :=
  Φ (fun a => lA k r z (Matrix.of x) a) *
    ENNReal.ofReal (Set.indicator {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} (fun x => ‖B (σ (Matrix.of x) u)‖) x) ^ 2
end KInv
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL4
section PieceL5
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
section KInv
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r} {σ : Mx k r → (H →L[ℂ] H)}
end KInv
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL5
section PieceL6
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Sm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mx k r → (H →L[ℂ] H)}
end Sm
section Cay
variable {ε : Fin (2 * r + k + 1) → Bool} {P P' : Mx k r}
end Cay
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL6
section PieceL7
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.BasicNotions
def HCFdeg : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool), ∃ c : ℝ, 0 < c ∧
    ∀ (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsHCParam lam → IsDS ε lam σ →
      IsFdeg (Formalism.REAL.muG ε) σ (c * fdegHC lam)
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL7
section PieceL8
open Matrix
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL8
section PieceL9
open Matrix
open scoped InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
section KT
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end KT
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL9
section PieceL10
open Matrix
noncomputable section
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
def PA (k r : ℕ) (a : ℕ) : Submodule ℂ (Fin (2 * r + k + 1) → ℂ) where
  carrier := {v | ∀ i : Fin (2 * r + k + 1), a ≤ i.val → v i = 0}
  add_mem' := by intro u v hu hv i hi; simp [hu i hi, hv i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by intro c v hv i hi; simp [hv i hi]
end Formalism.MainNotions.LowestKTypeMultiplicity
end
end PieceL10
section PieceZ
namespace Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.BasicNotions
end Formalism.MainNotions.LowestKTypeMultiplicity
end PieceZ


