-- Prove2me | Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:31:37.157409+00:00
-- url     : https://prove2.me/theorems/be9d1bdc-49d6-4a9d-b24c-cf194fc7c6cd
-- title:
--   Log Sup Sum Le Of Nonvanishing Det Limit
-- statement:
--   Definitions and structural lemmas for Log Sup Sum Le Of Nonvanishing Det Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LogSupSumLeOfNonvanishingDetLimit.lean

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
def lnN {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) : ℝ :=
  Real.log (Ideal.absNorm la.asIdeal : ℝ)
def vDiff (K : Type) [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Associates.mk la.asIdeal).count (Associates.mk (differentIdeal ℤ (𝓞 K))).factors
def InCodiff {K : Type} [Field K] [NumberField K] (x : K) : Prop :=
  ∀ a : 𝓞 K, ∃ z : ℤ, Algebra.trace ℚ K ((a : K) * x) = (z : ℚ)
section Poly
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {ι : Type}
def polyOf (φ : V →ₗ[K] K) (z : (ι →₀ ℕ) →₀ V) : MvPolynomial ι K :=
  z.sum fun β v => MvPolynomial.monomial β (φ v)
def detPoly {ρ : ℕ} (φ : Fin ρ → V →ₗ[K] K) (z : Fin ρ → (ι →₀ ℕ) →₀ V) : MvPolynomial ι K :=
  (Matrix.of fun i k => polyOf (φ i) (z k)).det
end Poly
section Arch
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
structure Herm (N2 : (K →+* ℂ) → V → ℝ) (dH : ℕ) where
  e : ∀ σ : K →+* ℂ, V →ₛₗ[σ] EuclideanSpace ℂ (Fin dH)
  norm_e : ∀ σ f, ‖e σ f‖ = N2 σ f
def Herm.OpLe {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ} (Hm : Herm N2 dH) (σ : K →+* ℂ) (φ : V →ₗ[K] K) (C : ℝ) : Prop :=
  ∃ a : EuclideanSpace ℂ (Fin dH), ‖a‖ ≤ C ∧ ∀ f, σ (φ f) = inner ℂ a (Hm.e σ f)
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
def Trans (M : Submodule (𝓞 K) V) {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ} (Hm : Herm N2 dH) (Ctr : ℝ) : Prop :=
  ∀ Λ : ℝ, 0 < Λ → (∀ f ∈ M, f ≠ 0 → Λ ^ 2 ≤ ∑ σ : K →+* ℂ, N2 σ f ^ 2) →
    ∃ (m : ℕ) (cf : Fin m → (V →ₗ[K] K)), Submodule.span K (Set.range cf) = ⊤ ∧
      (∀ j, ∀ f ∈ M, InCodiff (cf j f)) ∧ ∀ σ j, Hm.OpLe σ (cf j) (Ctr / Λ)
end Arch
section NF1
variable {K : Type} [Field K] [NumberField K]
end NF1
section NormalFormTwo
variable {K : Type} [Field K] [NumberField K]
end NormalFormTwo
section Det
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {ι : Type}
end Det
section Core
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
def GaussLe (M : Submodule (𝓞 K) V) {ρ : ℕ} (z : Fin ρ → (ι →₀ ℕ) →₀ V)
    (c : HeightOneSpectrum (𝓞 K) → ℝ) : Prop :=
  ∀ (la : HeightOneSpectrum (𝓞 K)) (φ : Fin ρ → V →ₗ[K] K), (∀ i, ∀ f ∈ M, la.valuation K (φ i f) ≤ 1) →
    ∀ β, (detPoly φ z).coeff β ≠ 0 → c la ≤ (vAdd la ((detPoly φ z).coeff β) : ℝ)
end Core
section GC
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
def gaussC (M : Submodule (𝓞 K) V) {ρ : ℕ} (z : Fin ρ → (ι →₀ ℕ) →₀ V) (la : HeightOneSpectrum (𝓞 K)) : ℕ :=
  sInf {n : ℕ | ∃ (φ : Fin ρ → V →ₗ[K] K) (β : ι →₀ ℕ), (∀ i, ∀ f ∈ M, la.valuation K (φ i f) ≤ 1) ∧
    (detPoly φ z).coeff β ≠ 0 ∧ vAdd la ((detPoly φ z).coeff β) = (n : ℤ)}
end GC
section Sum
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
end Sum
def TrDualVec : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E),
    Submodule.span ℝ (L : Set E) = ⊤ → ∀ Λ : ℝ, 0 < Λ → (∀ x ∈ L, x ≠ 0 → Λ ≤ ‖x‖) →
    ∀ B : ℝ, (finrank ℝ E : ℝ) / Λ < B →
    ∃ y : Fin (finrank ℝ E) → E, LinearIndependent ℝ y ∧
      (∀ j, ∀ x ∈ L, ∃ z : ℤ, inner ℝ x (y j) = (z : ℝ)) ∧ ∀ j, ‖y j‖ ≤ B
def TrTraceDual : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V] [Module K V] (ℓ : V →+ ℚ),
    ∃ cf : V →ₗ[K] K, ∀ f, Algebra.trace ℚ K (cf f) = ℓ f
def TrScale : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] (M : Submodule (𝓞 K) V), Submodule.span K (M : Set V) = ⊤ →
    ∀ f : V, ∃ m : ℤ, m ≠ 0 ∧ ((m : K) • f) ∈ M
section TrA
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
variable {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
def Herm.Conj (Hm : Herm N2 dH) : Prop :=
  ∀ (σ : K →+* ℂ) (f g : V),
    inner ℂ (Hm.e (ComplexEmbedding.conjugate σ) f) (Hm.e (ComplexEmbedding.conjugate σ) g) =
      star (inner ℂ (Hm.e σ f) (Hm.e σ g))
abbrev TrW (K : Type) [Field K] [NumberField K] (dH : ℕ) : Type := EuclideanSpace ℂ ((K →+* ℂ) × Fin dH)
def tr_iota (Hm : Herm N2 dH) : V →+ TrW K dH where
  toFun f := WithLp.toLp 2 (fun p => Hm.e p.1 f p.2)
  map_zero' := by ext p; simp
  map_add' f g := by ext p; simp
def tr_comp (y : TrW K dH) (σ : K →+* ℂ) : EuclideanSpace ℂ (Fin dH) := WithLp.toLp 2 (fun i => y (σ, i))
def tr_psi (Hm : Herm N2 dH) (y : TrW K dH) (σ : K →+* ℂ) (f : V) : ℂ := inner ℂ (tr_comp y σ) (Hm.e σ f)
end TrA
section TrB
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
variable {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
end TrB
section TrC
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
variable {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end TrC
section FiltrationBoundaryCriterion
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (n : ∀ w, G w → ℝ)
def Bd (w : W) (p : MvPolynomial ι R) (B : ℝ) : Prop :=
  ∃ c : (ι →₀ ℕ) →₀ G w, (∀ β, inc w (c β) = p.coeff β) ∧ ∑ β ∈ c.support, n w (c β) ≤ B
def wtIter (add : W → W → W) (wL wθ : W) : ℕ → W
  | 0 => wθ
  | m + 1 => add wL (wtIter add wL wθ m)
variable {inc n}
end FiltrationBoundaryCriterion
section AuxConj
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
variable {N2 : (K →+* ℂ) → V → ℝ} {dH : ℕ}
end AuxConj
section AuxMax
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
end AuxMax
section Packet
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
def SubMul (X : PJ D B P j) : Prop :=
  ∀ (σ : B.KO →+* ℂ) (w w' : WeightFamilies.Wt D j) (F : B.Cusp j w) (G : B.Cusp j w') (H : B.Cusp j (wadd w w')),
    X.inc _ H = X.inc w F * X.inc w' G → B.supN j _ σ H ≤ B.supN j w σ F * B.supN j w' σ G
def zPoly (X : PJ D B P j) {wL w0 : WeightFamilies.Wt D j} {N : ℕ} (w : Fin N → B.Cusp j wL)
    (al : Fin (WeightFamilies.dimY D j) → ℕ) (θ : B.Cusp j w0) :
    MvPolynomial (Fin (WeightFamilies.dimY D j + 1) × Fin N) X.Forms :=
  (∏ i : Fin (WeightFamilies.dimY D j), (∑ k, MvPolynomial.X (i.succ, k) * MvPolynomial.C (X.inc wL (w k))) ^ al i) *
    MvPolynomial.C (X.inc w0 θ)
end Packet
section GP
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (Pr : ∀ w, G w → Prop)
def Cf (w : W) (p : MvPolynomial ι R) : Prop :=
  ∃ c : (ι →₀ ℕ) →₀ G w, (∀ β, inc w (c β) = p.coeff β) ∧ ∀ β, Pr w (c β)
variable {inc Pr}
end GP
section GPPacket
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
end GPPacket
open Module
section Br
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {ι : Type}
end Br
section Final
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
end Final
end Formalism.MainNotions.Gaps.SizeBoundsAlt


