-- Prove2me | Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:50:44.540908+00:00
-- url     : https://prove2.me/theorems/7606fa2c-11e7-4f0c-b530-3d14bab5f98f
-- title:
--   Integrable Of Continuous Circle Measure
-- statement:
--   Definitions and structural lemmas for Integrable Of Continuous Circle Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
namespace Formalism.MainNotions.flipTwoThree
section PA
open Formalism.BasicNotions NumberField Finset
section Use
open Formalism.HermitianLattices.TraceIntegrality Formalism.LogVandermondeBounds.flipTwoThree
def Z3bd {n : ℕ} (c : ℝ) (lam : Fin (n + 1) → ℤ) (nu : Fin n → ℤ) (logT : ℝ) : ℝ :=
  -(degZ lam nu : ℝ) * logT
    + c * ((n : ℝ) + 1) * Real.log (Wnum lam : ℝ) * (∑ i, ((min (len lam i) (B0 lam nu) : ℤ) : ℝ))
    + Real.log (weylDim lam)
end Use
end PA
section PB
open Formalism.BasicNotions NumberField Finset
def interlacingGapSum {N : ℕ} (lt : DomWeight N) (sg : DomWeight (N - 1)) : ℤ :=
  ∑ i : Fin (N - 1), (sg.w i - lt.w ⟨i.1 + 1, by omega⟩)
def leng {N : ℕ} (lt : DomWeight N) (i : Fin (N - 1)) : ℤ := lt.w ⟨i.1, by omega⟩ - lt.w ⟨i.1 + 1, by omega⟩
end PB
section PC
open Formalism.BasicNotions NumberField Finset
end PC
section PD
open Formalism.BasicNotions NumberField Finset
end PD
section PE
open Formalism.BasicNotions NumberField Finset
theorem b_N_lt (D : D7) {j : ℕ} (hj : j < D.R.m) : D.R.N j < D.R.N D.R.m :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj (Nat.succ_pos _)) _
def nuN (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (j : ℕ) : Fin (D.R.N j) → ℕ := fun i => ⌊nuLift D u τ j i⌋.toNat
end PE
section PF
open Formalism.BasicNotions NumberField Finset
def thicks (D : D7) : Finset D.what₂.Tau := by
  classical
  exact Finset.univ.filter (fun τ => IsThick D τ)
def Z1rhs (D : D7) (u : D.what₂.Word) (C2 L : ℝ) (i : ℕ) (s : D.what₂.LL →+* ℂ) : ℝ :=
  (∑ τ, (Real.log (hook (nuLift D u τ i)) - (absQ (nuLift D u τ i) : ℝ) * Real.log (D.gx.Om τ s))) +
    Real.log (thetaLocalFactorAtIndex D u i s ^ 2) +
    C2 * D.R.f * (D.R.m : ℝ) ^ 2 * (D.R.N (i + 1) : ℝ) ^ 2 *
      (L + Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))
end PF
section PG
open Formalism.BasicNotions NumberField Finset
def Prhs (D : D7) (u : D.what₂.Word) (CP L b' Sc eta : ℝ) : ℝ :=
  -(∑ t ∈ tops D, aT D u t * Real.log (Tu D u)) +
    CP * D.host.TT.card * b' * (Real.log (Tu D u) + D.R.N D.R.m * L) +
    CP * D.R.f * (eta + 3 * Sc + D.R.m * D.R.t) * (Real.log (Tu D u) + D.R.N D.R.m * L) +
    CP * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * L
end PG
section PH
open Formalism.BasicNotions NumberField Finset
def gDim (D : D7) (i : ℕ) : ℕ := D.R.f * D.R.N i * D.R.N (i + 1)
def toEuc (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (w : Gx D i → ℂ) : EuclideanSpace ℂ (Gx D i) :=
  WithLp.toLp 2 fun g => (((Real.sqrt (Real.pi * D.gx.Om g.1 s))⁻¹ : ℝ) : ℂ) * w g
def DiffNorm (D : D7) : Prop :=
  ∀ β : D.host.E, β ≠ 0 →
    (∀ a : 𝓞 D.host.E, ∃ n : ℤ, Algebra.trace ℚ D.host.E (β * (a : D.host.E)) = (n : ℚ)) →
    ((2 * D.host.v) ^ D.R.f)⁻¹ ≤ ∏ τ : D.what₂.Tau, ‖D.host.emb (plc D τ) β‖
def SupUnfold (D : D7) : Prop :=
  ∀ (i : ℕ) (s : D.what₂.LL →+* ℂ) (T : Torus D i s) (Th : (Gx D i → ℂ) → ℂ), T.Admis Th → ∀ (B : ℝ),
    (∀ u, Summable (fun y : T.La => Real.exp (-Real.pi * Hq D i s (u + (y : Gx D i → ℂ)))) ∧
      ∑' y : T.La, Real.exp (-Real.pi * Hq D i s (u + (y : Gx D i → ℂ))) ≤ B) →
    ∀ z, dens D i s Th z ≤ 2 ^ gDim D i * B * T.l2Sq Th
end PH
section PI
open Formalism.BasicNotions NumberField Finset
end PI
section Z2
open Formalism.BasicNotions
end Z2
section Z56a
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
def colAbs (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) : ℝ :=
  ∑ i ∈ Finset.range D.R.k, (lamCol D u τ i : ℝ)
def colAbsP (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) : ℝ :=
  ∑ i ∈ Finset.range D.R.k, ((lamCol D u τ i : ℝ) - (lamCol D u τ (D.R.k - 1) : ℝ))
def firstColumnSpread (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) : ℝ :=
  (lamCol D u τ 0 : ℝ) - (lamCol D u τ (D.R.k - 1) : ℝ)
end Z56a
section Z56
open Formalism.BasicNotions NumberField
open Formalism.HermitianLattices.TraceIntegrality (Numbers wt plus MeanSquareWeightBound)
def SlopeLow (D : D7) (u : D.what₂.Word) : Prop :=
  -(∑ τ, colAbs D u τ / D.R.k * Real.log (Tu D u)) -
      ∑ τ, (colAbsP D u τ * Real.log D.R.k + (D.R.k : ℝ) ^ 2 * Real.log (firstColumnSpread D u τ + D.R.k)) ≤
    ((D.fm u).lat 0).mu
def SlopeMax (D : D7) (u : D.what₂.Word) (C5 : ℝ) : Prop :=
  ((D.fm u).lat 0).muMax ≤
    ∑ τ, (colAbsP D u τ * (C5 * Real.log (D.R.k * D.host.v)) +
      (D.R.k : ℝ) ^ 2 * Real.log (firstColumnSpread D u τ + D.R.k) +
      |(lamCol D u τ (D.R.k - 1) : ℝ)| * Real.log (Tu D u))
def SlopeLowerOpenPart (D : D7) : Prop := ∀ u, ColVal D u → SlopeLow D u
def SlopeMaxOpenPart (D : D7) (C5 : ℝ) : Prop := ∀ u, ColVal D u → SlopeMax D u C5
def FamilySlopeLowerOpenPart {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop := fam0 Fm SlopeLowerOpenPart
def FamilySlopeMaxOpenPart {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C5 : ℝ) : Prop := fam0 Fm fun D => SlopeMaxOpenPart D C5
end Z56
section Ms
open Formalism.BasicNotions NumberField
def msBound (D : D7) (u : D.what₂.Word) (C₀ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (2 * D.R.f * Real.log (C₀ * (C₀ * D.R.f * (n : ℝ) ^ 2 * D.host.v ^ 2 * (Tu D u : ℝ) ^ 2))) +
    4 * D.R.f * n * ((n : ℝ) + 1) * (Real.log (C₀ * D.R.f * (n : ℝ) ^ 2 * D.host.v ^ 2 * (Tu D u : ℝ) ^ 2) / 2) +
    2 * D.R.f * (n : ℝ) ^ 2 * (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))
def MsCount (D : D7) (C₀ : ℝ) : Prop :=
  ∀ u, ClsTie D u →
    (∀ i ≤ D.R.m, Real.log (Fintype.card ((D.mem u).C.cls i) : ℝ) ≤ msBound D u C₀ (D.R.N i)) ∧
    Real.log (Fintype.card (D.fm u).clsP : ℝ) ≤ msBound D u C₀ (D.R.N D.R.m - 1)
def MsCountF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C₀ : ℝ) : Prop := fam0 Fm fun D => MsCount D C₀
end Ms
section Z1a
open Formalism.BasicNotions NumberField
def jetN (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (cf : (Gx D i →₀ ℕ) → ℂ) (n : D.what₂.Tau → ℕ)
    (E : Finset (Gx D i →₀ ℕ)) : ℝ :=
  (∑ e ∈ E, (e.prod fun _ k => (k.factorial : ℝ)) * ‖cf e‖ ^ 2) * ∏ τ, D.gx.Om τ s ^ n τ
def JetInt (D : D7) : Prop :=
  ∀ (i : ℕ) (s : D.what₂.LL →+* ℂ) (Th : (Gx D i → ℂ) → ℂ) (cf : (Gx D i →₀ ℕ) → ℂ) (S2 : ℝ),
    (∀ z, HasSum (fun e => cf e * e.prod fun g k => z g ^ k) (Th z)) → (∀ z, dens D i s Th z ≤ S2) →
    ∀ (n : D.what₂.Tau → ℕ) (E : Finset (Gx D i →₀ ℕ)),
      (∀ e ∈ E, ∀ τ, ∑ ac : Fin (D.R.N i) × Fin (D.R.N (i + 1)), e (τ, ac) = n τ) →
      jetN D i s cf n E *
          ∏ τ, ((1 + (if n τ = 0 then (1 : ℝ) else min 1 (((D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) / n τ))) ^
            (n τ + D.R.N i * D.R.N (i + 1)))⁻¹ ≤
        S2 * ∏ τ, ((if n τ = 0 then (1 : ℝ) else min 1 (((D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) / n τ)) ^
            (D.R.N i * D.R.N (i + 1)))⁻¹
def jetF (D : D7) (i : ℕ) (n : D.what₂.Tau → ℕ) : ℝ :=
  ∏ τ, (2 * Real.exp 1 * max 1 ((n τ : ℝ) / ((D.R.N i * D.R.N (i + 1) : ℕ) : ℝ))) ^ (D.R.N i * D.R.N (i + 1))
def supB (D : D7) (u : D.what₂.Word) (Cd : ℝ) (i : ℕ) (s : D.what₂.LL →+* ℂ) : ℝ :=
  Real.exp (Cd * D.R.f *
      ((D.R.m : ℝ) ^ 2 * D.R.N (i + 1) + (D.R.N i : ℝ) * D.R.N (i + 1)) *
      (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1))) *
      ((4 : ℝ) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) *
      (2 + 8 * ((D.R.f * D.R.N i * D.R.N (i + 1) : ℕ) : ℝ) * D.host.v) ^ (D.R.f * D.R.N i * D.R.N (i + 1)) *
      thetaLocalFactorAtIndex D u i s ^ 2)
def blockB (D : D7) (u : D.what₂.Word) (Cd : ℝ) (i : ℕ) (s : D.what₂.LL →+* ℂ) (n : D.what₂.Tau → ℕ) : ℝ :=
  max (∏ τ, hook (nuLift D u τ i)) 0 * (supB D u Cd i s * jetF D i n * (∏ τ, D.gx.Om τ s ^ n τ)⁻¹)
end Z1a
section Z1b
open Formalism.BasicNotions NumberField
end Z1b
section continuousCocycles
open Formalism.BasicNotions NumberField
def lBl (D : D7) (u : D.what₂.Word) (i : ℕ) (s : D.what₂.LL →+* ℂ) (n : D.what₂.Tau → ℕ) : ℝ :=
  ∑ τ, (Real.log (hook (nuLift D u τ i)) - n τ * Real.log (D.gx.Om τ s))
def logSupBoundLevelFree (D : D7) (u : D.what₂.Word) (i : ℕ) (s : D.what₂.LL →+* ℂ) : ℝ :=
  ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) * Real.log 4 +
    ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) *
      Real.log (2 + 8 * ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1)) * D.host.v) +
    Real.log (thetaLocalFactorAtIndex D u i s ^ 2)
def lJ (D : D7) (i : ℕ) (n : D.what₂.Tau → ℕ) : ℝ :=
  ∑ τ, ((D.R.N i : ℝ) * D.R.N (i + 1)) *
    Real.log (2 * Real.exp 1 * max 1 ((n τ : ℝ) / ((D.R.N i : ℝ) * D.R.N (i + 1))))
def JetIntF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop := ∀ (x : ℝ) (i : Fm.Ix x), JetInt (Fm.D x i)
end continuousCocycles
section JI
open Formalism.BasicNotions NumberField
def GaussBessel : Prop :=
  ∀ (ι : Type) [Fintype ι] (ε : ι → ℝ) (F : (ι → ℂ) → ℂ) (c : (ι →₀ ℕ) → ℂ) (S2 : ℝ),
    (∀ g, 0 < ε g) → (∀ z, HasSum (fun e => c e * e.prod fun g k => z g ^ k) (F z)) →
    (∀ z, ‖F z‖ ^ 2 * Real.exp (-∑ g, ‖z g‖ ^ 2) ≤ S2) →
    ∀ E : Finset (ι →₀ ℕ),
      ∑ e ∈ E, ‖c e‖ ^ 2 * ∏ g, (((e g).factorial : ℝ) * ((1 + ε g) ^ (e g + 1))⁻¹) ≤ S2 * ∏ g, (ε g)⁻¹
end JI
section JG
open MeasureTheory
def PolyBessel : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : (ι → ℂ) → ℂ) (c : (ι →₀ ℕ) → ℂ) (B : ℝ) (z : ι → ℂ),
    (∀ w, HasSum (fun e => c e * e.prod fun g k => w g ^ k) (F w)) →
    (∀ w, (∀ g, ‖w g‖ = ‖z g‖) → ‖F w‖ ^ 2 ≤ B) →
    ∀ E : Finset (ι →₀ ℕ), ∑ e ∈ E, ‖c e‖ ^ 2 * ∏ g, ‖z g‖ ^ (2 * e g) ≤ B
end JG
section GrowthPolynomialOperator
open MeasureTheory Complex
def mu1 : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
instance : IsProbabilityMeasure mu1 := ⟨by
  unfold mu1
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top⟩
def E1 (k : ℤ) (t : ℝ) : ℂ := cexp ((((k : ℝ) * t : ℝ) : ℂ) * I)
end GrowthPolynomialOperator
section HilbertSchmidtNorm
open MeasureTheory Complex
variable {ι : Type} [Fintype ι]
def muT (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => mu1
instance : IsProbabilityMeasure (muT ι) := by unfold muT; infer_instance
def chi (e : ι →₀ ℕ) (θ : ι → ℝ) : ℂ := ∏ g, E1 (e g) (θ g)
end HilbertSchmidtNorm
section PB3
open MeasureTheory Complex
end PB3
section Z1d
open Formalism.BasicNotions
end Z1d
section UF
open Formalism.BasicNotions NumberField MeasureTheory
instance dz_inv (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) : (dz D i s).IsAddLeftInvariant := by
  unfold dz; infer_instance
instance dz_vadd (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (T : Torus D i s) :
    VAddInvariantMeasure T.La (Gx D i → ℂ) (dz D i s) :=
  ⟨fun c A _ => measure_preimage_add (dz D i s) (c : Gx D i → ℂ) A⟩
end UF
section MV1
open Formalism.BasicNotions NumberField MeasureTheory Complex
end MV1
section MV2
open Formalism.BasicNotions NumberField MeasureTheory Complex
def rho (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) (w : Gx D i → ℂ) : ℝ :=
  2 ^ Fintype.card (Gx D i) * Real.exp (-(2 * Real.pi) * Hq D i s w)
instance dz_sfinite (D : D7) (i : ℕ) (s : D.what₂.LL →+* ℂ) : SFinite (dz D i s) := by
  unfold dz; infer_instance
end MV2
section crystallineCocycles
open Formalism.BasicNotions
end crystallineCocycles
section PJ
open Formalism.BasicNotions NumberField
def Open (D : D7) (C₀ C5 : ℝ) : Prop :=
  MsCount D C₀ ∧ PointsLemma D ∧ SlopeLowerOpenPart D ∧ SlopeMaxOpenPart D C5
def OpenF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C₀ C5 : ℝ) : Prop :=
  MsCountF Fm C₀ ∧ ConclusionF3 Fm ∧ FamilySlopeLowerOpenPart Fm ∧ FamilySlopeMaxOpenPart Fm C5
end PJ
end Formalism.MainNotions.flipTwoThree


