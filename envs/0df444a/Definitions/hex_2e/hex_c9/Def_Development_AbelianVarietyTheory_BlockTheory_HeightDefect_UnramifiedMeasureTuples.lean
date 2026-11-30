-- Prove2me | Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
-- name    : Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:03:35.654207+00:00
-- url     : https://prove2.me/theorems/2ec9de67-48c7-5405-9267-2a57caefc826
-- title:
--   Unramified Measure Tuples
-- statement:
--   Definitions and structural lemmas for Unramified Measure Tuples, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/UnramifiedMeasureTuples.lean

import Mathlib
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.BasicNotions Formalism.L2.Theta IsDedekindDomain NumberField
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples
theorem inv_lower_mem {O : Type} [CommRing O] (I : Ideal O) (r d : ℕ) (h : GL (Fin (r + d)) O)
    (hh : ∀ i k : Fin (r + d), r ≤ i.1 → k.1 < r → (h : Matrix _ _ O) i k ∈ I) :
    ∀ i k : Fin (r + d), r ≤ i.1 → k.1 < r → ((h⁻¹ : GL (Fin (r + d)) O) : Matrix _ _ O) i k ∈ I := by
  intro i k hi hk
  let π := Ideal.Quotient.mk I
  let g : GL (Fin (r + d)) (O ⧸ I) := Matrix.GeneralLinearGroup.map π h
  let b : Fin (r + d) → ℕ := fun a => if r ≤ a.1 then 1 else 0
  have hg : Matrix.BlockTriangular (g : Matrix (Fin (r + d)) (Fin (r + d)) (O ⧸ I)) b := by
    intro a c hac
    have h1 : r ≤ a.1 := by
      by_contra h1
      simp [b, h1] at hac
    have h2 : c.1 < r := by
      by_contra h2
      have h2' : r ≤ c.1 := not_lt.mp h2
      simp [b, h1, h2'] at hac
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hh a c h1 h2)
  letI : Invertible (g : Matrix (Fin (r + d)) (Fin (r + d)) (O ⧸ I)) := g.invertible
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular hg
  have hb : b k < b i := by
    have : ¬ r ≤ k.1 := not_le.mpr hk
    simp [b, hi, this]
  have h0 := hinv hb
  rw [← Matrix.GeneralLinearGroup.coe_inv, ← map_inv] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.mp h0
def parahoric {O : Type} [CommRing O] (I : Ideal O) (r d : ℕ) : Subgroup (GL (Fin (r + d)) O) where
  carrier := {h : GL (Fin (r + d)) O | ∀ i k : Fin (r + d), r ≤ i.1 → k.1 < r →
    (h : Matrix (Fin (r + d)) (Fin (r + d)) O) i k ∈ I}
  one_mem' := by
    intro i k hi hk
    have : i ≠ k := fun e => by subst e; omega
    simp [Matrix.one_apply_ne this]
  mul_mem' := by
    intro a c ha hc i k hi hk
    rw [Units.val_mul, Matrix.mul_apply]
    refine I.sum_mem fun l _ => ?_
    by_cases hl : l.1 < r
    · exact I.mul_mem_right _ (ha i l hi hl)
    · exact I.mul_mem_left _ (hc l k (not_lt.mp hl) hk)
  inv_mem' := fun {h} hh => inv_lower_mem I r d h hh
def localIndex {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (r d : ℕ) : ℕ :=
  (parahoric (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F)) r d).index
def indexValue (q : ℝ) (r d : ℕ) : ℝ :=
  q ^ (r * d) * (∏ i ∈ Finset.Icc 1 (r + d), (1 - (q ^ i)⁻¹)) /
    ((∏ i ∈ Finset.Icc 1 r, (1 - (q ^ i)⁻¹)) * ∏ i ∈ Finset.Icc 1 d, (1 - (q ^ i)⁻¹))
def IndexFormula : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (r d : ℕ),
    (localIndex v r d : ℝ) = indexValue (Ideal.absNorm v.asIdeal : ℝ) r d
def compAt (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) (x : AE D) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv D.host.F v ⊗[D.host.F] D.host.E :=
  Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F v) (AlgHom.id D.host.F D.host.E) (finPart D x)
def IsUnramifiedAt (D : D7) (χ : (AE D)ˣ →* Circle) (v : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → finPart D (x : AE D) ∈ intAE D →
    finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D → (∀ v', v' ≠ v → compAt D v' (x : AE D) = 1) → χ x = 1
variable {D : D7} {X : ThetaX D}
def twistChar (T : ThetaTied D X) (μ : D.what₂.Tup) (i : ℕ) : (AE D)ˣ →* Circle :=
  T.eChr (X.chrOf μ i * (X.chrOf D.what₂.mu0 i)⁻¹)
def ramPlaces (T : ThetaTied D X) (μ : D.what₂.Tup) : Set (HeightOneSpectrum (𝓞 D.host.F)) :=
  {v | ∃ i, 1 ≤ i ∧ i ≤ D.R.m ∧ ¬ IsUnramifiedAt D (twistChar T μ i) v}
def IsSplit (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) : Prop :=
  ∃ P P' : HeightOneSpectrum (𝓞 D.host.E), P ≠ P' ∧
    P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = v.asIdeal ∧
    P'.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = v.asIdeal
def MeasFactor (T : ThetaTied D X) : Prop :=
  ∀ μ : D.what₂.Tup, ∃ S : Finset (HeightOneSpectrum (𝓞 D.host.F)), (↑S : Set _) = ramPlaces T μ ∧
    ∀ j, j ≤ D.R.m → X.mY μ j = ∏ v ∈ S, (localIndex v D.R.r (j * D.R.t) : ℝ)
def PlacesTied (T : ThetaTied D X) (XD : DivX D) : Prop :=
  ∀ μ : D.what₂.Tup, ∃ e : XD.QPl μ ≃ ramPlaces T μ, ∀ x, XD.qv μ x = Ideal.absNorm (e x).1.asIdeal
def MeasFactorAbstract (X : ThetaX D) (XD : DivX D) : Prop :=
  ∀ (μ : D.what₂.Tup) (j : ℕ), j ≤ D.R.m →
    X.mY μ j = ∏ x : XD.QPl μ, indexValue (XD.qv μ x : ℝ) D.R.r (j * D.R.t)
structure MeasTupleTied (T : ThetaTied D X) (XD : DivX D) : Prop where

  split : ∀ μ, ∀ v ∈ ramPlaces T μ, IsSplit D v

  places : PlacesTied T XD

  factor : MeasFactor T
example : indexValue 2 1 1 = 3 := by
  simp [indexValue, Finset.prod_Icc_succ_top]
  norm_num
end GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples
end


