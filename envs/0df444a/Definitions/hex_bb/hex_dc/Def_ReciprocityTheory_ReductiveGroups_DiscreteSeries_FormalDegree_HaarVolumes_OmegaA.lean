-- Prove2me | Definitions.hex_bb.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:52:28.47505+00:00
-- url     : https://prove2.me/theorems/bbdc28a5-e82b-4c04-8d73-f932fdace9da
-- title:
--   Omega A
-- statement:
--   Definitions and structural lemmas for Omega A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaA.lean

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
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
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
theorem jpq_N_zero_om : Formalism.UG.Jpq N 0 = 1 := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · simp [Formalism.UG.Jpq, Matrix.one_apply]
    · exact j.elim0
  · exact i.elim0
theorem mem_lieU_zero_iff_om (X : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ) :
    X ∈ Formalism.BasicNotions.lieU N 0 ↔ Xᴴ = -X := by
  change Xᴴ * Formalism.UG.Jpq N 0 + Formalism.UG.Jpq N 0 * X = 0 ↔ _
  rw [jpq_N_zero_om, Matrix.mul_one, Matrix.one_mul, eq_neg_iff_add_eq_zero]
instance instBorelSpaceUnitaryLie : BorelSpace (Formalism.BasicNotions.lieU N 0) := ⟨rfl⟩
def complexifyLie : (Formalism.BasicNotions.lieU N 0 × Formalism.BasicNotions.lieU N 0) →ₗ[ℝ] ((Fin N ⊕ Fin 0) × (Fin N ⊕ Fin 0) → ℂ) where
  toFun ab := Formalism.BasicNotions.entries ((ab.1 : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ) +
    Complex.I • (ab.2 : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ))
  map_add' x y := by
    funext ij
    simp [Formalism.BasicNotions.entries]
    ring
  map_smul' c x := by
    funext ij
    simp [Formalism.BasicNotions.entries]
    ring
theorem complexifyLie_bijective : Function.Bijective (complexifyLie (N := N)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ h
    have hA' := (mem_lieU_zero_iff_om A).1 hA
    have hB' := (mem_lieU_zero_iff_om B).1 hB
    have h0 : A + Complex.I • B = 0 := by
      ext i j
      exact congrFun h (i, j)
    have h1 : -A + Complex.I • B = 0 := by
      have e := congrArg Matrix.conjTranspose h0
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA', hB', Matrix.conjTranspose_zero] at e
      have hI : star Complex.I = -Complex.I := Complex.conj_I
      rw [hI, neg_smul_neg] at e
      exact e
    have hA0 : A = 0 := by
      have e : (2 : ℂ) • A = 0 := by
        rw [two_smul]
        calc A + A = (A + Complex.I • B) - (-A + Complex.I • B) := by abel
          _ = 0 := by rw [h0, h1, sub_zero]
      exact (smul_eq_zero.1 e).resolve_left two_ne_zero
    have hB0 : B = 0 := by
      have e : Complex.I • B = 0 := by
        rw [hA0, zero_add] at h0
        exact h0
      exact (smul_eq_zero.1 e).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext hA0) (Subtype.ext hB0)
  · intro Z
    let M : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ := Matrix.of fun i j => Z (i, j)
    have hA : ((1 / 2 : ℝ) • (M - Mᴴ)) ∈ Formalism.BasicNotions.lieU N 0 := by
      rw [mem_lieU_zero_iff_om, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, star_trivial, ← smul_neg, neg_sub]
    have hs : star (-Complex.I / 2) = -(-Complex.I / 2) := by
      rw [star_div₀, star_neg]
      have hI : star Complex.I = -Complex.I := Complex.conj_I
      rw [hI]
      norm_num
      ring
    have hB : ((-Complex.I / 2) • (M + Mᴴ)) ∈ Formalism.BasicNotions.lieU N 0 := by
      rw [mem_lieU_zero_iff_om, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, add_comm Mᴴ M, hs, neg_smul]
    refine ⟨(⟨_, hA⟩, ⟨_, hB⟩), ?_⟩
    funext ij
    show ((1 / 2 : ℝ) • (M - Mᴴ) + Complex.I • ((-Complex.I / 2) • (M + Mᴴ))) ij.1 ij.2 = Z ij
    simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination (-(Z ij + star (Z (ij.2, ij.1))) / 2) * Complex.I_sq
def complexifyLieEquiv : (Formalism.BasicNotions.lieU N 0 × Formalism.BasicNotions.lieU N 0) ≃L[ℝ] ((Fin N ⊕ Fin 0) × (Fin N ⊕ Fin 0) → ℂ) :=
  haveI : FiniteDimensional ℝ (Formalism.BasicNotions.lieU N 0 × Formalism.BasicNotions.lieU N 0) := Module.Finite.prod
  (LinearEquiv.ofBijective complexifyLie complexifyLie_bijective).toContinuousLinearEquiv
instance instHaarUCoOm : (volume : Measure (UCo N)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
instance instHaarUCo2Om : (volume : Measure (UCo N × UCo N)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
theorem isClosed_unitaryLie :
    IsClosed (Formalism.BasicNotions.lieU N 0 : Set (Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ)) := by
  have hc : Continuous (fun X : Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ =>
      Xᴴ * Formalism.UG.Jpq N 0 + Formalism.UG.Jpq N 0 * X) :=
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_const).add
      (continuous_const.matrix_mul continuous_id)
  exact isClosed_eq hc continuous_const
instance instLocallyCompactSpaceUnitaryLie : LocallyCompactSpace (Formalism.BasicNotions.lieU N 0) :=
  haveI : LocallyCompactSpace (Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin N ⊕ Fin 0 → Fin N ⊕ Fin 0 → ℂ))
  isClosed_unitaryLie.isClosedEmbedding_subtypeVal.locallyCompactSpace
instance instSecondCountableTopologyUnitaryLie : SecondCountableTopology (Formalism.BasicNotions.lieU N 0) :=
  haveI : SecondCountableTopology (Matrix (Fin N ⊕ Fin 0) (Fin N ⊕ Fin 0) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin N ⊕ Fin 0 → Fin N ⊕ Fin 0 → ℂ))
  Topology.IsInducing.subtypeVal.secondCountableTopology
abbrev LoOm (N : ℕ) : Type := {ab : Fin N × Fin N // ab.2 < ab.1}
def gaussEOm (Z : (Fin N ⊕ Fin 0) × (Fin N ⊕ Fin 0) → ℂ) : ℝ := ∏ p, Real.exp (-1 * Complex.normSq (Z p))
def gaussUOm (x : UCo N) : ℝ :=
  (∏ a, Real.exp (-1 * x.1 a ^ 2)) * ∏ l, Real.exp (-2 * Complex.normSq (x.2 l))
end ReciprocityTheory.ChartRestriction.DS


