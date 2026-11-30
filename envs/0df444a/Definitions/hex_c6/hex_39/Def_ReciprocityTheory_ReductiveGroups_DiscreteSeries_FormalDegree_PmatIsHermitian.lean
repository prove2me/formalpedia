-- Prove2me | Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:33:43.32408+00:00
-- url     : https://prove2.me/theorems/c6391efc-18eb-4b35-86c8-a2bda3dc0b00
-- title:
--   Pmat Is Hermitian
-- statement:
--   Definitions and structural lemmas for Pmat Is Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PmatIsHermitian.lean

import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedEmbeddingToM
import Definitions.hex_1b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsStatement
import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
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
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
def dk (ε : Fin n → Bool) : Measure (KG ε) := (muK ε Set.univ)⁻¹ • muK ε
abbrev PCoord (ε : Fin n → Bool) : Type := {ab : Fin n × Fin n // ab.2 < ab.1 ∧ ε ab.1 ≠ ε ab.2}
def pmat {ε : Fin n → Bool} (z : PCoord ε → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun a b =>
  if h : b < a ∧ ε a ≠ ε b then z ⟨(a, b), h⟩
  else if h' : a < b ∧ ε b ≠ ε a then star (z ⟨(b, a), h'⟩) else 0
theorem pmat_isHermitian {ε : Fin n → Bool} (z : PCoord ε → ℂ) : (pmat z).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simp only [pmat]
  by_cases h1 : b < a ∧ ε a ≠ ε b
  · have hn : ¬ (a < b ∧ ε b ≠ ε a) := fun h => absurd h.1 (not_lt.2 h1.1.le)
    simp only [dif_neg hn, dif_pos h1, star_star]
  · by_cases h2 : a < b ∧ ε b ≠ ε a
    · simp only [dif_pos h2, dif_neg h1]
    · simp only [dif_neg h1, dif_neg h2, star_zero]
def pev {ε : Fin n → Bool} (z : PCoord ε → ℂ) : Fin n → ℝ := (pmat_isHermitian z).eigenvalues
def shc (u : ℝ) : ℝ := if u = 0 then 1 else Real.sinh u / u
def Jac {ε : Fin n → Bool} (z : PCoord ε → ℂ) : ℝ :=
  ∏ a : Fin n, ∏ b ∈ univ.filter (fun b : Fin n => a < b), shc (pev z a - pev z b)
def Del (A : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : ℂ :=
  if h : i ≤ n then (A.submatrix (Fin.castLE h) (Fin.castLE h)).det else 0
def sCoef (lam : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i + 1 < n then lam ⟨i, by omega⟩ - lam ⟨i + 1, h⟩ + 1 else 0
def Fi (X : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : ℝ := Real.log (Del (NormedSpace.exp X) i).re
def Ph (lam : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i ∈ range (n - 1), sCoef lam i * Fi X (i + 1)
def Vi (X : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, if (b : ℕ) < i ∧ i ≤ (a : ℕ) then ‖X a b‖ ^ 2 else 0
def wab (lam : Fin n → ℝ) (a b : Fin n) : ℝ := lam b - lam a + ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)
def Qf {ε : Fin n → Bool} (lam : Fin n → ℝ) (z : PCoord ε → ℂ) : ℝ :=
  ∑ ab : PCoord ε, wab lam ab.1.1 ab.1.2 * ‖z ab‖ ^ 2
def rhoP {ε : Fin n → Bool} (z : PCoord ε → ℂ) : ℝ :=
  Real.sqrt (2 * (q0 ε : ℝ)) * Real.sqrt (hs (pmat z))
def PiW (ε : Fin n → Bool) (lam : Fin n → ℝ) : ℝ := ∏ ab : PCoord ε, Real.pi / wab lam ab.1.1 ab.1.2
def dimVlam (lam : Fin n → ℝ) : ℝ :=
  (∏ a : Fin n, ∏ b ∈ univ.filter (fun b : Fin n => a < b), |lam a - lam b|) /
    ∏ a : Fin n, ∏ b ∈ univ.filter (fun b : Fin n => a < b), (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ))
def lamAbs (lam : Fin n → ℝ) : ℝ := ⨆ a : Fin n, ⨆ b : Fin n, |lam a - lam b|
def cPQ (ε : Fin n → Bool) : ℝ :=
  (∏ i ∈ range n, (i.factorial : ℝ)) /
    (Real.pi ^ (pOf ε * qOf ε) * (∏ i ∈ range (pOf ε), (i.factorial : ℝ)) *
      ∏ i ∈ range (qOf ε), (i.factorial : ℝ))
def polarM {ε : Fin n → Bool} (kz : KG ε × (PCoord ε → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  toMK kz.1 * NormedSpace.exp (pmat kz.2)
def muPolarMat (ε : Fin n → Bool) : Measure (Fin n → Fin n → ℂ) :=
  Measure.map (β := Fin n → Fin n → ℂ) polarM
    ((dk ε).prod (volume.withDensity fun z : PCoord ε → ℂ => ENNReal.ofReal (Jac z)))
def muPolar (ε : Fin n → Bool) : Measure (UJ ε) :=
  Measure.comap (β := Fin n → Fin n → ℂ) (fun g : UJ ε => toM g) (muPolarMat ε)
def muCD (ε : Fin n → Bool) : Measure (Formalism.REAL.UJ ε) :=
  ENNReal.ofReal (cPQ ε) •
    Measure.comap (β := Fin n → Fin n → ℂ) (fun g : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat g) (muPolarMat ε)
def fF (ε : Fin n → Bool) (lam : Fin n → ℝ) {Λ : Fin n → ℝ} (T : KType ε Λ)
    (X : Matrix (Fin n) (Fin n) ℂ) : T.V →L[ℂ] T.V :=
  ((Module.finrank ℂ T.V : ℂ) / ((muK ε Set.univ).toReal : ℂ)) •
    ∫ k, ((Real.exp (-Ph lam (toMK k⁻¹ * X * toMK k)) : ℝ) : ℂ) • (T.op k * projW T * T.op k⁻¹) ∂(muK ε)
def hsOp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (A : V →L[ℂ] V) : ℝ :=
  ∑ i, ‖A (stdOrthonormalBasis ℂ V i)‖ ^ 2
structure FData (ε : Fin n → Bool) (lam : Fin n → ℝ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (T : KType ε (lowK ε lam)) (j : T.V →L[ℂ] H) : Prop where
  urep : IsURepOn (UJset ε) σ
  iso : ∀ v, ‖j v‖ = ‖v‖
  kequiv : ∀ (k : KG ε) (v : T.V), σ (toMK k) (j v) = j (T.op k v)
  formF : ∀ z : PCoord ε → ℂ,
    (ContinuousLinearMap.adjoint j).comp ((σ (NormedSpace.exp (pmat z))).comp j) = fF ε lam T (pmat z)
end ReciprocityTheory.ChartRestriction.DS


