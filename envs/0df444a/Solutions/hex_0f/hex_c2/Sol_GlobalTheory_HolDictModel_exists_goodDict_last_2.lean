-- Prove2me | solution 2 for GlobalTheory.HolDictModel.exists_goodDict_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T08:15:29.701832+00:00
-- url     : https://prove2.me/submissions/b33a2e3c-ad0f-4b9c-90cf-b675006872ca

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_1d.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_AdelLeftInvAndContinuous
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolomorphicSectionSignatureOneOne
import Theorems.hex_59.hex_6c.Thm_GlobalTheory_HolDictModel_exists_goodDict
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_d8.Thm_GlobalTheory_CompactDS_exists_isDS_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDictModel
open GlobalTheory.HolDict
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member
variable {D : D7}
namespace GlobalTheory.HolDictModel
theorem _root_.solution (lam : Fin (D.sp.W D.R.m).rank → ℝ) (hl : Formalism.QuantumDeterminants.IsHCParam lam)
    (w : D.what₂.Tau → Fin (D.sp.W D.R.m).rank → ℤ) :
    ∃ (S : D.what₂.Tau → SPar) (M : DSModel (D.sp.W D.R.m) S) (θ : InfFam D) (n : ℕ)
      (X : Fin n → Data D.host.E (D.sp.W D.R.m).rank) (la : ∀ k, Wt (X k).Ψ _) (dict : _)
      (Kf : Subgroup (GA D (D.sp.W D.R.m))), HolShape M ∧ (∀ ρ, M.lam ρ = lam) ∧ 0 < n ∧
        3 ≤ (D.sp.W D.R.m).rank ∧ IsLevelK (D.sp.W D.R.m) (D.host.g 0 * D.host.g 1) Kf ∧
        GoodDict θ M w rfl X la dict (fun _ => 1) (fun _ => 1) Kf := by
  have hm := D.R.two_le_m
  have hj : 1 ≤ D.R.m ∧ D.R.m ≤ D.R.m := ⟨by omega, le_rfl⟩
  refine exists_goodDict _ hj lam hl ?_ w
  have e : (fun a : Fin (D.sp.W D.R.m).rank => decide ((a : ℕ) < (D.R.sigW D.R.m).1)) = fun _ => true := by
    funext a
    have h1 := a.2
    have h2 := D.sp.W_rank _ hj.1 hj.2
    have := D.R.m_add_three_le_k
    refine decide_eq_true ?_
    show (a : ℕ) < D.R.k + D.R.m - 1
    have h3 : (D.sp.W D.R.m).rank = D.R.k + D.R.m - 1 := h2
    omega
  rw [e]
  exact GlobalTheory.CompactDS.exists_isDS_const _ true _ hl
end GlobalTheory.HolDictModel
