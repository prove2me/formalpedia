-- Prove2me | Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:53:38.819848+00:00
-- url     : https://prove2.me/theorems/17ea3253-f7e9-53da-bad1-11561fffe71a
-- title:
--   Casselman Strictly Dominant Example
-- statement:
--   Definitions and structural lemmas for Casselman Strictly Dominant Example, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/IwahoriFactorisation/StrictDominance/JointGeneralisedEigenvectors/CasselmanStrictlyDominantExample.lean

import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_44.hex_d5.Def_Formalism_SatakeDualWeyl_StatementF
import Definitions.hex_a7.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_IsStrictDom
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG
namespace PositivityTheory.SphericalProduct
def exampleCass : CassData (Multiplicative ℤ) where
  N := ⊥
  Nm := ⊥
  T := ⊤
  J := ⊥
  isOpen_J := isOpen_discrete _
  isCompact_J := by simpa using (Set.finite_singleton (1 : Multiplicative ℤ)).isCompact
  isClosed_N := isClosed_discrete _
  isClosed_Nm := isClosed_discrete _
  isClosed_alt := isClosed_discrete _
  norm_N t _ := Subgroup.mem_normalizer_iff.2 fun h => by simp [mul_comm]
  norm_Nm t _ := Subgroup.mem_normalizer_iff.2 fun h => by simp [mul_comm]
  fact_low x hx := ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simpa using hx⟩
  fact_up x hx := ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simpa using hx⟩
def IwahoriGL : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ),
    ∃ D : CassData (GL (Fin n) k), D.N = unipB k (Fin n) ∧ D.Nm = unipBLower k (Fin n) ∧
      D.T = (diagT k (Fin n)).range ∧ D.J = iwahori k (Fin n)
def DomGL : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (D : CassData (GL (Fin n) k)), D.N = unipB k (Fin n) → D.Nm = unipBLower k (Fin n) →
      D.T = (diagT k (Fin n)).range → D.J = iwahori k (Fin n) →
    ∀ ϖ : kˣ, ord k ϖ = 1 → ∀ (l : Fin n → ℤ) (t : D.T), (t : GL (Fin n) k) = diagT k (Fin n) (fun i => ϖ ^ l i) →
      (Antitone l → D.IsDom t) ∧ (StrictAnti l → D.IsStrDom t)
def IsLowUniM {L : Type} [Field L] {n : ℕ} (g : GL (Fin n) L) : Prop :=
  (∀ i j : Fin n, i < j → (g : Matrix (Fin n) (Fin n) L) i j = 0) ∧ ∀ i : Fin n, (g : Matrix (Fin n) (Fin n) L) i i = 1
def IwahoriGLV : Prop :=
  ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ),
    IsUnramInv ϖ σ q → ∀ n : ℕ, ∃ D : CassData (GL (Fin n) L), D.J = IwGL L n ∧ (∀ g, g ∈ D.N ↔ IsUniM g) ∧
      (∀ g, g ∈ D.Nm ↔ IsLowUniM g) ∧ ∀ g, g ∈ D.T ↔ IsDiagM g
def IwahoriU : Prop :=
  ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ),
    IsUnramInv ϖ σ q → ∀ n : ℕ, ∃ D : CassData (GU σ n), D.J = IwU σ n ∧
      (∀ g : GU σ n, g ∈ D.N ↔ IsUniM (g : GL (Fin n) L)) ∧ (∀ g : GU σ n, g ∈ D.Nm ↔ IsLowUniM (g : GL (Fin n) L)) ∧
      ∀ g : GU σ n, g ∈ D.T ↔ IsDiagM (g : GL (Fin n) L)
def DomGLV : Prop :=
  ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ),
    IsUnramInv ϖ σ q → ∀ (n : ℕ) (D : CassData (GL (Fin n) L)), D.J = IwGL L n → (∀ g, g ∈ D.N ↔ IsUniM g) →
      (∀ g, g ∈ D.Nm ↔ IsLowUniM g) → (∀ g, g ∈ D.T ↔ IsDiagM g) → ∀ t : D.T,
      ((∀ i j : Fin n, i ≤ j → ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j j) ≤
          ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i)) → D.IsDom t) ∧
      (IsStrictDom (t : GL (Fin n) L) → D.IsStrDom t)
def DomU : Prop :=
  ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ),
    IsUnramInv ϖ σ q → ∀ (n : ℕ) (D : CassData (GU σ n)), D.J = IwU σ n →
      (∀ g : GU σ n, g ∈ D.N ↔ IsUniM (g : GL (Fin n) L)) → (∀ g : GU σ n, g ∈ D.Nm ↔ IsLowUniM (g : GL (Fin n) L)) →
      (∀ g : GU σ n, g ∈ D.T ↔ IsDiagM (g : GL (Fin n) L)) → ∀ t : D.T,
      ((∀ i j : Fin n, i ≤ j → ordL ((((t : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j j) ≤
          ordL ((((t : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i)) → D.IsDom t) ∧
      (IsStrictDom ((t : GU σ n) : GL (Fin n) L) → D.IsStrDom t)
end PositivityTheory.SphericalProduct
end


