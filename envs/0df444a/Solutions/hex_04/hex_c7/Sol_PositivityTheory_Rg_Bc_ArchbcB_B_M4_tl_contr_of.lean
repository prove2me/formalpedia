-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.tl_contr_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:58:21.169661+00:00
-- url     : https://prove2.me/submissions/01842ef7-b783-4970-a25f-713ddffee3b6

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_8b.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedIwahoriFirstIdentityStatement
import Definitions.hex_2c.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwFacts
import Definitions.hex_f1.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_TlContrOf
import Theorems.hex_c9.hex_25.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_tl_goodT_of
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_96.hex_86.Thm_GlobalTheory_T_twisted_iwahori_first_identity
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_6e.hex_6b.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_iw_tor_TO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open NumberField IsDedekindDomain GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution (w : Pl E) (ϖ : (w.adicCompletion E)ˣ) (hϖ : ordL (ϖ : w.adicCompletion E) = 1) (n : ℕ)
    (θ : MulAut (GLw n w)) (hadm : PositivityTheory.Lbc.admitted (w.adicCompletion E) n (iwGL n w) θ 2)
    (y : Fin n → ℤ) (hy : StrictAnti y)
    (hθ : θ (GlobalTheory.BCT.tdiag ϖ y) = GlobalTheory.BCT.tdiag ϖ (fun i => -y (Fin.rev i)))
    (δ : GLw n w) (hδ : GlobalTheory.BCT.dcos n w (GlobalTheory.BCT.tdiag ϖ y) δ ≠ 0) :
    ∃ m ∈ iwGL n w, ∃ τ ∈ TO n w, m⁻¹ * δ * θ m = GlobalTheory.BCT.tdiag ϖ y * τ := by
  have hmem : δ ∈ PositivityTheory.Lbc.dcos (iwGL n w) (GlobalTheory.BCT.tdiag ϖ y) := by
    unfold GlobalTheory.BCT.dcos at hδ
    split_ifs at hδ with h
    · exact h
    · exact absurd rfl hδ
  obtain ⟨j, hj, κ, hκ, hg⟩ := (GlobalTheory.T.twisted_iwahori_first_identity (k := w.adicCompletion E)) n (iwGL n w) θ 2 (GlobalTheory.BCT.tdiag ϖ y)
    hadm (tl_goodT_of w n θ ϖ hϖ y hy hθ) δ hmem
  refine ⟨j⁻¹, (iwGL n w).inv_mem hj, κ, iw_tor_TO w n κ hκ, ?_⟩
  rw [hg, map_inv]
  group
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
