-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_Rg_host_facts_c268cba1890c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:22.796187+00:00
-- url     : https://prove2.me/submissions/4025a2c3-5df1-4071-a133-01f2cc3c4cf6

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_99.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RationalUnipotentLeParabolicStatement
import Definitions.hex_fd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermModerateGrowthInheritedStatement
import Definitions.hex_6e.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFiniteStatement
import Definitions.hex_14.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermSmoothModerateGrowthStatement
import Definitions.hex_5d.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteDimensionalOfParts
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_71.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FormsSubsetFormsOnEmpty
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1a.hex_6c.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_gram
import Theorems.hex_d3.hex_82.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_gram
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_Mem_Vol_cmData_isCMExt_and_gram_isHermND
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.Rg
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {m : ℕ}
  {X Y : Matrix (Fin V.rank) (Fin m) D.host.E} {U : Subgroup (GA D V)}
  {ε : D.what₂.Tau → Fin V.rank → Bool} {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
  {W : D.what₂.Tau → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]
  {ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ)} {c : D.what₂.Tau → ℕ → ℂ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.Rg
theorem _root_.solution (D : D7) (V : HSp D) : IsCMExt D.host.F D.host.E D.sp.cm.sig ∧ IsHermND D.sp.cm.sig V.gram :=
  let h := GlobalTheory.Mem.Vol.cmData_isCMExt_and_gram_isHermND D.host.F D.host.E D.sp.cm
  ⟨h.1, h.2 V⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.Rg
