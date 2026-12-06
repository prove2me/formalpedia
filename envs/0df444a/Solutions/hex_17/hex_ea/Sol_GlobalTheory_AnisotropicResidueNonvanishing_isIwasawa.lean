-- Prove2me | solution 1 for GlobalTheory.AnisotropicResidueNonvanishing.isIwasawa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:43:44.992924+00:00
-- url     : https://prove2.me/submissions/8e7f538a-1a25-4071-aee1-17720b68d6e4

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_bc.hex_ae.Def_Development_AbelianVarietyTheory_Counterexamples_AnisotropicRankZero_WittSphericalSectionLeftInvariantRationalParabol
import Theorems.hex_53.hex_35.Thm_GlobalTheory_Doubling_triv_of_isCompact
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_RegSW_continuous_absDet
import Theorems.hex_ea.hex_05.Thm_GlobalTheory_RegSW_isClosed_stab
import Theorems.hex_6d.hex_95.Thm_GlobalTheory_RegSch_Lvl_Good_isCompact_K
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisotropicResidueNonvanishing
variable {D : D7} {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)
namespace GlobalTheory.AnisotropicResidueNonvanishing
theorem _root_.solution (l : Lvl V) (hl : l.Good) (h : HasIw d l.K) : IsIwasawa (absDet d) l.K :=
  ⟨h, fun p hp => triv_of_isCompact (isClosed_stab d) (continuous_absDet d) hl.isCompact_K p hp⟩
end GlobalTheory.AnisotropicResidueNonvanishing
