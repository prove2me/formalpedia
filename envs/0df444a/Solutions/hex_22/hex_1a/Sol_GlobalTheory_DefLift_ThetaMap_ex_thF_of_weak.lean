-- Prove2me | solution 1 for GlobalTheory.DefLift.ThetaMap.ex_thF_of_weak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:42:42.240004+00:00
-- url     : https://prove2.me/submissions/1eed1651-6b22-4182-a912-67ab7421b2a1

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaLiftLinearMapCuspFormMultiplicityStatement
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicitySpaceThetaMapOfRapidDecay
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_T_exists_thetaLift_linearMap_cuspFormMultiplicity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.ThetaMap
namespace GlobalTheory.DefLift.ThetaMap
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.IsFam → R.IsModels → R.IsThPW → R.ex_ioP → R.ex_thF := by
  intro hP D G _ _ Pl0 T A Ks _ _ _ R h0 hf hm h e i t
  obtain ⟨th, h1, h2⟩ := GlobalTheory.T.exists_thetaLift_linearMap_cuspFormMultiplicity hP D G Pl0 T A Ks R h0 hf hm h.ωP h.vP h.pt_theta
    (fun i t => (h.ioP i).1 (e i) t)
  exact ⟨th i t, h1 i t, h2 i t⟩
end GlobalTheory.DefLift.ThetaMap
