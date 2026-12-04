-- Prove2me | solution 1 for GlobalTheory.TypeAsm.GramPf.phiV_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:53:16.728202+00:00
-- url     : https://prove2.me/submissions/67a4f1af-62ed-436d-a82a-5d395edb2cf1

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Theorems.hex_23.hex_b7.Thm_GlobalTheory_TypeAsm_GramPf_pl_vOf
import Theorems.hex_34.hex_e7.Thm_Formalism_L2_SG_Pf_LTL_star_dot_conjT
import Theorems.hex_6f.hex_35.Thm_Formalism_L2_SG_PoincareInHH_Cut_hform_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace GlobalTheory.TypeAsm.GramPf
theorem _root_.solution (C : Choice X 1) (τ : D.what₂.Tau) (x y : (VS D).V) :
    Formalism.QuantumDeterminants.herm (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS) (GlobalTheory.TypeAsm.phiV C τ x) (GlobalTheory.TypeAsm.phiV C τ y) =
      embS D τ ((GlobalTheory.TypeAsm.HV D).B x y) := by
  obtain ⟨_, hQQi, hH, _⟩ := C.isT τ
  have hQ : ∀ w, C.Q τ *ᵥ (C.Qi τ *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hQQi, Matrix.one_mulVec]
  unfold Formalism.QuantumDeterminants.herm GlobalTheory.TypeAsm.phiV
  rw [← hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Formalism.L2.SG.Pf.LTL.star_dot_conjT, hQ, hQ]
  have h2 := Formalism.L2.SG.Pf.hJ_rv X (vOf X τ) (X.crd y) (X.crd x)
  unfold hJ at h2
  rw [h2, X.φ_eq, pl_vOf, Formalism.L2.SG.PoincareInHH.Cut.hform_crd]
  rfl
end GlobalTheory.TypeAsm.GramPf
