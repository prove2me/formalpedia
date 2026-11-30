-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZMirJac.deriv_equiv_derRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:03:42.197724+00:00
-- url     : https://prove2.me/submissions/3d18a292-bc81-4f5d-9af3-263931ba181f

import Mathlib
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Theorems.hex_69.hex_be.Thm_GlobalTheory_CompanionTheory_BZMirJac_equiv_of_common_quotient
import Theorems.hex_58.hex_40.Thm_GlobalTheory_CompanionTheory_BZMirJac_iterPhi_quotient
import Theorems.hex_5f.hex_fc.Thm_GlobalTheory_CompanionTheory_BZMirJac_derRep_quotient
import Theorems.hex_2d.hex_b5.Thm_GlobalTheory_CompanionTheory_BZMirJac_iotaM_eq_emb
import Theorems.hex_60.hex_16.Thm_GlobalTheory_CompanionTheory_BZMirDer_twKer_resM_derUnipM
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirJac
namespace GlobalTheory.CompanionTheory.BZMirJac
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (n j : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + j + 1)) k) V),
    Nonempty ((deriv k ψ j π).Equiv (derRep k ψ (rfl : n + (j + 1) = n + j + 1) π)) := by
  intro k _ _ _ _ ψ n j V _ _ π
  obtain ⟨p, hp, hpk, hpi⟩ := iterPhi_quotient ψ n j (resM k π)
  obtain ⟨q, hq, hqk, hqi⟩ := derRep_quotient ψ (rfl : n + (j + 1) = n + j + 1) π
  refine equiv_of_common_quotient (deriv k ψ j π) (derRep k ψ (rfl : n + (j + 1) = n + j + 1) π)
    (fun g v => π (emb₂ k (stdSum (rfl : n + (j + 1) = n + j + 1)) (g, 1)) v) p q hp hq ?_ ?_ hqi
  · exact hpk.trans ((GlobalTheory.CompanionTheory.BZMirDer.twKer_resM_derUnipM k ψ (n + j) n V π).trans hqk.symm)
  · intro g v
    rw [← iotaM_eq_emb]
    exact hpi g v
end GlobalTheory.CompanionTheory.BZMirJac
