-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.derDict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:48:18.17915+00:00
-- url     : https://prove2.me/submissions/95f399dc-7a5d-49ff-8db6-82d5f5adbb13

import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_62.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_QIterSurjective
import Theorems.hex_74.hex_46.Thm_PositivityTheory_RgUd_Form_U_Asm_qIter_surjective
import Theorems.hex_38.hex_23.Thm_PositivityTheory_RgUd_Form_U_Asm_qIter_equiv
import Theorems.hex_ab.hex_2f.Thm_PositivityTheory_RgUd_Form_U_Asm_ker_qIter
import Theorems.hex_dc.hex_05.Thm_PositivityTheory_RgUd_Form_U_Asm_emb_levi
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dd.hex_62.Thm_GlobalTheory_T_restriction_mirabolic_twisted_kernel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (ψ : AddChar k Circle) (n j : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin (n + j + 1)) k) V) :
    ∃ q : V →ₗ[ℂ] TwJacquet (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1, Function.Surjective q ∧
      LinearMap.ker q = twKer π (derUnip k (n + j + 1) n) (derChar k ψ (n + j + 1) n) ∧
      ∀ g v, q (π (blkAt k n (n + j + 1) (by omega) g) v) = deriv k ψ j π g (q v) := by
  refine ⟨(twKer (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1).mkQ ∘ₗ qIter k ψ j (resM k π), ?_, ?_, ?_⟩
  · exact (Submodule.mkQ_surjective _).comp (qIter_surjective ψ j _)
  · exact (ker_qIter ψ j (resM k π)).trans (GlobalTheory.T.restriction_mirabolic_twisted_kernel k ψ (n + j) n V π)
  · intro g v
    rw [← emb_levi n j g]
    show (twKer (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1).mkQ
        (qIter k ψ j (resM k π) ((resM k π).ρ (emb k n j (levi k n g)) v)) =
      (twKer (iterPhi k ψ j (resM k π)).ρ (MirUin k n) 1).mkQ
        ((iterPhi k ψ j (resM k π)).ρ (levi k n g) (qIter k ψ j (resM k π) v))
    exact congrArg _ (qIter_equiv ψ j (resM k π) (levi k n g) v)
end PositivityTheory.RgUd.Form.U.Asm
