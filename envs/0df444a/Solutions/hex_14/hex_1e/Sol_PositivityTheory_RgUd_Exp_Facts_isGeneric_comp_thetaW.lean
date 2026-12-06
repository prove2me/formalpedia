-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Facts.isGeneric_comp_thetaW
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:44:19.115352+00:00
-- url     : https://prove2.me/submissions/e5b944bc-2633-4420-9c90-2a4f324dab21

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_c8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdQuotGenericOfStdSubGeneric
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_c8.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterTheta_HasCentralCharCompThetaW
import Theorems.hex_e2.hex_ea.Thm_GlobalTheory_CompanionTheory_StdQuot_whitChar_inv
import Theorems.hex_c7.hex_d6.Thm_GlobalTheory_CompanionTheory_StdQuot_whitChar_thetaW
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
namespace GlobalTheory.CompanionTheory.StdQuot
section Theta
variable {k : Type} [Field k] {N : ℕ}
end Theta
end GlobalTheory.CompanionTheory.StdQuot
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
namespace GlobalTheory.CompanionTheory.StdQuot
section Theta
variable {k : Type} [Field k] {N : ℕ}
end Theta
end GlobalTheory.CompanionTheory.StdQuot
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Facts
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) (h : IsGeneric π) : IsGeneric (π.comp (Zc.Cos.thetaW k N)) := by
  obtain ⟨ψ, hc, h1, hg⟩ := h
  refine ⟨ψ⁻¹, ?_, inv_ne_one.mpr h1, ?_⟩
  · have e : (⇑(ψ⁻¹) : k → Circle) = fun x => ψ (-x) := by
      funext x
      exact AddChar.inv_apply ψ x
    rw [e]
    exact hc.comp continuous_neg
  · unfold IsGenericFor TwJacquet at hg ⊢
    rw [Submodule.Quotient.nontrivial_iff] at hg ⊢
    intro htop
    apply hg
    rw [eq_top_iff] at htop ⊢
    refine htop.trans ?_
    unfold twKer
    refine Submodule.span_le.mpr ?_
    rintro w ⟨n, v, rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨Zc.Cos.thetaW k N n, GlobalTheory.CompanionTheory.StdQuot.thetaW_mem_unipB n.2⟩, v, ?_⟩
    rw [GlobalTheory.CompanionTheory.StdQuot.whitChar_thetaW, ← GlobalTheory.CompanionTheory.StdQuot.whitChar_inv]
    rfl
