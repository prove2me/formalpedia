-- Prove2me | Definitions.hex_de.hex_a8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ThetaLiftOfZel
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ThetaLiftOfZel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T08:27:58.168477+00:00
-- url     : https://prove2.me/theorems/dea81950-b868-55bf-acc2-334d3bf1e970
-- title:
--   Theta Lift Of Zel
-- statement:
--   Definitions and structural lemmas for Theta Lift Of Zel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/ThetaLiftOfZel.lean

import Mathlib
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaCorrespondenceLargeRankStatement
import Definitions.hex_34.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaOfFiltration
import Definitions.hex_08.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaFiltrationUnconditional
import Definitions.hex_cd.hex_6c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ImportsAlt
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_SmGL_isSmooth_contra
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_smoothContragredient_irreducible_and_reflexive
import Theorems.hex_8a.hex_db.Thm_GlobalTheory_T_theta_correspondence_large_rank
import Theorems.hex_85.hex_e1.Thm_GlobalTheory_T_theta_pair_contragredient_quotient
import Theorems.hex_fe.hex_b7.Thm_GlobalTheory_T_theta_pair_det_twist
import Theorems.hex_b4.hex_e6.Thm_GlobalTheory_ThetaLiftGL_compactOpen_basis
import Theorems.hex_31.hex_72.Thm_GlobalTheory_geometricLemmaFiltration_unconditional
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_geometricLemma_of_filtration
import Theorems.hex_8b.hex_15.Thm_P2M_GlobalTheory_SmGL_isSmooth_prod__6cb49fe9213d
import Theorems.hex_cd.hex_78.Thm_UpperTheory_Lit_Mix_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.Published
open scoped TensorProduct
namespace UpperTheory.Lit.Mix
theorem thetaLift_of_zel (hZ : ZelevinskyPolynomialRing) : BernsteinZelevinskyFiniteness → BernsteinUnitaryProductIrreducible → HoweDualityGL →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ)
    (μ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GL (Fin r) k) V) (π : Representation ℂ (GL (Fin (r + t)) k) W), r < t →
    IsSmoothChar μ → IsUnitaryChar μ → IsSmooth σ → σ.IsIrreducible → IsUnitarisable σ → IsSmooth π →
    π.IsIrreducible → ThetaPair μ σ π → Nonempty (π.Equiv (prod₂ σ (detRep (Fin t) μ))) := by
  intro hBZ _ hH k _ _ _ _ r t μ V _ _ W _ _ σ π hrt hμs hμu hσs hσi hσu hπs hπi hθ
  have hb := GlobalTheory.ThetaLiftGL.compactOpen_basis k (r + t)
  have hIi : (prod₂ σ (detRep (Fin t) μ)).IsIrreducible :=
    UpperTheory.Lit.Mix.top (GlobalTheory.geometricLemma_of_filtration hBZ GlobalTheory.geometricLemmaFiltration_unconditional) hBZ hZ
      k r t V σ μ hrt hσs hσi hσu hμs hμu
  have hIs : IsSmooth (prod₂ σ (detRep (Fin t) μ)) := isSmooth_prod₂ _ _
  have hπa : IsAdmissible π := (hBZ k).1 (Fin (r + t)) W π hπs hπi
  have hIa : IsAdmissible (prod₂ σ (detRep (Fin t) μ)) := (hBZ k).1 (Fin (r + t)) _ _ hIs hIi
  have hθI : ThetaPair μ σ (prod₂ σ (detRep (Fin t) μ)) :=
    GlobalTheory.T.theta_pair_det_twist hBZ k r t μ V σ hrt hμs hμu hσs hσi hσu
  have hq : OmQuot μ σ (contra π) := GlobalTheory.T.theta_pair_contragredient_quotient k r (r + t) μ V W σ π hμs hπa hθ
  have hqI : OmQuot μ σ (contra (prod₂ σ (detRep (Fin t) μ))) :=
    GlobalTheory.T.theta_pair_contragredient_quotient k r (r + t) μ V _ σ _ hμs hIa hθI
  have hc := GlobalTheory.T.smoothContragredient_irreducible_and_reflexive (GL (Fin (r + t)) k) hb W _ π (prod₂ σ (detRep (Fin t) μ)) hπa hIa
  have hc' := GlobalTheory.T.smoothContragredient_irreducible_and_reflexive (GL (Fin (r + t)) k) hb _ W (prod₂ σ (detRep (Fin t) μ)) π hIa hπa
  obtain ⟨e⟩ := (hH k r (r + t) μ hμs).1 V _ _ σ (contra π) (contra (prod₂ σ (detRep (Fin t) μ)))
    hσs hσi (isSmooth_contra π) (hc.1 hπi) (isSmooth_contra _) (hc'.1 hIi) hq hqI
  exact hc.2.2 ⟨e⟩
example (hZ : ZelevinskyPolynomialRing) : type_of% @GlobalTheory.T.theta_correspondence_large_rank := thetaLift_of_zel hZ
end UpperTheory.Lit.Mix
end


