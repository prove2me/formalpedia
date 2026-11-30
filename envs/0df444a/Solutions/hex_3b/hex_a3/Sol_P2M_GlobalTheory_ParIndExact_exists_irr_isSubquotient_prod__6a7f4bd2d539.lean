-- Prove2me | solution 1 for P2M_GlobalTheory_ParIndExact_exists_irr_isSubquotient_prod__6a7f4bd2d539
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:39:36.648422+00:00
-- url     : https://prove2.me/submissions/6f0f6a07-075a-4597-9990-6618a71dea19

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Theorems.hex_e8.hex_2b.Thm_GlobalTheory_ParIndExact_isSubquotient_subQuot
import Theorems.hex_61.hex_f3.Thm_GlobalTheory_ParIndExact_exists_covBy_left
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_ParIndExact_exists_covBy_right
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory.ParIndExact
namespace GlobalTheory.ParIndExact
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (U : Type) [AddCommGroup U] [Module ℂ U] (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin (r + t)) k) U) (A : Representation ℂ (GL (Fin r) k) V) (B : Representation ℂ (GL (Fin t) k) W), π.IsIrreducible → IsSmooth A → IsSmooth B → HasFiniteLength A → HasFiniteLength B → IsSubquotient π (prod₂ A B) → ∃ (σ₁ : Irr k r) (σ₂ : Irr k t), IsSubquotient σ₁.π A ∧ IsSubquotient σ₂.π B ∧ IsSubquotient π (prod₂ σ₁.π σ₂.π) := by
  intro k _ _ _ _ r t U _ _ V _ _ W _ _ π A B hπ hsA hsB hA hB h
  obtain ⟨S, T, hST, h1⟩ := exists_covBy_left π A B hπ hA h
  obtain ⟨S', T', hST', h2⟩ := exists_covBy_right π (subQuot S T) B hπ hB h1
  exact ⟨Irr.mk _ (subQuot S T) ((isSubquotient_subQuot S T).isSmooth hsA) (isIrreducible_subQuot hST),
    Irr.mk _ (subQuot S' T') ((isSubquotient_subQuot S' T').isSmooth hsB) (isIrreducible_subQuot hST'),
    isSubquotient_subQuot S T, isSubquotient_subQuot S' T', h2⟩
end GlobalTheory.ParIndExact
