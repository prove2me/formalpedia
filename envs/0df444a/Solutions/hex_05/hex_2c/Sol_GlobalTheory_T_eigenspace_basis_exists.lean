-- Prove2me | solution 1 for GlobalTheory.T.eigenspace_basis_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:24:47.977625+00:00
-- url     : https://prove2.me/submissions/8996bb4b-c688-43aa-bb70-4be10b3b2a1a

import Mathlib
import Definitions.hex_4c.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceBasisExists
import Mathlib
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceBasisExistsStatement
import Theorems.hex_34.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatMult_nonempty_basis_eigenHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [Module (𝓞 E) X] (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (τ : 𝓞 E →+* k), Nonempty (Module.Basis (Fin (Module.finrank ℤ X / Module.finrank ℚ E)) k (GlobalTheory.Diag.eigenHom X τ)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.HT.LatMult.nonempty_basis_eigenHom | exact GlobalTheory.CompanionTheory.Ar.HT.LatMult.nonempty_basis_eigenHom | (intros; apply GlobalTheory.CompanionTheory.Ar.HT.LatMult.nonempty_basis_eigenHom <;> assumption)
end _root_.GlobalTheory.T
