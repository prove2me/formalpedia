-- Prove2me | Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveEventuallyFilteredColimitAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveEventuallyFilteredColimitAlgebra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:05:45.662326+00:00
-- url     : https://prove2.me/theorems/0a94d1e8-2c8c-5f05-81c3-cfca739f7529
-- title:
--   Projective Eventually Filtered Colimit Algebra
-- statement:
--   Definitions and structural lemmas for Projective Eventually Filtered Colimit Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveEventuallyFilteredColimitAlgebra.lean

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimitStatement
import Definitions.hex_fd.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemEventuallySolvableColimitStatement
import Definitions.hex_7f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBaseChangeOfPresentationMatrixSplitStatement
import Definitions.hex_6a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPresentationMatrixOfProjectiveBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
noncomputable section
namespace GlobalTheory.ProjColim
noncomputable def sysPoly {R : Type} [CommRing R] (n m : ℕ) (r : Fin m → Fin n → R) :
    (Fin m × Fin n) ⊕ (Fin n × Fin n) → MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin m)) R
  | .inl (b, l) => ∑ a, MvPolynomial.C (r b a) * MvPolynomial.X (.inl (a, l))
  | .inr (a, l) => MvPolynomial.X (.inl (a, l)) - (if a = l then 1 else 0) -
      ∑ b, MvPolynomial.X (.inr (a, b)) * MvPolynomial.C (r b l)
end GlobalTheory.ProjColim


