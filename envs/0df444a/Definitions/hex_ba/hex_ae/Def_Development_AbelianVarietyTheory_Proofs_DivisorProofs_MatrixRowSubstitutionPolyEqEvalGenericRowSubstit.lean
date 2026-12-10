-- Prove2me | Definitions.hex_ba.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyEqEvalGenericRowSubstit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyEqEvalGenericRowSubstit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T10:48:55.69684+00:00
-- url     : https://prove2.me/theorems/baaebb01-f0c5-5c86-9dc0-583f2eb71dab
-- title:
--   Matrix Row Substitution Poly Eq Eval Generic Row Substit
-- statement:
--   Definitions and structural lemmas for Matrix Row Substitution Poly Eq Eval Generic Row Substit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRowSubstitutionPolyEqEvalGenericRowSubstit.lean

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GenCoef.RowSubstSum
def evY (O : Type) [CommRing O] (N : ℕ) (R : Type) [CommRing R] [Algebra O R] (Y : Matrix (Fin N) (Fin N) R) :
    MvPolynomial (Fin N × Fin N) (MvPolynomial (Fin N × Fin N) O) →+* MvPolynomial (Fin N × Fin N) R :=
  eval₂Hom (MvPolynomial.map (algebraMap O R)) (fun v => C (Y v.1 v.2))
end GlobalTheory.GenCoef.RowSubstSum
end


