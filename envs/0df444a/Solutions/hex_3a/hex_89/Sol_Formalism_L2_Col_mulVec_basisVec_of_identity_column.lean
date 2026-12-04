-- Prove2me | solution 1 for Formalism.L2.Col.mulVec_basisVec_of_identity_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:06:23.462264+00:00
-- url     : https://prove2.me/submissions/cd07f913-5aca-4e49-8afa-3cb413665ee0

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_14.hex_45.Thm_Formalism_L2_Col_mulVec_single_apply_alt
import Theorems.hex_94.hex_26.Thm_Formalism_L2_Col_basisVec_eq_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {N : ℕ} (M : Matrix (Fin N) (Fin N) E) {i : ℕ} (hcol : ∀ (l : Fin N) (hi : i < N), M l ⟨i, hi⟩ = if l.1 = i then 1 else 0) :
    M.mulVec (Loc.eN E N i) = Loc.eN E N i := by
  by_cases hi : i < N
  · rw [basisVec_eq_single hi]
    funext l
    rw [mulVec_single_apply_alt, hcol l hi, Pi.single_apply]
    by_cases h : l.1 = i
    · rw [if_pos h, if_pos (Fin.ext h)]
    · rw [if_neg h, if_neg (fun h' => h (by rw [h']))]
  · have h0 : Loc.eN E N i = 0 := by
      funext l
      unfold Loc.eN
      rw [if_neg (by have := l.2; omega)]
      rfl
    rw [h0, Matrix.mulVec_zero]
end Formalism.L2.Col
