-- Prove2me | solution 1 for Formalism.L2.Col.reducedMatrix_eq_of_isReduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:02:45.960982+00:00
-- url     : https://prove2.me/submissions/f97d500b-a223-4268-9ff0-48e4fb35b867

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_ba.hex_ba.Thm_Formalism_L2_Col_residue_basisVec_eq_single
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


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
namespace Formalism.L2.Col
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q n c : ℕ}
    {h₀ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    {hbar : (Fin (n + c) → 𝓞 E ⧸ P.asIdeal) ≃ₗ[𝓞 E ⧸ P.asIdeal] (Fin (n + c) → 𝓞 E ⧸ P.asIdeal)}
    (h : ocbIsRed P q n c h₀ hbar) : ob2M P q h₀ = ob2rMat hbar := by
  ext l s
  have h1 := (h l.1 s.1 l.2 s.2).2
  unfold Loc.atN at h1
  rw [dif_pos l.2, dif_pos l.2, residue_basisVec_eq_single s.2, residue_basisVec_eq_single s.2] at h1
  exact h1.symm
end Formalism.L2.Col
