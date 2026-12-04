-- Prove2me | solution 1 for Formalism.L2.Col.extended_matrix_in_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:52.523486+00:00
-- url     : https://prove2.me/submissions/b009faea-4be3-48ff-be3d-5ad5cda46090

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_43.hex_1f.Thm_Formalism_L2_Col_ciEquiv_apply
import Theorems.hex_f2.hex_eb.Thm_Formalism_L2_Col_ciEquiv_inv_apply
import Theorems.hex_53.hex_ae.Thm_Formalism_L2_Col_ciR1cond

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
theorem _root_.solution {n c : ℕ} (A A' : Matrix (Fin n) (Fin n) E) (h1 : ciExtM c A * ciExtM c A' = 1) (h2 : ciExtM c A' * ciExtM c A = 1) :
    ciEquiv (ciExtM c A) (ciExtM c A') h1 h2 ∈ Loc.R1 E n c :=
  ⟨ciR1cond A _ (ciEquiv_apply _ _ h1 h2), ciR1cond A' _ (ciEquiv_inv_apply _ _ h1 h2)⟩
end Formalism.L2.Col
