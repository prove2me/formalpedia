-- Prove2me | solution 2 for Formalism.L2.Col.mulVec_single_apply_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:10:47.86772+00:00
-- url     : https://prove2.me/submissions/489ebc17-99ed-4362-9f1d-41df7ee3b078

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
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
theorem solution {N : ℕ} (A : Matrix (Fin N) (Fin N) E) (l s : Fin N) : A.mulVec (Pi.single s 1) l = A l s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
