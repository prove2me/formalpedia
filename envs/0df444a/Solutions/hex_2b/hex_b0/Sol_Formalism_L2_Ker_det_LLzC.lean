-- Prove2me | solution 1 for Formalism.L2.Ker.det_LLzC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:39.181089+00:00
-- url     : https://prove2.me/submissions/acd20275-4518-4a97-a616-f2982be8dc21

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_c1.hex_fa.Thm_Formalism_L2_Ker_det_LLz
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
namespace Formalism.L2.Ker
theorem _root_.solution {k : Type} [CommRing k] {N r d : ℕ} (hN : N = r + d) (hr : r ≤ N) (A : Matrix (Fin N) (Fin N) k) (hA : LLz r A) :
    A.det = (A.submatrix (Fin.castLE hr) (Fin.castLE hr)).det * (A.submatrix (brI hN) (brI hN)).det := by
  subst hN
  exact det_LLz A hA
end Formalism.L2.Ker
