-- Prove2me | solution 1 for Formalism.HermitianLatticeCounting.P.S4aux.matrix_line_sums
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T03:07:21.728728+00:00
-- url     : https://prove2.me/submissions/88d0391a-2865-4daf-a19e-de83631aad43

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_49.hex_2e.Def_Formalism_SobolevGaussianKernels_KernelBoundRel
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Theorems.hex_c3.hex_5f.Thm_Formalism_HermitianLatticeCounting_P_S4aux_Part2_rowSums

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P Formalism.HermitianLatticeCounting.P.S4aux
open Formalism.HermitianLatticeCounting.S4 Formalism.SL.IwahoriBlocks Finset
namespace Formalism.HermitianLatticeCounting.P.S4aux
theorem _root_.solution : RowSums := Part2.rowSums
end Formalism.HermitianLatticeCounting.P.S4aux
