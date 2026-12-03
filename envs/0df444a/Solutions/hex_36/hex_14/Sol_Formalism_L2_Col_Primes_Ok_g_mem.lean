-- Prove2me | solution 1 for Formalism.L2.Col.Primes.Ok.g_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:49:43.850528+00:00
-- url     : https://prove2.me/submissions/7b046229-ed09-4543-8381-5192e18dfa6b

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_4d.hex_27.Thm_Formalism_L2_Col_mem_of_mem_divs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
open NumberField IsDedekindDomain
namespace Formalism.L2.Col
namespace Primes.Ok
theorem _root_.solution {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) {i : Fin 2}
    {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vG i) : (Pr.g i : 𝓞 X.E) ∈ w.asIdeal := by
  rw [← hPr.piG_norm i]
  exact Ideal.mul_mem_left _ _ (mem_of_mem_divs hw)
end Primes.Ok
end Formalism.L2.Col
