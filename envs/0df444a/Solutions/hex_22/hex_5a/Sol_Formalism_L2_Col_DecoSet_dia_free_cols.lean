-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.dia_free_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:14:35.967022+00:00
-- url     : https://prove2.me/submissions/4a89a47a-ccc9-41c2-b696-37c541a4ba55

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_9d.hex_61.Thm_Formalism_L2_Col_hStd_trace_pos
import Theorems.hex_d2.hex_45.Thm_Formalism_L2_Col_Deco_dia_free
import Theorems.hex_d0.hex_87.Thm_Formalism_L2_Col_DecoSet_dia_free
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem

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
namespace DecoSet
theorem _root_.solution {X : Fields} (hX : X.Ok) {Pr : Primes X}
    (hPr : Pr.Ok) {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E n ST SG)
    {a : UF X.E n × GLG X.E n SG} {c : DiaG X.E ST} (ha : a • d = d.dia c)
    (i : Fin 2) (w : SG) (hw : w.1 ∈ Pr.vG i) (hbig : 2 * X.f * n < Pr.g i - 1)
    (hu : IsNilpotent (((a.2 w : GL (Fin n) (𝓞 X.E ⧸ w.1.asIdeal)) :
      Matrix (Fin n) (Fin n) (𝓞 X.E ⧸ w.1.asIdeal)) - 1)) : c = 1 :=
  DecoSet.dia_free (hStd_trace_pos hX.conjE) d ha w (hPr.g_prime i) (hPr.g_mem hw)
    (by rw [hX.finrank_E]; omega) hu
end DecoSet
end Formalism.L2.Col
