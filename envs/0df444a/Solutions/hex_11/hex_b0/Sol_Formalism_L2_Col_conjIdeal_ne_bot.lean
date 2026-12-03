-- Prove2me | solution 1 for Formalism.L2.Col.conjIdeal_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:01.034154+00:00
-- url     : https://prove2.me/submissions/c1a65e23-5217-4abf-a139-be4394b41893

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_c2.hex_c5.Thm_Formalism_L2_Col_mem_conjIdeal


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
open Module Module.End Formalism.L2.NCov
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
namespace Formalism.L2.Col
theorem _root_.solution {P : Ideal (𝓞 E)} (hP : P ≠ ⊥) : conjIdeal (K := E) P ≠ ⊥ := by
  obtain ⟨a, haP, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  intro h
  have h1 : cO E a ∈ conjIdeal (K := E) P := by
    rw [mem_conjIdeal, cO_cO]
    exact haP
  rw [h, Ideal.mem_bot] at h1
  apply ha
  rw [← cO_cO (E := E) a, h1, map_zero]
end Formalism.L2.Col
