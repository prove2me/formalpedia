-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.three_le_level_of_section_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:05:50.277702+00:00
-- url     : https://prove2.me/submissions/4cd072ed-61bd-4996-b0b3-c585e9fefc16

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hB : DataB D sc C0 Δ w) (i : Fin 2) :
    3 ≤ D.host.g i := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := hB
  have hk := D.R.k_ge
  have h1 := (h6 i).1
  have hb : (1 : ℝ) ≤ sc.b := by
    unfold Scale.b
    exact Real.one_le_exp (by unfold Scale.L; exact (Real.rpow_pos_of_pos (lt_trans one_pos sc.one_lt_alt) _).le)
  have hk0 : (0 : ℝ) ≤ D.R.k := by positivity
  have h2 : (D.R.k : ℝ) ^ 8 ≤ (D.host.g i : ℝ) := le_trans (pow_le_pow_left₀ hk0 (by nlinarith) 8) h1
  have h3 : D.R.k ^ 8 ≤ D.host.g i := by exact_mod_cast h2
  have e3 : 5 ^ 8 ≤ D.R.k ^ 8 := Nat.pow_le_pow_left hk 8
  omega
end Formalism.MainNotions.StandardLattice
