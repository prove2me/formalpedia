-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.finrank_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:04:31.541231+00:00
-- url     : https://prove2.me/submissions/612eff07-11a4-45bb-af9f-a5688b8a699c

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
import Theorems.hex_de.hex_ab.Thm_Formalism_BasicNotions_factCardPsi
import Theorems.hex_e8.hex_8a.Thm_Formalism_BasicNotions_factEmb
import Theorems.hex_fe.hex_96.Thm_Formalism_HC_Frame_natCard_GG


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
theorem _root_.solution (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by
  have hb := (factEmb D.R D.host).1
  have h1 : Nat.card (D.R.GG) = Nat.card (D.host.E →+* ℂ) := Nat.card_congr (Equiv.ofBijective _ hb)
  have h2 : Nat.card (D.host.E →+* ℂ) = Module.finrank ℚ D.host.E := by
    rw [Nat.card_eq_fintype_card]; exact NumberField.Embeddings.card D.host.E ℂ
  have h3 := (factCardPsi D.R D.host).1
  have h4 : Nat.card (D.R.GG) = 4 * D.R.ord := D.R.natCard_GG
  rw [← h2, ← h1, h4]
  show 4 * D.R.ord = 2 * (2 * D.R.ord)
  ring
end Formalism.MainNotions.StandardLattice
