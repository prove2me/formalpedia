-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.card_free_positions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:10:39.767784+00:00
-- url     : https://prove2.me/submissions/eeded3fb-bedc-486a-8423-0957a57409f4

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
import Theorems.hex_b0.hex_40.Thm_Formalism_MainNotions_StandardLattice_card_upper_pairs_in_interval
import Theorems.hex_21.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_countFree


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
theorem _root_.solution (k rS : ℕ) :
    Nat.card {p : Fin (rS + (k + 1) + rS) × Fin (rS + (k + 1) + rS) // IsFreePosition k rS _ p} =
      rS * (2 * k + 1 + 2 * rS) + k * (k - 1) / 2 := by
  classical
  have hd : Disjoint (fun p : Fin (rS + (k + 1) + rS) × Fin (rS + (k + 1) + rS) =>
      Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates.bb k rS p.1.val < Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates.bb k rS p.2.val)
      (fun p => rS ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val < rS + k) := by
    rw [Pi.disjoint_iff]
    intro p
    rw [disjoint_iff_inf_le]
    rintro ⟨h1, h2⟩
    unfold Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates.bb at h1
    split_ifs at h1 <;> omega
  have h := Fintype.card_subtype_or_disjoint _ _ hd
  have e1 := Formalism.HermitianLattices.CumulantEstimateDefs.CumulantEstimates.countFree k rS _ rfl
  have e2 := card_upper_pairs_in_interval k rS (rS + (k + 1) + rS) (by omega)
  rw [Nat.card_eq_fintype_card] at e2 ⊢
  rw [← e1, ← e2, ← Fintype.card_subtype]
  convert h using 1
  exact Fintype.card_congr (Equiv.refl _)
end Formalism.MainNotions.StandardLattice
