-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.classNumber_of_orbitCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:26.126072+00:00
-- url     : https://prove2.me/submissions/32203f96-b9a5-40bd-b77e-1b8d9f2ecc52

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
import Theorems.hex_c9.hex_6f.Thm_Formalism_HermitianLattices_GenusMassVolumes_rank_count_bis
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
attribute [instance] ColCount.fι ColCount.grp ColCount.fin ColCount.fY ColCount.act
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (Lv : LevelData D) (hd : SmallOrderPrimeLogSumBound D Lv) (h4g : OrthonormalLatticeRankK D)
    (X : OrthonormalLatticeRankK D → (∀ i, SplitsF D (D.host.g i)) → ∀ u : D.what₂.Word, SplitsF D (D.mem u).A.T →
      Nonempty (ColCount D u)) :
    ClassNumberFormula₂ D Lv := by
  intro hg hs u hT
  obtain ⟨X⟩ := X h4g hs u hT
  have hz := hd hg u
  have hfree : ∀ (i : X.ι) (y : X.Y), MulAction.stabilizer (X.Γ i) y = ⊥ := by
    intro i y
    have := hz (X.cls_eq.symm ⟨i, Quotient.mk'' y⟩)
    have h2 : Subsingleton (MulAction.stabilizer (X.Γ i) y) := (X.stab_eq i y).toEquiv.subsingleton
    exact Subgroup.eq_bot_of_subsingleton _
  have h := Formalism.HermitianLattices.GenusMassVolumes.rank_count_bis X.ι X.Γ X.Y hfree
  rw [Nat.card_congr X.cls_eq, Nat.card_sigma]
  push_cast
  rw [h, ← X.mass_eq, X.card_Y]
  ring
end Formalism.MainNotions.StandardLattice
