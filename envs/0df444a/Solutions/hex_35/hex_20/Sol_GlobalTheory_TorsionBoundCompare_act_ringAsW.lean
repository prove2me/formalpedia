-- Prove2me | solution 1 for GlobalTheory.TorsionBoundCompare.act_ringAsW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:33:02.312645+00:00
-- url     : https://prove2.me/submissions/e31a69e5-6871-483b-99dc-135d6fc24d19

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
import Theorems.hex_9c.hex_4f.Thm_GlobalTheory_T_galois_uniformizer_ring_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
open Formalism.MainNotions.LocalSituation
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ} {LL : FinExt l}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))}
namespace GlobalTheory.TorsionBoundCompare
theorem _root_.solution (g : ↥(GK K)) (h1 : ∀ w ∈ wittFixedFrobeniusPow K, AI.actWHom (g : GQ l) w = w)
    (h2 : ∃ u ∈ ringAs AI K s, AI.actWHom (g : GQ l) (piS AI s) = piS AI s * u) :
    ∀ a ∈ ringAsW AI K s, AI.actWCbHom (g : GQ l) a ∈ ringAsW AI K s ∧
      ∃ b ∈ ringAsW AI K s, AI.actWCbHom (g : GQ l) a - a = inclW l (piS AI s) * b := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨h3, b, hb, h4⟩ := GlobalTheory.T.galois_uniformizer_ring_stable l P AI K s (AI.actWHom (g : GQ l)).toRingEquiv.toRingHom h1 h2 a ha
  rw [inclW_act]
  exact ⟨⟨_, h3, rfl⟩, _, ⟨b, hb, rfl⟩, by rw [← map_sub, ← map_mul]; exact congrArg _ h4⟩
end GlobalTheory.TorsionBoundCompare
