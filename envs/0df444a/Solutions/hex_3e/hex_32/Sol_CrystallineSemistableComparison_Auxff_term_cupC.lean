-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxff.term_cupC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:27:45.416739+00:00
-- url     : https://prove2.me/submissions/372cd855-41f3-48a4-be31-491eaff4e4ec

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxff
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
namespace CrystallineSemistableComparison.Auxff
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ : C ⥤ ModuleCat.{w} R}
    {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} (P : Pairing F₁ F₂ F₃) {p q a m : ℕ} (h : p + q = a)
    (s : ComposableArrows C m) (f : Cn F₁ p) (g : Cn F₂ q) (k : Fin (a + 1) → Fin (m + 1)) (hk : Monotone k) :
    term F₃ s (P.cupC h f g) k hk = P.μ _ (term F₁ s f (k ∘ front h) (hk.comp (front_mono h)))
      (term F₂ s g (k ∘ back h) (hk.comp (back_mono h))) := by
  exact (P.nat (s.map (homOfLE (Fin.le_last (k (Fin.last a))))) _ _).symm.trans
    (congrArg₂ (fun x y => P.μ _ x y) (term_comp F₁ s f k hk (front h) (front_mono h))
      (term_comp F₂ s g k hk (back h) (back_mono h)))
end CrystallineSemistableComparison.Auxff
