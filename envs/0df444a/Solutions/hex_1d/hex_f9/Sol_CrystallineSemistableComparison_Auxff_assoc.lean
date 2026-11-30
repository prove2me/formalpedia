-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxff.assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:31.414736+00:00
-- url     : https://prove2.me/submissions/50383ab0-2d56-402a-af58-aa49c1467120

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Theorems.hex_3e.hex_32.Thm_CrystallineSemistableComparison_Auxff_term_cupC
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CatH_DSq_term_congr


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
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (A : C ⥤ CommAlgCat.{w} R)
    {p q r a b n : ℕ} (h₁ : p + q = a) (h₂ : a + r = n) (h₃ : q + r = b) (h₄ : p + b = n)
    (f : Cn (modF A) p) (g : Cn (modF A) q) (k : Cn (modF A) r) :
    (mulP A).cupC h₂ ((mulP A).cupC h₁ f g) k = (mulP A).cupC h₄ f ((mulP A).cupC h₃ g k) := by
  funext s
  rw [cupC_apply, cupC_apply, term_cupC, term_cupC]
  refine (mul_assoc (G := A.obj (s.obj (Fin.last n))) _ _ _).trans ?_
  refine congrArg₂ (fun u v : A.obj (s.obj (Fin.last n)) => u * v) (term_congr _ _ _ _ _ ?_) (congrArg₂ (fun u v : A.obj (s.obj (Fin.last n)) => u * v) (term_congr _ _ _ _ _ ?_) (term_congr _ _ _ _ _ ?_)) <;>
    funext t <;> apply Fin.ext <;> simp [front, back] <;> omega
end CrystallineSemistableComparison.Auxff
