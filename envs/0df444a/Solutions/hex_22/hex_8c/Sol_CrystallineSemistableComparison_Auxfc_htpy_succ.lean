-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfc.htpy_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:59:53.412897+00:00
-- url     : https://prove2.me/submissions/54131d1f-2451-4f60-bfa2-0b049b38ca5a

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_ad.hex_6b.Thm_CrystallineSemistableComparison_Auxfc_tm_zero
import Theorems.hex_69.hex_d0.Thm_CrystallineSemistableComparison_Auxfc_tm_d
import Theorems.hex_28.hex_3a.Thm_CrystallineSemistableComparison_Auxfc_tm_face
import Theorems.hex_26.hex_b4.Thm_CrystallineSemistableComparison_Auxfc_tm_top
import Theorems.hex_14.hex_ab.Thm_CrystallineSemistableComparison_Auxfc_tm_bot
import Theorems.hex_68.hex_98.Thm_CrystallineSemistableComparison_Auxfc_bb_mono
import Theorems.hex_7e.hex_3a.Thm_CrystallineSemistableComparison_Auxfc_combF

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
open GlobalTheory.CatH (face toLast)
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
namespace CrystallineSemistableComparison.Auxfc
theorem _root_.solution (m m' : Mor F F' σ) (η : m.G ⟶ m'.G) (hτ : ∀ T x, m'.τ T ((F.map (η.app T)).hom x) = m.τ T x)
    (n : ℕ) (f : Cn F (n+1)) (hf : d F (n+1) f = 0) :
    m'.pullC (n+1) f - m.pullC (n+1) f = d F' n (hh m' η n f) := by
  funext s
  have h1 : d F' n (hh m' η n f) s = ∑ j : Fin (n+2), ∑ i : Fin (n+1),
      (-1:ℤ)^(j:ℕ) • (-1:ℤ)^(i:ℕ) • tm m' η s f (j.succAbove ∘ i.predAbove) (bb i) := by
    change ∑ j : Fin (n+2), (-1:ℤ)^(j:ℕ) • (F'.map (toLast j s)).hom
      (∑ i : Fin (n+1), (-1:ℤ)^(i:ℕ) • tm m' η (face j s) f i.predAbove (bb i)) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, tm_face]
  have h2 : (0 : F'.obj (s.obj (Fin.last (n+1)))) = ∑ i : Fin (n+2), ∑ k : Fin (n+3),
      (-1:ℤ)^(i:ℕ) • (-1:ℤ)^(k:ℕ) • tm m' η s f (i.predAbove ∘ k.succAbove) (bb i ∘ k.succAbove) := by
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.smul_sum, ← tm_d m' η s f _ _ (Fin.predAbove_right_monotone i) (bb_mono i), hf, tm_zero, smul_zero]
  have h3 := combF n (tm m' η s f)
  rw [tm_top, tm_bot m m' η hτ, ← h2, add_zero, ← h1] at h3
  exact h3.symm
end CrystallineSemistableComparison.Auxfc
