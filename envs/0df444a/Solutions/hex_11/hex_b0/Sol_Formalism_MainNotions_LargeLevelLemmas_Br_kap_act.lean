-- Prove2me | solution 1 for Formalism.MainNotions.LargeLevelLemmas.Br.kap_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:44:25.292819+00:00
-- url     : https://prove2.me/submissions/cae4d056-5ba0-4b35-83ca-9fe967676f20

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_50.hex_0c.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_kap_mk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (δ : Type*) [Fintype δ]
  [DecidableEq δ]
namespace Formalism.MainNotions.LargeLevelLemmas.Br
theorem _root_.solution (B : Matrix δ δ O)
    (h : LinearMap.range (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) δ) ≤
      (LinearMap.range (LinearMap.compLeft (Algebra.linearMap O (FractionRing O)) δ)).comap
        (((B.map (algebraMap O (FractionRing O))).mulVecLin).restrictScalars O))
    (v : δ → KO O) :
    Submodule.mapQ _ _ (((B.map (algebraMap O (FractionRing O))).mulVecLin).restrictScalars O) h
        (kap O δ v) = kap O δ (relMap O (KO O) B v) := by
  choose w hw using fun b => Submodule.Quotient.mk_surjective _ (v b)
  have hv : v = fun b => Submodule.Quotient.mk (w b) := funext fun b => (hw b).symm
  subst hv
  have hr : relMap O (KO O) B (fun b => Submodule.Quotient.mk (w b)) =
      fun b => Submodule.Quotient.mk (p := (1 : Submodule O (FractionRing O)))
        (((B.map (algebraMap O (FractionRing O))) *ᵥ w) b) := by
    funext b
    show ∑ j, B b j • (Submodule.mkQ _ (w j)) =
      Submodule.mkQ _ (∑ j, algebraMap O (FractionRing O) (B b j) * w j)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Algebra.smul_def]
  rw [hr, kap_mk, kap_mk]
  rfl
end Formalism.MainNotions.LargeLevelLemmas.Br
