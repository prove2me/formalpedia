-- Prove2me | solution 1 for GlobalTheory.PointFlag.isSat_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:27:12.059308+00:00
-- url     : https://prove2.me/submissions/f0691976-3d29-4207-a7f6-e0b0c70f7dd0

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V)
  (X : InfinitePlace K → Matrix ι ι ℂ)
omit [IsTotallyComplex K]
namespace GlobalTheory.PointFlag
theorem _root_.solution (hX : ∀ v, IsUnit (X v).det) {A : Submodule (𝓞 K) V} (hA : A.FG) :
    IsSat (Formalism.HermitianLatticesTheory.realize b X) A (⊥ : Submodule (𝓞 K) V) :=
  (satBasic (𝓞 K) V _ (Formalism.HermitianLatticesTheory.realize b X) A (plLat K V ι b X hX A hA).1).2.2.2.2.2.1
end GlobalTheory.PointFlag
