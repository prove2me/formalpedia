-- Prove2me | Definitions.hex_d0.hex_3b.Def_Tile_Negative_PrintedErrata
-- name    : Tile_Negative_PrintedErrata
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:57:42.142825+00:00
-- url     : https://prove2.me/theorems/d03b6600-85ea-4c12-92f7-290904fbd275
-- title:
--   Tile.Negative.PrintedErrata
-- statement:
--   Definitions of `Tile.Negative.PrintedErrata`.
--
--   Definition layer of module `Tile.Negative.PrintedErrata` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/PrintedErrata.lean

import Mathlib.Tactic
import Definitions.hex_6d.hex_15.Def_Tile_Movies_BondGeneral
import Definitions.hex_13.hex_63.Def_Tile_Movies_Counterexamples_TranslatedSeed
import Definitions.hex_2f.hex_61.Def_Tile_Negative_ThreeD_PathReplay
import Definitions.hex_4a.hex_f7.Def_Tile_Negative_ThreeD_DoubleWindow
import Definitions.hex_90.hex_b2.Def_Tile_Negative_ThreeD_ArmClassification
import Definitions.hex_7d.hex_05.Def_Tile_Negative_Universality2D
import Definitions.hex_e9.hex_62.Def_Tile_Simulation_ExecutableCompiler

set_option autoImplicit false

namespace Tile

namespace Negative

namespace PrintedErrata

open ATAM

open Simulation

open Movies

open Movies.Counterexamples

noncomputable section

universe u

/-- The second hybrid exactly as printed in Lemma 3.3 and inherited by
Corollary 3.4, expressed in the first window's coordinate frame:
`β'_L ∪ α_R`, where `β'_L` is the false-shore part of `right`, translated
by `-translation`, and `α_R` is the true-shore part of `left`.

This is deliberately not the repaired natural-frame second hybrid used by
`bondWindowMovieLemma`. -/
def printedSecondHybridRaw
    {d : ℕ} {Label : Type u}
    (window : Geometry.Window d)
    (translation : Geometry.Position d)
    (left right : RawAssembly d (GluePort Label)) :
    RawAssembly d (GluePort Label) :=
  fun p =>
    if window p then left p else right.translate (-translation) p

/-- Literal semantic form of Corollary 3.4 over the repository's
finite-or-omega source histories and bond-forming submovie relation.

The two shore hypotheses encode the paper's requirement that `α_L` and
`β_L` are the components containing the fixed seed.  No seed-event movie or
`SeedBondClear` repair is added.  In particular, the second conclusion is the
printed first-frame assembly `β'_L ∪ α_R`, not the repaired second-source-frame
assembly. -/
def PrintedCorollaryThreeFour : Prop :=
  ∀ {d : ℕ} {Label : Type u} [DecidableEq Label]
      (S : System d Label)
      (window : Geometry.Window d)
      (translation : Geometry.Position d)
      (left right : SeededSource S),
    S.seed.support ⊆ window.shore false →
    S.seed.support ⊆ (window.translate translation).shore false →
    BondMoviesAgreeUpToTranslation S left right window translation →
    (∃ first : S.State,
        S.Produces S.seedState first ∧
          first.1 = hybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)) ∧
      ∃ second : S.State,
        S.Produces S.seedState second ∧
          second.1 = printedSecondHybridRaw window translation
            (left.resultRaw S) (right.resultRaw S)

/-- The finite zero-placement source used twice in the translated-seed
counterexample. -/
def translatedSeedSource : SeededSource TranslatedSeed.system :=
  .finite TranslatedSeed.system.seedState [] TranslatedSeed.seedRun

@[simp]
theorem translatedSeedSource_resultRaw :
    translatedSeedSource.resultRaw TranslatedSeed.system =
      TranslatedSeed.rawSeed := rfl

end

end PrintedErrata

end Negative

end Tile


