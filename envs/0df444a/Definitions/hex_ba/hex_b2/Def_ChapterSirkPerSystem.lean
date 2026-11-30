-- Prove2me | Definitions.hex_ba.hex_b2.Def_ChapterSirkPerSystem
-- name    : ChapterSirkPerSystem
-- status  : Definition
-- author  : @leonardopedro
-- created : 2026-09-10T02:53:14.339981+00:00
-- url     : https://prove2.me/theorems/bab2aab4-a68e-4844-8165-2db662b26475
-- title:
--   ChapterSirkPerSystem
-- statement:
--   Formal definitions for the timepiece Lean 4 formalization (module `BookProof.SirkPerSystem`, source chapter `BookProof/ChapterSirkPerSystem.lean`).
-- source:
--   https://github.com/leonardopedro/timepiece/blob/61595bc/BookProof/ChapterSirkPerSystem.lean

import Mathlib
import Definitions.hex_99.hex_7d.Def_ChapterH4
import Definitions.hex_2d.hex_ef.Def_ChapterH9
import Definitions.hex_05.hex_ca.Def_ChapterSirkSpectralGeometry
import Definitions.hex_5f.hex_40.Def_ChapterHashimotoShiftInvert
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_e3.hex_f6.Def_ChapterNavierStokesHashimoto
import Definitions.hex_4f.hex_ee.Def_ChapterNavierStokesDiffHashimoto
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Definitions.hex_58.hex_3f.Def_ChapterNavierStokesLagrangianKatoRellich

/-!
# Chapter SirkPerSystem — aggregation bundle

`BookProof.ChapterSirkPerSystem` has no definition material of its own (all 7 of
its declarations are node theorems); its theorem statements use names from the
upstream chapters listed above.  This bundle has no declarations of its own — it
only pulls those upstream `Definitions.Def_*` modules into scope so the
`Thm_BookProof_ChapterSirkPerSystem_*` stubs and their solutions compile against
`import Definitions.Def_ChapterSirkPerSystem`.
-/

noncomputable section

namespace BookProof.ChapterSirkPerSystem

end BookProof.ChapterSirkPerSystem


