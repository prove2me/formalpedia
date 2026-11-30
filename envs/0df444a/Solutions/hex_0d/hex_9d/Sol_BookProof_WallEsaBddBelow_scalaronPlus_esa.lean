-- Prove2me | solution 1 for BookProof.WallEsaBddBelow.scalaronPlus_esa
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-18T11:58:27.53838+00:00
-- url     : https://prove2.me/submissions/35f5e7ac-a532-4e04-9b86-4ee189a666ec

-- Generated from ChapterWallEsaBddBelow.lean — solution of BookProof.WallEsaBddBelow.scalaronPlus_esa
import Mathlib
import Definitions.hex_9f.hex_bb.Def_ChapterWallEsaBddBelow
import Theorems.hex_d4.hex_92.Thm_BookProof_WallEsaBddBelow_wallHam_essentiallySelfAdjoint_of_bddBelow
import Theorems.hex_45.hex_df.Thm_BookProof_ScalaronEsa_contDiff_starobinskyV
import Theorems.hex_99.hex_0f.Thm_BookProof_Starobinsky_starobinskyV_nonneg
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_85.hex_0c.Def_ChapterKatoRellichDeficiency
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
open BookProof.WallEsaBddBelow




open MeasureTheory SchwartzMap Set
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.KatoRellich BookProof.StoneBridge BookProof.EsaClosure
open BookProof.ChapterStoneResolvent
open BookProof.ScalaronEsa
open BookProof.ScalaronWallEsa
open BookProof.Starobinsky

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution {M alpha : ℝ} (halpha : 0 < alpha) (W : ℝ → ℝ)
    (hW : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W) {c : ℝ} (hWc : ∀ x, -c ≤ W x) :
    EssentiallySelfAdjointOn (ccDomain ℝ)
      (wallHam (fun phi => BookProof.Starobinsky.starobinskyV M alpha phi + W phi)
        ((BookProof.ScalaronEsa.contDiff_starobinskyV M alpha).add hW)) :=
  wallHam_essentiallySelfAdjoint_of_bddBelow _ _
    (c := c) fun phi => by
      have h1 := BookProof.Starobinsky.starobinskyV_nonneg (M := M) halpha phi
      have h2 := hWc phi
      linarith
