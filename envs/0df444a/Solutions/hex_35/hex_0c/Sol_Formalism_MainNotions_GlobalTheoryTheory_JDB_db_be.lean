-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.db_be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:00:22.361399+00:00
-- url     : https://prove2.me/submissions/0e07a3cd-f913-4e02-ab04-9f69a989d93f

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_2a.hex_4c.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_bN
import Theorems.hex_9c.hex_56.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_wj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {D : D7} (L : SizeData₂ D) (ρ : D.what₂.Tau) (j : ℕ) (hj : j < D.R.m) :
    StandardLattice.bN D ρ j < wj D (j + 1) ρ ∧ wj D (j + 1) ρ - StandardLattice.bN D ρ j ≤ L.etaSz := by
  rw [db_wj ρ j hj, db_bN ρ j hj]
  have h1 := (D.hc ρ).gap_be ⟨j, hj⟩
  have h2 : (((((D.R.t : ℚ) + 3) / 2 : ℚ)) : ℝ) ≤
      (((D.hc ρ).e ⟨j, hj⟩ - (D.hc ρ).b ⟨j, hj⟩ : ℚ) : ℝ) := by exact_mod_cast h1
  push_cast at h2
  have ht : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have h3 := L.be_close ρ ⟨j, hj⟩ ⟨j, hj⟩
  push_cast at h3
  have h4 := (abs_le.mp h3).1
  constructor <;> linarith
end Formalism.MainNotions.GlobalTheoryTheory.JDB
