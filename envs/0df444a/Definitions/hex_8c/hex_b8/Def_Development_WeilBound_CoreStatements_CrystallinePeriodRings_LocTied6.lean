-- Prove2me | Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
-- name    : Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:38:07.044702+00:00
-- url     : https://prove2.me/theorems/8cb87071-9551-56d8-9da5-53d4d4c132f8
-- title:
--   Loc Tied6
-- statement:
--   Definitions and structural lemmas for Loc Tied6, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/LocTied6.lean

import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions
open Loc
open scoped Formalism.Per6
structure LocTied6 (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) where

  eB : P.R.B ≃+* Per6.Bcris l

  eD : P.R.BdR ≃+* Per6.BdR l

  zB : ∀ z : ℤ_[l], eB (algebraMap ℚ_[l] P.R.B (z : ℚ_[l])) = Per6.zB l z

  zD : ∀ z : ℤ_[l], eD (algebraMap ℚ_[l] P.R.BdR (z : ℚ_[l])) = Per6.zD l z

  om : ∀ x : Om l, ∃ y : Per6.BdRp l, eD (algebraMap (Om l) P.R.BdR x) = algebraMap (Per6.BdRp l) (Per6.BdR l) y ∧
    Per6.θD l y = ((x : Om l) : ℂ_[l])

  actB : ∀ (g : GQ l) (b : P.R.B), eB (P.actQ g b) = Per6.σB g (eB b)

  actD : ∀ (g : GQ l) (b : P.R.BdR), eD (P.actQdR g b) = Per6.σD g (eD b)

  frob : ∀ b : P.R.B, eB (P.φB b) = Per6.φB l (eB b)

  incl : Per6.IsCrisDR l ((eD.toRingHom.comp (P.ιB : P.R.B →+* P.R.BdR)).comp eB.symm.toRingHom)

  fil : ∀ (K : FinExt l) (a : ℤ) (x : P.R.BdR), x ∈ (P.PD K).Fil a ↔ eD x ∈ Per6.FilD l a

  t : ∃ y : Per6.BdRp l, Per6.IsLog l AI.ε y ∧ eD (P.ιB P.tB) = algebraMap (Per6.BdRp l) (Per6.BdR l) y

  ιA : ∀ a : Ainf l, eB (AI.ιA a) = Per6.aB l a
end Formalism.BasicNotions


