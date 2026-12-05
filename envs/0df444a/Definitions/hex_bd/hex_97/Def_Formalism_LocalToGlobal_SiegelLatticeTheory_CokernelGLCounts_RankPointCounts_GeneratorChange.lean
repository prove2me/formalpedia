-- Prove2me | Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T23:25:37.501357+00:00
-- url     : https://prove2.me/theorems/bd9725c5-f8db-57af-a196-5affb1d96ff4
-- title:
--   Generator Change
-- statement:
--   Definitions and structural lemmas for Generator Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/GeneratorChange.lean

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
section Comb
def comb {ι κ : Type*} [Fintype ι] (A : Matrix ι κ E) (v : ι → V) : κ → V := fun k => ∑ i, A i k • v i
end Comb
section Change
open Formalism.L2.SG.Pf.BBTie
variable {r : ℕ}
def chg (t : Term V M r) (f'' : Fin (r + 1) → V) : Term V M r := ⟨t.abelian₂, t.f, f'', t.T, t.T'⟩
end Change
section Main
open Formalism.L2.SG.Pf.BBTie
variable {r : ℕ}
end Main
end Formalism.L2.SG.Pf.GeneratorChange


