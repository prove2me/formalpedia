-- Prove2me | Definitions.hex_0d.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_HatZSecondProjTranspose
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_HatZSecondProjTranspose
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T00:11:55.10302+00:00
-- url     : https://prove2.me/theorems/0d7facfd-f637-56cf-94a8-0b5a1be17887
-- title:
--   Hat ZSecond Proj Transpose
-- statement:
--   Definitions and structural lemmas for Hat ZSecond Proj Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/HatZSecondProjTranspose.lean

import Definitions.hex_29.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_StepLiftG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
def rh1 (g : SplitG M.L) : M.R →+* F := (ph1 g).comp M.R.subtype
def rh2 (g : SplitG M.L) : M.R →+* F := (ph2 g).comp M.R.subtype
def crn (r : ℕ) (c : F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun a b => if a = Fin.last r ∧ b = Fin.last r then c else 0
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork


