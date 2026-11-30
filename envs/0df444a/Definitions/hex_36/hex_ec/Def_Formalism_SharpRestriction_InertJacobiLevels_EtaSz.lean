-- Prove2me | Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
-- name    : Formalism_SharpRestriction_InertJacobiLevels_EtaSz
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:26:42.008141+00:00
-- url     : https://prove2.me/theorems/36ecd1dc-c4f2-5025-a928-94fc57337d74
-- title:
--   Eta Sz
-- statement:
--   Definitions and structural lemmas for Eta Sz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/EtaSz.lean

import Definitions.hex_d2.hex_60.Def_Formalism_SharpRestriction_InertJacobiLevels_ExistsLarge
import Definitions.hex_ff.hex_9f.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAtY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
structure Shd0 where
  R : Ranks
  TTn : Finset ℕ
  T2 : Finset ℕ
  q : ℕ
  d : ℕ
  g : Fin 2 → ℕ
  pde : ℕ
  pde' : ℕ
  bits : ℕ → Bool
  etaSz : ℝ
  Sc : ℝ
  hP : ℕ → ℕ
  offS : ℕ → ℕ → ℝ
  kapI : KapI
  ep : ℕ → ℕ
def Shd0.shd (S : Shd0) (sc : Scale) (C : FC) : Shd where
  R := S.R
  TTn := S.TTn
  T2 := S.T2
  q := S.q
  d := S.d
  g := S.g
  pde := S.pde
  pde' := S.pde'
  bits := S.bits
  LaG := G.La C.GK sc
  etaSz := S.etaSz
  Sc := S.Sc
  hP := S.hP
  bs := fun h t => bsVal (2 ^ S.R.e) (h % 2 ^ S.R.e) (t % 2 ^ S.R.e)
  off := offShd S.R S.TTn sc S.offS
  kapI := S.kapI
  ep := S.ep
end Formalism.MainNotions.Inhab
end


