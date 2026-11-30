-- Prove2me | Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:32.343102+00:00
-- url     : https://prove2.me/theorems/fbd62a59-9274-599a-a0df-a5153529e3a5
-- title:
--   Sign Cone Weight Support Bound
-- statement:
--   Definitions and structural lemmas for Sign Cone Weight Support Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
namespace GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}
def rk (e : Fin m → SignType) : ℕ := (Finset.univ.filter fun j => e j ≠ 0).card
open Classical in

noncomputable def lo (S : Finset (Fin m → SignType)) : Fin m → SignType :=
  if h : S.Nonempty then (S.exists_min_image rk h).choose else 0
open Classical in

noncomputable def hi (S : Finset (Fin m → SignType)) : Fin m → SignType :=
  if h : S.Nonempty then (S.exists_max_image rk h).choose else 0
noncomputable def tg (ε : SignType) (i : Fin m) (c : Finset (Fin m → SignType)) : Fin m → SignType :=
  if (c.filter fun e => e i = -ε).Nonempty then Function.update (lo (c.filter fun e => e i = -ε)) i 0
  else Function.update (hi (insert 0 (c.filter fun e => e i = 0))) i ε
end GlobalTheory.CompanionTheory.SignChain


