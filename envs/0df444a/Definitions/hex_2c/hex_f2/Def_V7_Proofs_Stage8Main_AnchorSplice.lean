-- Prove2me | Definitions.hex_2c.hex_f2.Def_V7_Proofs_Stage8Main_AnchorSplice
-- name    : V7_Proofs_Stage8Main_AnchorSplice
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:19:28.628303+00:00
-- url     : https://prove2.me/theorems/2cf21d40-c6be-52c3-a3e0-4e82b207a639
-- title:
--   Anchor Splice
-- statement:
--   Definitions and structural lemmas for Anchor Splice, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/AnchorSplice.lean

import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
import Definitions.hex_af.hex_df.Def_V7_Proofs_Anchor
set_option autoImplicit true
namespace V7.Stage8Main
def runtimeDataFromAnchor (input : MethodInput d) (hp : 1 < input.p)
    (heps : 0 < input.eps) (hM0 : 0 < input.M0) (cached : CachedPair d)
    (G : ℝ) (hGdef : G = lpNorm (conjugateExponent input.p)
      cached.observation.gradient) (hG : 0 < G)
    (anchorResult : O3.AnchorResult d) : RuntimeData d :=
  { input := input
    hp := hp
    heps := heps
    hM0 := hM0
    cached := cached
    G := G
    G_eq := hGdef
    hG := hG
    anchorEpoch := anchorResult.epoch
    anchorTrace := anchorResult.observations }
end V7.Stage8Main


