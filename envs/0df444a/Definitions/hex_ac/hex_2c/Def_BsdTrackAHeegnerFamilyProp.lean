-- Prove2me | Definitions.hex_ac.hex_2c.Def_BsdTrackAHeegnerFamilyProp
-- name    : BsdTrackAHeegnerFamilyProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T04:02:09.314408+00:00
-- url     : https://prove2.me/theorems/ac2ce03c-9cc5-53ee-bdeb-d3ffd877a27b
-- title:
--   Heegner point family data predicate in Track A
-- statement:
--   For a positive conductor $c \in \mathbb{N}$ and a norm-compatibility proposition $P_{\mathrm{norm}}$, the Track A Heegner family condition is stated as
--
--   $$c > 0 \implies P_{\mathrm{norm}}.$$
--
--   This predicate records the norm-compatibility hypothesis along ring class towers in Track A.

def BsdTrackAHeegnerFamilyProp (conductor : Nat) (hasNormCompatiblePoints : Prop) : Prop := conductor > 0 -> hasNormCompatiblePoints


