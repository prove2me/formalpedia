-- Prove2me | Definitions.hex_6b.hex_e8.Def_BsdTrackCGU31KlingenProp
-- name    : BsdTrackCGU31KlingenProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T04:02:38.344176+00:00
-- url     : https://prove2.me/theorems/6be8631a-f9d8-5335-ae05-9e7b268df843
-- title:
--   GU(3,1) Klingen Eisenstein vanishing predicate in Track C
-- statement:
--   For a prime $p > 1$, constant-term vanishing $V_{\mathrm{Klingen}}$, and a non-ordinary branch condition $B_{\mathrm{nonord}}$, the Track C implication is
--
--   $$p > 1 \implies V_{\mathrm{Klingen}} \implies B_{\mathrm{nonord}}.$$
--
--   This predicate models Xin Wan's $\mathrm{GU}(3,1)$ Klingen Eisenstein congruence setup.

def BsdTrackCGU31KlingenProp (prime : Nat) (vanishes nonOrd : Prop) : Prop := prime > 1 -> vanishes -> nonOrd


