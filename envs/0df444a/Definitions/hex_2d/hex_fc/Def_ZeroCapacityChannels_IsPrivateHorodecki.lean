-- Prove2me | Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki
-- name    : ZeroCapacityChannels_IsPrivateHorodecki
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:52.420222+00:00
-- url     : https://prove2.me/theorems/2dfc4d48-32b3-5e6d-a5fb-41be385cfa22
-- title:
--   Private Horodecki channels: PPT with positive private capacity
-- statement:
--   A **private Horodecki channel** (p. 6) is a Horodecki channel, that is one whose Choi matrix is PPT, with nonzero private capacity $P(\mathcal N)>0$.
--
--   **Formalization Note** $P$ is the regularized private capacity of `ZeroCapacityChannels.P`. That Horodecki channels have $Q=0$ is a cited fact (refs 14, 15), not part of the definition. The theorems state it as a conclusion where the paper uses it.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, p. 6 (PDF 6)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2, p. 6
(PDF 6): "While Horodecki channels have zero quantum capacity, examples of such channels with
nonzero private capacity are known (18, 19). One of the two zero-capacity channels we will
combine to give positive joint capacity is such a 'private Horodecki channel' `N_H`".
-/

namespace ZeroCapacityChannels

/-- A private Horodecki channel (p. 6): a Horodecki (PPT) channel with nonzero (hence positive)
private capacity `P(N) > 0`. -/
def IsPrivateHorodecki {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : Prop :=
  IsPPTChannel N ∧ 0 < P N

end ZeroCapacityChannels


