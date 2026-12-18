-- Prove2me | Definitions.hex_61.hex_d6.Def_PropRankAgg_SPJR
-- name    : PropRankAgg_SPJR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:05.289662+00:00
-- url     : https://prove2.me/theorems/61d69254-feea-5cae-a265-cb53eed4be60
-- title:
--   sPJR (Definition 2.3)
-- statement:
--   A ranking $\rhd$ satisfies **strong proportional justified representation** for $R$ if $\left|A(\rhd) \cap \bigcup_{\succ : S(\succ) > 0} A(\succ)\right| \ge \lfloor |S| \binom m2 \rfloor$ for every subprofile $S$ of $R$.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Definition 2.3, p. 6 (PDF 7)

import Mathlib
import Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- **Strong proportional justified representation** (Definition 2.3, arXiv:2508.16177v2, p. 6,
PDF 7): `▷` satisfies sPJR for `R` if
`|A(▷) ∩ ⋃_{≻ ∈ ℛ : S(≻) > 0} A(≻)| ≥ ⌊|S| · C(m,2)⌋` for all subprofiles `S` of `R`. -/
def SPJR {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : Prop :=
  ∀ S : Ranking m → ℝ, IsSubprofile R S →
    ⌊size S * (m.choose 2 : ℝ)⌋ ≤
      ((pairSet o ∩ (Finset.univ.filter (fun p => 0 < S p)).biUnion pairSet).card : ℤ)

end PropRankAgg


