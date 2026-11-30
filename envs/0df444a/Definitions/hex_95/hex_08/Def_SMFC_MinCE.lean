-- Prove2me | Definitions.hex_95.hex_08.Def_SMFC_MinCE
-- name    : SMFC_MinCE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:36:38.26893+00:00
-- url     : https://prove2.me/theorems/9508034b-cdd2-55b6-8abb-57d7cf2cb6ed
-- title:
--   Minimal counterexample (Seymour (5.2)-(5.8))
-- statement:
--   A **minimal counterexample** in the sense of Seymour 1977, (5.2)–(5.8), pp. 209–210. $\mathrm{MinCE}(\mathbf L)$ holds when:
--
--   1. $\mathbf L$ is a binary clutter with no $Q_6$ minor, $\mathbf L\ne\{\emptyset\}$, and $\mathbf L$ does not pack ($\neg\mathrm{PacksW}(\mathbf L,1)$);
--   2. every binary clutter (on the same element type) without a $Q_6$ minor and with fewer points than $\mathbf L$ is Mengerian — (5.3);
--   3. $\mathbf L_w$ packs whenever $\tau_w(\mathbf L)<\tau(\mathbf L)$ — (5.5);
--   4. $\mathbf L$ is critical — (5.6);
--   5. $\mathbf L_w$ packs whenever $\tau_w(\mathbf L)=\tau(\mathbf L)$, $\mathbf L_w$ is critical and $\sum_{u\in E(\mathbf L)}w(u)>|E(\mathbf L)|$ — (5.7);
--   6. $\mathbf L_w$ packs whenever $\tau_w(\mathbf L)=\tau(\mathbf L)$, $\mathbf L_w$ is critical, $\sum_u w(u)=|E(\mathbf L)|$ and $m_w(\mathbf L)>m(\mathbf L)$ — (5.8).
--
--   Replicated clutters $\mathbf L_w$ are described through weights $w$ (deletion is weight $0$, replication weight $2$), which is how Seymour's proof uses them.
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, JCTB 23, https://doi.org/10.1016/0095-8956(77)90031-4, pp. 209-210, (5.2)-(5.8)

import Mathlib
import Definitions.hex_eb.hex_16.Def_SMFC_Weights
import Definitions.hex_d1.hex_26.Def_SeymourMFMC_Binary_IsClutter
import Definitions.hex_59.hex_66.Def_SeymourMFMC_Binary_IsBinary
import Definitions.hex_ac.hex_aa.Def_SeymourMFMC_Binary_HasQ6Minor
import Definitions.hex_f1.hex_8c.Def_SeymourMFMC_Binary_IsCritical

namespace SeymourMFMC.Binary

/-- `MinCE L`: `L` is a minimal counterexample in the sense of Seymour 1977, (5.2)–(5.8),
pp. 209–210, with the minimality conditions on replicated clutters `L_w` expressed through
weights `w`. -/
structure MinCE {α : Type*} [DecidableEq α] (L : Finset (Finset α)) : Prop where
  clutter : IsClutter L
  binary : IsBinary L
  noQ6 : ¬ HasQ6Minor L
  ne_single : L ≠ {∅}
  not_packs : ¬ PacksW L (fun _ => 1)
  smaller_mengerian : ∀ L' : Finset (Finset α), IsClutter L' → IsBinary L' →
    ¬ HasQ6Minor L' → npts L' < npts L → IsMengerian L'
  tau_min : ∀ w : α → ℕ, tauW L w < tau L → PacksW L w
  critical : IsCritical L
  ground_max : ∀ w : α → ℕ, tauW L w = tau L → CritW L w →
    (ground L).card < ∑ u ∈ ground L, w u → PacksW L w
  m_max : ∀ w : α → ℕ, tauW L w = tau L → CritW L w →
    ∑ u ∈ ground L, w u = (ground L).card → msum L < mW L w → PacksW L w

end SeymourMFMC.Binary


