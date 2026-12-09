-- Prove2me | Definitions.hex_da.hex_8a.Def_DynBrooks_PartialCoinTrace
-- name    : DynBrooks_PartialCoinTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T12:44:13.159119+00:00
-- url     : https://prove2.me/theorems/da8a7d7f-8c15-516a-8cd1-b5457ed48ea6
-- title:
--   Finite-prefix requests for virtual word-RAM coin addresses
-- statement:
--   Each request is a function of the finite prefix of chronological coin answers already seen. A request returns a virtual address or indicates that the operation has stopped requesting words. A fresh request trace uses distinct addresses and never resumes after stopping. A chronological tape agrees with a virtual bank if each requested address contains the word read at that point.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Auxiliary semantics of the chronological coin instruction in DynBrooks_Machine for the live/background simulation, lines 2286–2303.

import Definitions.hex_c1.hex_7a.Def_DynBrooks_AdaptiveCoinRouting

namespace DynBrooks

/-- After a finite chronological prefix the simulation can request a virtual address
or finish making requests for this external operation. -/
abbrev CoinDemand (w : ℕ) := (n : ℕ) → (Fin n → BitVec w) → Option ℕ

def demandAt {w : ℕ} (g : CoinDemand w) (ω : ℕ → BitVec w) (n : ℕ) : Option ℕ :=
  g n (fun i => ω i)

/-- Requests form an initial segment and their addresses are pairwise distinct. -/
def FreshDemand {w : ℕ} (g : CoinDemand w) : Prop :=
  ∀ (ω : ℕ → BitVec w) (n a : ℕ), demandAt g ω n = some a →
    ∀ m < n, ∃ b, demandAt g ω m = some b ∧ b ≠ a

/-- The physical answers agree with the specified virtual bank at the requests
actually made. Values after the final request impose no condition. -/
def DemandMatches {w : ℕ} (g : CoinDemand w) (ω v : ℕ → BitVec w) : Prop :=
  ∀ n a, demandAt g ω n = some a → ω n = v a

end DynBrooks


