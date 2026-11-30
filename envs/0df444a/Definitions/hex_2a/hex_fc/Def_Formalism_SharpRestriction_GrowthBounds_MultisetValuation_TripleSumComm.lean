-- Prove2me | Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:23:26.721714+00:00
-- url     : https://prove2.me/theorems/2afc002a-4514-45e2-907d-33a8fb833acd
-- title:
--   Triple Sum Comm
-- statement:
--   Definitions and structural lemmas for Triple Sum Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
def MuAltH (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K'), vp ^ (p ^ 2 - 1) = (p : K') →
    ∀ μ : PowerSeries K', PowerSeries.constantCoeff μ = 0 →
      (PowerSeries.subst μ (lamF p vp) : PowerSeries K') = PowerSeries.X →
      ∀ n, ∃ y ∈ Rp p K' vp, PowerSeries.coeff n μ - PowerSeries.coeff n (altF K' p) = (p : K') * y
def DualH (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n' : ℕ) (B : OmBasis p n'), Even n' → ∀ a b : Fin n', a.val % 2 = b.val % 2 →
    ∑ r, (sigW p)^[a.val] (B.omS r) * (sigW p)^[b.val] (B.om r) = if a = b then 1 else 0
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']
abbrev Pev (n' : ℕ) : Finset (Fin n') := univ.filter fun s : Fin n' => ¬ IsOddPos s
abbrev Pod (n' : ℕ) : Finset (Fin n') := univ.filter fun s : Fin n' => IsOddPos s
end Formalism.MainNotions.FormalGroupSystem.Pf


