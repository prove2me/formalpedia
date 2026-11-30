-- Prove2me | Definitions.hex_3c.hex_ab.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_KernelEntryData
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:14:24.565327+00:00
-- url     : https://prove2.me/theorems/3cab6664-1657-5bfe-9fb8-34f9854329a6
-- title:
--   Kernel Entry Data
-- statement:
--   Definitions and structural lemmas for Kernel Entry Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/KernelEntryData.lean

import Definitions.hex_bc.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_KernelEntryData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.KernelEntryData
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
section
variable {p : ℕ} [Fact p.Prime]
end
section
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc)
end
section LeafEx
variable {K : Type} [Field K] (p : ℕ) {h : ℕ}
def PhiL (t : Fin h → PowerSeries K) : Fin h → PowerSeries K := fun i => PowerSeries.mk fun n =>
  (if i.val = 0 ∧ n = 1 then 1 else 0) -
    ∑ k ∈ Ico 1 (n + 1), PowerSeries.coeff n ((t (FormalGroupSystem.posSub i k)) ^ (p ^ (2 * k))) / (p : K) ^ k
def TL : ℕ → Fin h → PowerSeries K
  | 0 => fun _ => 0
  | N + 1 => PhiL p (TL N)
def tL (i : Fin h) : PowerSeries K := PowerSeries.mk fun n => PowerSeries.coeff n (TL p n i : PowerSeries K)
end LeafEx
section LeafUn
variable {K : Type} [Field K] (p : ℕ) {h : ℕ}
end LeafUn
section
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc)
def eXY (m : ℕ × ℕ →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (∑ x ∈ m.support, m x * x.1) + Finsupp.single 1 (∑ x ∈ m.support, m x * x.2)
end
section
variable (p : ℕ) {Kc : Type} [Field Kc] (Oc : Subring Kc)
end
section
variable (p : ℕ) {Kc : Type} [Field Kc]
end
section
variable {Kc : Type} [Field Kc] (Oc : Subring Kc)
variable (p : ℕ)
end
section
variable {p : ℕ} {Kc : Type} [Field Kc] {Oc : Subring Kc}
def DD (p : ℕ) (Oc : Subring Kc) (vp : Kc) (H : MvPowerSeries (Fin 2) Kc) : Prop :=
  ∀ n : Fin 2 →₀ ℕ, vp ^ n.degree * (p : Kc) ^ (n 1 / p) * MvPowerSeries.coeff n H ∈ Oc
end
end Formalism.MainNotions.KernelEntryData


