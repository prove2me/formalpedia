-- Prove2me | Definitions.hex_84.hex_97.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_XiOfSpec
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_XiOfSpec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:40:11.239372+00:00
-- url     : https://prove2.me/theorems/849715fc-0c77-5ca1-ab0e-6f80a2a0158a
-- title:
--   Xi Of Spec
-- statement:
--   Definitions and structural lemmas for Xi Of Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/XiOfSpec.lean

import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
  (ThF : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) Kc)
def volE (v : X.Pl) (j : ℕ) (L : (X.Pj j).Tup) (L' : (X.Pj (j + 1)).Tup) : ℤ :=
  (NN X.G.P.m X.t j : ℤ) * len X v (j + 1) L' - (NN X.G.P.m X.t (j + 1) : ℤ) * len X v j L
abbrev XiTy (v : X.Pl) (j : ℕ) : Type :=
  Aw X v j → ((Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v) → ℚ) →+ MvPowerSeries (X.ZA j) Kc)
def IsXi (v : X.Pl) (j : ℕ) (Ξ : XiTy X Kc v j) : Prop :=
  ∃ u u' : X.G.Kf, X.vEqK u 0 ∧ X.vEqK u' 0 ∧
    ∀ (La : X.Lt j) (La' : X.Lt (j + 1)), (X.Pj j).IsLatTup La.2 → (X.Pj (j + 1)).IsLatTup La'.2 →
      ThF j La La' = (u ^ (len X v j La.2) * u' ^ (len X v (j + 1) La'.2) *
        (p : X.G.Kf) ^ (-(((X.G.P.n' v / 2 : ℕ) : ℤ) * volE X v j La.2 La'.2))) •
        Ξ (aw X v j La La') (X.ind v j La.2 La'.2)
def XiEx (v : X.Pl) (j : ℕ) : Prop := ∃ Ξ : XiTy X Kc v j, IsXi X Kc ThF v j Ξ
def xiOf (v : X.Pl) (j : ℕ) : XiTy X Kc v j := by
  classical exact if h : XiEx X Kc ThF v j then Classical.choose h else fun _ => 0
end Formalism.L2.G.Pend


