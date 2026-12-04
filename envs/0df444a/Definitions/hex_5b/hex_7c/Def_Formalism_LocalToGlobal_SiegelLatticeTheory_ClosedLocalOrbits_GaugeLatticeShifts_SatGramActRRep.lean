-- Prove2me | Definitions.hex_5b.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActRRep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:12:20.59141+00:00
-- url     : https://prove2.me/theorems/5b7c6b7b-41bc-56bd-a465-a9abb6da98e8
-- title:
--   Sat Gram Act RRep
-- statement:
--   Definitions and structural lemmas for Sat Gram Act RRep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SatGramActRRep.lean

import Mathlib
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.NormCut
namespace Formalism.L2.SG.Pf.SatGramRep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Rel
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
end Rel
section Steps
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows')
def IotaRep : Prop :=
  ∀ (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V), Λ ∈ what₂ → Λ' ∈ rows' → ∀ p q : GCar X u u' F0 F0' Λ Λ',
    GRel X u u' F0 F0' Λ Λ' p q →
      levi TR (kOf X u u' (cs.h (cs.base Λ) : X.B.I.Gf) (cs'.h (cs'.base Λ') : X.B.I.Gf) q.1.1) =
        levi TR (kOf X u u' (cs.h (cs.base Λ) : X.B.I.Gf) (cs'.h (cs'.base Λ') : X.B.I.Gf) p.1.1)
def AmpRepN : Prop :=
  ∀ (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V), Λ ∈ what₂ → Λ' ∈ rows' → ∀ p q : GCar X u u' F0 F0' Λ Λ',
    GRel X u u' F0 F0' Λ Λ' p q →
    ∀ Ωp Ωq : Set X.B.I.Ginf,
      Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROset X F0 F0' Λ Λ' p.1.2) Ωp →
      Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROset X F0 F0' Λ Λ' q.1.2) Ωq →
      OOInt (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωp (X.Wu u) (X.Wu u') p.1.1.1 →
      (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
       chiN X (kOf X u u' (cs.h (cs.base Λ) : X.B.I.Gf) (cs'.h (cs'.base Λ') : X.B.I.Gf) p.1.1) •
          OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωp (X.Wu u) (X.Wu u') p.1.1.1 =
        chiN X (kOf X u u' (cs.h (cs.base Λ) : X.B.I.Gf) (cs'.h (cs'.base Λ') : X.B.I.Gf) q.1.1) •
          OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωq (X.Wu u) (X.Wu u') q.1.1.1)
variable {F0 F0' TR cs cs'}
end Steps
section Closed
open Formalism.L2.SG.Full
def IotaRepC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    IotaRep (what₂ := Y.what₂ u) (rows' := Y.what₂ u') (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u')
def AmpRepNC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    AmpRepN (what₂ := Y.what₂ u) (rows' := Y.what₂ u') (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u')
end Closed
end Formalism.L2.SG.Pf.SatGramRep


