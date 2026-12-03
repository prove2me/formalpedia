-- Prove2me | Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpStmt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:08:27.968+00:00
-- url     : https://prove2.me/theorems/ffd7ed65-a42f-52a7-99e6-2743c7d72c7f
-- title:
--   Term Op Stmt
-- statement:
--   Definitions and structural lemmas for Term Op Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/TermOpStmt.lean

import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
namespace Formalism.L2.SG.TermOp
section Stmt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
variable (F0 F0') in

def KExpansion (hK : X.LevelSubgroupCharacter) (Dt Dt' : Set X.B.I.GA) : Prop :=
  ∃ K : CM cs' →L[ℂ] CM cs,
    HasSum (fun t : GTerm X u u' F0 F0' what₂ rows' => aTerm cs cs' FdN FdN' t) K ∧
    ∀ (T : Cu X u hK) (T' : Cu X u' hK),
      Kform X u u' hK Dt Dt' FdN FdN' T T' = inner ℂ (K (sharp hK cs' T')) (sharp hK cs T)
variable (F0 F0') in

def AbsConvT : Prop := (tOf F0 F0' TR cs cs' FdN FdN').AbsConv
variable (F0 F0') in

def LemmaV : Prop :=
  ∀ t : GTerm X u u' F0 F0' what₂ rows', ¬ t.relevant → aTerm cs cs' FdN FdN' t = 0
variable (F0 F0') in

def NormExpSat : Prop :=
  (tOf F0 F0' TR cs cs' FdN FdN').NormExpansionOn
      (tOf F0 F0' TR cs cs' FdN FdN').genSet ∧
    (tOf F0 F0' TR cs cs' FdN FdN').NormExpansionOn
      (tOf F0 F0' TR cs cs' FdN FdN').ngSet
variable (F0 F0') in

def ChiNIndep : Prop :=
  ∀ (t : GTerm X u u' F0 F0' what₂ rows') (ρ : cs.Cl) (ρ' : cs'.Cl), cs.lamOf ρ = t.lam → cs'.lamOf ρ' = t.lam' →
    kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) t.pt ∈ X.K2 →
      chiN X (kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) t.pt) =
        chiN X (kOf X u u' (cs.h (cs.base t.lam) : X.B.I.Gf) (cs'.h (cs'.base t.lam') : X.B.I.Gf) t.pt)
variable (F0 F0') in

def AmpWellDef : Prop :=
  ∀ (ρ : cs.Cl) (ρ' : cs'.Cl) (p q : GCar X u u' F0 F0' (cs.lamOf ρ) (cs'.lamOf ρ')),
    GRel X u u' F0 F0' (cs.lamOf ρ) (cs'.lamOf ρ') p q →
    ∀ Ωp Ωq : Set X.B.I.Ginf,
      Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROset X F0 F0' (cs.lamOf ρ) (cs'.lamOf ρ') p.1.2) Ωp →
      Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROset X F0 F0' (cs.lamOf ρ) (cs'.lamOf ρ') q.1.2) Ωq →
      OOInt (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωp (X.Wu u) (X.Wu u') p.1.1.1 →
      (kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) p.1.1 ∈ X.K2 ↔
        kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) q.1.1 ∈ X.K2) ∧
      (kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) p.1.1 ∈ X.K2 →
        (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
         X.chi2 (kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) p.1.1) •
            OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωp (X.Wu u) (X.Wu u') p.1.1.1 =
          X.chi2 (kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) q.1.1) •
            OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωq (X.Wu u) (X.Wu u') q.1.1.1) ∧
        (haveI := FiniteDimensional.complete ℂ (X.Vpi u)
         chiN X (kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) p.1.1) •
            OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωp (X.Wu u) (X.Wu u') p.1.1.1 =
          chiN X (kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) q.1.1) •
            OO (Formalism.L2.SG.ProjRows.muInf X.B.I) Ωq (X.Wu u) (X.Wu u') q.1.1.1))
variable (F0 F0') in

def IdCellOff : Prop :=
  u ≠ u' → HasSum (fun t : {t : GTerm X u u' F0 F0' what₂ rows' // t.isId} =>
    aTerm cs cs' FdN FdN' t.1) 0
end Stmt
section IdCell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (FdN : Set X.B.I.Ginf)
variable (F0) in

def IdCellDiag : Prop :=
  Formalism.L2.SG.HidaSetting.IsSFund X.B.I (NOinf X u) FdN →
  HasSum (fun t : {t : GTerm X u u F0 F0 what₂ what₂ // t.isId} => aTerm cs cs FdN FdN t.1)
    (ContinuousLinearMap.id ℂ (CM cs))
end IdCell
end Formalism.L2.SG.TermOp


