-- Prove2me | Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T05:46:59.884416+00:00
-- url     : https://prove2.me/theorems/6f90af0f-a3f2-4942-bb19-6158f150c013
-- title:
--   Four Parts
-- statement:
--   Definitions and structural lemmas for Four Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/FourParts.lean

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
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
namespace Formalism.L2.SG.FourParts
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def InSF {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : Prop :=
  (∀ a : Fin r, F'.fl.e a - F.fl.e a ∈ Xflag F a.val) ∧ F'.fl.z - F.fl.z ∈ Xsp F
def IsIdF (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : Prop :=
  ∃ n ∈ NLam Λ F, (∀ a, n (F.fl.e a) = F'.fl.e a) ∧ n F.fl.z - F'.fl.z ∈ Xsp F
variable (Λ : Submodule (𝓞 E) S.V) {T T' : E} (F : LFlag S r T) (P : LFlag S r T' → Prop)
def IsInS (t : TermQ Λ F P) : Prop := ∃ F', Rep Λ F P t F' ∧ InSF F F'
def IsIdT (t : TermQ Λ F P) : Prop := ∃ F', Rep Λ F P t F' ∧ IsIdF Λ F F'
def InSFun : Prop := ∀ x y : Carrier P, Rel Λ F P x y → (InSF F x.1 ↔ InSF F y.1)
def IdIffInS (K : Type) [Field K] [Algebra K E] : Prop :=
  ∀ x : Carrier P, Relevant K F.fl x.1.fl → InSF F x.1 → IsIdF Λ F x.1
def InSRel (K : Type) [Field K] [Algebra K E] : Prop :=
  ∀ x : Carrier P, InSF F x.1 → Relevant K F.fl x.1.fl
variable {Λ F P}
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def termInS (t : Term D u u' F0 what₂) : Prop := IsInS _ _ _ t.cls
def termIsId (t : Term D u u' F0 what₂) : Prop := IsIdT _ _ _ t.cls
variable (D u u' F0 what₂)
def relSet : Set (Term D u u' F0 what₂) := {t | t.relevant}
def idSet : Set (Term D u u' F0 what₂) := {t | t.relevant ∧ termInS t}
def degSet : Set (Term D u u' F0 what₂) := {t | t.relevant ∧ t.G = 0 ∧ ¬ termInS t}
def ngSet : Set (Term D u u' F0 what₂) := {t | t.relevant ∧ t.G ≠ 0 ∧ ¬ t.generic}
def genSet : Set (Term D u u' F0 what₂) := {t | t.relevant ∧ t.G ≠ 0 ∧ t.generic}
variable {D u u' F0 what₂}
variable (D)
def FourParts (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)),
    IsRowReps D F0 what₂ →
      idSet D u u' F0 what₂ ∪ degSet D u u' F0 what₂ ∪ ngSet D u u' F0 what₂ ∪ genSet D u u' F0 what₂ =
        relSet D u u' F0 what₂ ∧
      Disjoint (idSet D u u' F0 what₂) (degSet D u u' F0 what₂) ∧
      Disjoint (idSet D u u' F0 what₂) (ngSet D u u' F0 what₂) ∧
      Disjoint (idSet D u u' F0 what₂) (genSet D u u' F0 what₂) ∧
      Disjoint (degSet D u u' F0 what₂) (ngSet D u u' F0 what₂) ∧
      Disjoint (degSet D u u' F0 what₂) (genSet D u u' F0 what₂) ∧
      Disjoint (ngSet D u u' F0 what₂) (genSet D u u' F0 what₂) ∧
      idSet D u u' F0 what₂ ⊆ {t | t.G = 0}
def TermInSFun (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → InSFun Λ (lf D F0) (PD D Λ (lf D F0) u')
def TermIdIffInS (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → IdIffInS Λ (lf D F0) (PD D Λ (lf D F0) u') D.host.F
def TermInSRel (u u' : D.what₂.Word) : Prop :=
  ∀ (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → InSRel (lf D F0) (PD D Λ (lf D F0) u') D.host.F
variable {D}
end D7
end Formalism.L2.SG.FourParts


