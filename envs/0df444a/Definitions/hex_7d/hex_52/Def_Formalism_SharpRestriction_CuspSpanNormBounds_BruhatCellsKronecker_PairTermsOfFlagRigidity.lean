-- Prove2me | Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T08:00:00.389634+00:00
-- url     : https://prove2.me/theorems/7d524293-cd05-421b-9f6c-ddc469ac58a8
-- title:
--   Pair Terms Of Flag Rigidity
-- statement:
--   Definitions and structural lemmas for Pair Terms Of Flag Rigidity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PairTermsOfFlagRigidity.lean

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section HS
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
end HS
section Sizes
variable (D : D7) (large₂ : SizeData₂ D)
end Sizes
section B
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
end B
section Fam
variable {eps : ℝ} (Fm : FamP eps)
end Fam
section FlagsGen
open Formalism.MainNotions.S.Lat Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
def InSF {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') : Prop :=
  (∀ a : Fin r, F'.fl.e a - F.fl.e a ∈ Xflag F a.val) ∧ F'.fl.z - F.fl.z ∈ Xsp F
def Shape {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (c : Fin r → E) (ζ : E) : Prop :=
  (∀ a, c a ≠ 0) ∧ (∀ a : Fin r, F'.fl.e a - c a • F.fl.e a ∈ Xflag F a.val) ∧ F'.fl.z - ζ • F.fl.z ∈ Xsp F
end FlagsGen
section A
open Formalism.MainNotions.S.Lat Module
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
def FlagRigid (D : D7) (X : TermTie D) : Prop :=
  ∀ (u : D.what₂.Word) (t : D.s.Term u u), FrobeniusProjectedBounds.SameFlag (X.fl t) (X.fl' t) → D.s.relevant t → D.s.isId t
def RelScal (D : D7) (X : TermTie D) : Prop :=
  ∀ (u : D.what₂.Word) (t : D.s.Term u u) (c : Fin D.R.rS → D.host.E) (ζ : D.host.E),
    Shape (X.fl t) (X.fl' t) c ζ → D.s.relevant t → ∀ a, c a = ζ
def ZetaOne (D : D7) (X : TermTie D) : Prop :=
  ∀ (u : D.what₂.Word) (t : D.s.Term u u) (c : Fin D.R.rS → D.host.E) (ζ : D.host.E),
    Shape (X.fl t) (X.fl' t) c ζ → ζ = 1
def UnipExt (D : D7) (X : TermTie D) : Prop :=
  ∀ (u : D.what₂.Word) (t : D.s.Term u u), InSF (X.fl t) (X.fl' t) → D.s.isId t
end A
end Formalism.MainNotions.BridgeLemma
end


