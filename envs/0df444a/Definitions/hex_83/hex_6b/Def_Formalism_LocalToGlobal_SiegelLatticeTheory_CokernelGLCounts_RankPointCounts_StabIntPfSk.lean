-- Prove2me | Definitions.hex_83.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfSk
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfSk
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:09.927637+00:00
-- url     : https://prove2.me/theorems/836bbb84-8a81-5b49-85e0-afcff6dccfce
-- title:
--   Stab Int Pf Sk
-- statement:
--   Definitions and structural lemmas for Stab Int Pf Sk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StabIntPfSk.lean

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_76.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfGrp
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
abbrev FI : Type := FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
def qq : Ideal (𝓞 D.host.E) := Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)}
def ddPow (k : ℕ) : FI D := ddS D ^ (-(k : ℤ))
def qdPow (k : ℕ) : FI D := (qq D : FI D) * ddPow D k
def bt (b : MatR D) (i j : Fin (D.R.rS + 1)) : D.host.E :=
  (-1) ^ (D.R.rS - i.val) * b i j * (-1) ^ (D.R.rS - j.val)
def EntryShape (a b : MatR D) : Prop :=
  ∀ i j : Fin (D.R.rS + 1), j < i →
    a i j ∈ ddPow D (i.val - j.val) ∧ bt D b j i ∈ ddPow D (i.val - j.val) ∧
      a i j - D.conjF (bt D b j i) ∈ qdPow D (i.val - j.val)
def LocMem (p : PlF D) (I : FI D) (x : D.host.E) : Prop :=
  (D.s.atP p).ιE x ∈ Submodule.span (D.s.atP p).O ((D.s.atP p).ιE '' (I : Set D.host.E))
def LocEntryShape (p : PlF D) (a b : MatR D) : Prop :=
  ∀ i j : Fin (D.R.rS + 1), j < i →
    LocMem D p (ddPow D (i.val - j.val)) (a i j) ∧ LocMem D p (ddPow D (i.val - j.val)) (bt D b j i) ∧
      LocMem D p (qdPow D (i.val - j.val)) (a i j - D.conjF (bt D b j i))
def LocShapeL : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D),
    (∀ q, Agree δ M q) → (M p).split = none → ∀ a b : MatR D, IsLoUni a → IsUpUni b →
      (Formalism.MainNotions.S.TieN.IntLow (M p) (StabShape.lOf δ M p a b) ∧ Formalism.MainNotions.S.TieN.IntUp (M p) (StabShape.ρOf δ M p a b) ↔
        LocEntryShape D p a b)
def LocShapeG : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (p : PlF D),
    (∀ q, Agree δ M q) → (M p).split.isSome → ∀ a b : MatR D, IsLoUni a → IsUpUni b →
      (Formalism.MainNotions.S.TieN.IntLow (M p) (StabShape.lOf δ M p a b) ∧ Formalism.MainNotions.S.TieN.IntUp (M p) (StabShape.ρOf δ M p a b) ↔
        LocEntryShape D p a b)
def LocGlob : Prop :=
  ∀ I : FI D, I ≠ 0 → ∀ x : D.host.E, (∀ p, LocMem D p I x) ↔ x ∈ I
def ShapeNZ : Prop := (∀ k, ddPow D k ≠ 0) ∧ ∀ k, qdPow D k ≠ 0
def StabIntShapeC : Prop :=
  ∀ (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep),
    (∀ p, Agree δ M p) → ∀ (u u' : D.what₂.Word) (w : Point D.host.E (D.R.rS + 1)) (a : GLR D),
      a ∈ stabInt D u u' δ M w ↔ IsLoUni (a : MatR D) ∧ ∃ b : MatR D, IsUpUni b ∧
        (a : MatR D) * ptMat w * b = ptMat w ∧ EntryShape D a (b)
variable {D}
end Formalism.L2.SG.Pf.StabIntSh


