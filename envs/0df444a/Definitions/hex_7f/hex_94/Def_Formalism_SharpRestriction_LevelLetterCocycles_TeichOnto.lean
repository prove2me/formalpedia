-- Prove2me | Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:18.294104+00:00
-- url     : https://prove2.me/theorems/7f94ad38-d952-5178-bf58-ef7d365dd46d
-- title:
--   Teich Onto
-- statement:
--   Definitions and structural lemmas for Teich Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TeichOnto.lean

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing
def TeichOnto (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a : ZMod p, a ≠ 0 → ∃ j : DeltaT p, PadicInt.toZMod (j.1 : ℤ_[p]) = a
def ComplMax : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ),
    (p : O) ∈ maximalIdeal O → (p : O) ≠ 0 → IsAdicComplete (Ideal.span {(p : O)}) O →
      IsAdicComplete (maximalIdeal O) O
def zpEquiv {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) : ℤ_[p] ≃+* ℤ_[q] := by
  subst h
  exact RingEquiv.refl _
def ιZrec {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) :
    ℤ_[(P.PD K).p] →+* ↥(OL LL) :=
  (algebraMap ℤ_[l] ↥(OL LL)).comp (zpEquiv (P.PD_p K)).toRingHom
def UTieRec (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (h : CaseA K LL), 5 ≤ l →
    ∃ uZ : ℤ_[((D.loc l).PD K).p]ˣ, ((uZ : ℤ_[((D.loc l).PD K).p]) - 1).valuation = 1 ∧
      ιZrec (D.loc l) K LL uZ = (((HW l).W K 1 LL h.2.2).χΓ ((HW l).W K 1 LL h.2.2).gam : ↥(OL LL))
end Formalism.MainNotions.N.Ln03


