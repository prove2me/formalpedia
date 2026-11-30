-- Prove2me | Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:18:25.512183+00:00
-- url     : https://prove2.me/theorems/f9950d2d-44bd-5e93-a882-3bb64168e284
-- title:
--   Joint Type Lattice Saturated
-- statement:
--   Definitions and structural lemmas for Joint Type Lattice Saturated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Low
variable {R σ : Type*} [CommRing R] (w : σ → ℕ)
end Low
abbrev PIdx {N : ℕ} (r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) :=
  {x : ((Fin (N + 1) → Fin r → ℤ) × (ℤ → Finset (Fin r))) × ((Fin (N + 1) → Fin K → ℤ) × (ℤ → Finset (Fin K))) //
    PairPath LL B x.1.1 x.2.1 ∧ IsSt x.1.1 x.1.2 ∧ IsSt x.2.1 x.2.2}
def pvec (O : Type) [CommRing O] {N : ℕ} (r K : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) (x : PIdx r K LL B) :
    MvPolynomial (Fin N × Fin (r + K)) O :=
  PsiPl (K := K) O x.1.1.1 x.1.1.2 * PsiTan (r := r) O x.1.2.1 x.1.2.2
def IntegralJointTypeSum (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (_S : UniformizedDVR p O)
    (N r K : ℕ) [NeZero r] [NeZero K]
    (LL : Letters (Fin N)) (B : Fin N → ℕ), N + r ≤ K →
    ∀ PP : Set ((Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ)),
      (∀ L : List (PathInequality N),
        PP = {q | (∃ P : PPath (r + K) N LL B, P.mu = joinPT q.1 q.2) ∧ ∀ e ∈ L, e.Sat q.1 q.2} →
        (XXZ O PP : Set _) = {f | MvPolynomial.map (algebraMap O (KK O)) f ∈
          ⨆ q ∈ PP, jointType (KK O) LL q.1 q.2})
end Formalism.MainNotions.LemmaBAlt


