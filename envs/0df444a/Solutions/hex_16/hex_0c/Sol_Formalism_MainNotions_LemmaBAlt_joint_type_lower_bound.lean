-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.joint_type_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:20.406306+00:00
-- url     : https://prove2.me/submissions/639e4d2b-da39-4af4-92f7-1f391ed63ace

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Theorems.hex_5a.hex_91.Thm_Formalism_MainNotions_LemmaBAlt_low_prod
import Theorems.hex_12.hex_dc.Thm_Formalism_MainNotions_LemmaBAlt_prod_plTan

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
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB2 : PathWeightComponents D)
    (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (S : UniformizedDVR p O)
    (N r K : ℕ) [NeZero r] [NeZero K]
    (LL : Letters (Fin N)) (B : Fin N → ℕ) (om : Fin N → ℕ) (hK : N + r ≤ K) (h1 : StrictAnti om) (h2 : ∀ i, 0 < om i)
    (nu : Fin (N + 1) → Fin r → ℤ) (ka : Fin (N + 1) → Fin K → ℤ)
    (hP : ∃ P : PPath (r + K) N LL B, P.mu = joinPT nu ka)
    (I' : ℤ → Finset (Fin r)) (I'' : ℤ → Finset (Fin K)) (hI' : IsSt nu I') (hI'' : IsSt ka I'') :
    ∃ I : ℤ → Finset (Fin (r + K)),
      (∀ m ∈ (Psi O (joinPT nu ka) I).support,
        (∑ c ∈ colRange (joinPT nu ka), oc om (joinPT nu ka) c) ≤ monWt LL om m) ∧
      weightedHomogeneousComponent (symWt (r := r) (K := K) LL om)
          (∑ c ∈ colRange (joinPT nu ka), oc om (joinPT nu ka) c) (Psi O (joinPT nu ka) I) =
        PsiPl O nu I' * PsiTan O ka I'' := by
  obtain ⟨P, hPmu⟩ := hP
  have hb := fun c J => hB2 p O S N r K LL B om hK h1 h2 P c J
  rw [hPmu] at hb
  refine ⟨joinI I' I'', ?_⟩
  have := low_prod (symWt (r := r) (K := K) LL om) (colRange (joinPT nu ka))
    (fun c => Kcol O (joinPT nu ka) c N (joinI I' I'' c)) (fun c => oc om (joinPT nu ka) c)
    (fun c _ => (hb c _).1)
  refine ⟨this.1, ?_⟩
  unfold Psi
  rw [this.2, ← prod_plTan O nu ka I' I'' hI' hI'']
  exact Finset.prod_congr rfl fun c _ => (hb c _).2
end Formalism.MainNotions.LemmaBAlt
