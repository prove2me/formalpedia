-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.exists_path_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:17:18.411145+00:00
-- url     : https://prove2.me/submissions/d2d5755d-3262-4aca-815c-686784bd5b66

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Theorems.hex_82.hex_4e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_joinPT_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) (hX : X.Hyp p K) (j : ℤ) (b : ℤ → ℕ)
    (q : X.Idx p K j (X.restr j b)) :
    ∃ (dd b' b'' : Fin (segN X.F j) → ℕ) (P : PPath (r + K) (segN X.F j) (segLL X.F j) dd)
      (P1 : PPath r (segN X.F j) (segLL X.F j) b') (P2 : PPath K (segN X.F j) (segLL X.F j) b''),
      P.mu = q.1.1 ∧ P1.mu = plPart q.1.1 ∧ P2.mu = tanPart q.1.1 ∧ (∀ i, b' i + b'' i = dd i) ∧
      (∀ i, Formalism.MainNotions.CovariantDegrees.CondC (segLL X.F j) (plPart q.1.1) (tanPart q.1.1) i) ∧
      X.IsPATH p K j (X.restr j b) q.1.1 dd ∧ X.IsGood p K j (X.restr j b) q.1.1 ∧
      IsSt (tanPart q.1.1) q.1.2.1 ∧
      (∀ v, q.1.2.2 v + 2 * X.beS p K j (X.restr j b) < X.Qc p K j) ∧
      ∀ (i : Fin (segN X.F j)) (i' : Fin r), segE X.F j i = X.F.fr j i'.val →
        dd i + ∑ c, q.1.2.2 (i', c) = X.restr j b (X.F.fr j i'.val) := by
  obtain ⟨dd, hP, hG, hSt, hu, hd⟩ := q.2
  obtain ⟨P, hPμ⟩ := hP.path
  have hNK : segN X.F j + r ≤ K := le_trans (Nat.add_le_add_right (hX.card j) r) hX.NsK
  have h10 : BracketPolynomialSpan D := hAdm.2.2.2.2.2.2.2.2.2.1
  obtain ⟨b', b'', hsum, ⟨P1, h1⟩, ⟨P2, h2⟩, hC⟩ :=
    (h10 (segN X.F j) r K (segLL X.F j) dd hNK (plPart q.1.1) (tanPart q.1.1)).mp ⟨P, by rw [hPμ, joinPT_parts]⟩
  exact ⟨dd, b', b'', P, P1, P2, hPμ, h1, h2, hsum, hC, hP, hG, hSt, hu, hd⟩
end Formalism.MainNotions.SelectionLemmas.Pf
