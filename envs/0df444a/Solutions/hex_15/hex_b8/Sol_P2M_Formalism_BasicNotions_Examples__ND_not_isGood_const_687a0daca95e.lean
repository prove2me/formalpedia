-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_not_isGood_const_687a0daca95e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:29:54.907187+00:00
-- url     : https://prove2.me/submissions/c1677a35-7912-4c14-9731-2fbe1f1742bb

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (Tau : Type) [Fintype Tau]
open Polynomial
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution {N g : ℕ} [Fact g.Prime] {PP J : Type} (f : (ZMod g)[X])
    (χ : PP → J → (ZMod g)ˣ) : ¬ Formalism.CyclotomicNorms.IsGood N g (fun _ : PP => f) χ := by
  rintro ⟨h1, -, -, -, h4, v, q, -, ⟨s, hs'⟩, -, hN, hN3⟩
  have hs : f = q * s := hs'
  have hf0 : f ≠ 0 := (h1 v).1.ne_zero
  have hfN : f.natDegree = N := (h1 v).2.1
  have hq0 : q ≠ 0 := fun h => hf0 (by rw [hs, h, zero_mul])
  have hs0 : s ≠ 0 := fun h => hf0 (by rw [hs, h, mul_zero])
  have hdeg : f.natDegree = q.natDegree + s.natDegree := by
    conv_lhs => rw [hs]
    exact natDegree_mul hq0 hs0
  obtain ⟨_, hv'⟩ := h4 s.natDegree (by omega) (by omega)
  exact hv' ⟨s, ⟨q, by rw [mul_comm]; exact hs⟩, rfl⟩
end Formalism.BasicNotions.Examples₂.ND
