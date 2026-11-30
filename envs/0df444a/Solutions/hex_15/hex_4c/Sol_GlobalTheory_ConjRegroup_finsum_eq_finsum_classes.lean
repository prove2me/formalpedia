-- Prove2me | solution 1 for GlobalTheory.ConjRegroup.finsum_eq_finsum_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:02.884068+00:00
-- url     : https://prove2.me/submissions/cd531ab4-0b03-40da-9cb1-e281f189cc58

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_d8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumEqFinsumConjugacyClassesCentraliserCosets
import Theorems.hex_f2.hex_51.Thm_GlobalTheory_ConjRegroup_finsum_fibres
import Theorems.hex_76.hex_f2.Thm_GlobalTheory_ConjRegroup_conj_injective
import Theorems.hex_db.hex_a2.Thm_GlobalTheory_ConjRegroup_range_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.ConjRegroup
namespace GlobalTheory.ConjRegroup
theorem _root_.solution {H : Type} [Group H] (a : H → ℂ) (ha : (Function.support a).Finite) :
    ∑ᶠ γ, a γ = ∑ᶠ c : TwCl (MonoidHom.id H), ∑ᶠ δ : H ⧸ twCent (MonoidHom.id H) c.rep,
      a (Quotient.out δ * c.rep * (Quotient.out δ)⁻¹) := by
  rw [finsum_fibres (fun x => (Quot.mk _ x : TwCl (MonoidHom.id H))) a ha]
  refine finsum_congr fun c => ?_
  rw [← finsum_mem_def, ← range_conj c, finsum_mem_range (conj_injective (TwCl.rep c))]
end GlobalTheory.ConjRegroup
