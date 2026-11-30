-- Prove2me | solution 1 for GroundTheory.ProfCoh.IsMultiplicativeOn.rangeStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:35.758131+00:00
-- url     : https://prove2.me/submissions/4d1906d5-5fd2-402e-a865-1ae47ce9a051

import Mathlib
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Definitions.hex_d6.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PowDefs
import Definitions.hex_d5.hex_b4.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ApplySubrepresentationCongr
import Theorems.hex_9a.hex_bb.Thm_GroundTheory_ProfCoh_rangeStepComplex_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u w
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] {R : Type w} [CommMonoid R]
open GroundTheory.ProfCoh.IsMultiplicativeOn
variable {P : ℕ → Prop} {χ : (A : Rep.{u} k G) → [IsDiscreteRep A] → R}
namespace GroundTheory.ProfCoh.IsMultiplicativeOn
theorem _root_.solution (hχ : IsMultiplicativeOn P χ) (hPdvd : ∀ m n, m ∣ n → P n → P m)
    {A : Rep.{u} k G} [IsDiscreteRep A] [Finite A] (T : Module.End k A)
    (hT : ∀ g : G, Commute T (A.ρ g)) (D : Submodule k A) (hD : ∀ g : G, D ≤ D.comap (A.ρ g))
    (hA : P (Nat.card A)) :
    χ (Rep.subrepresentation A D hD) =
      χ (Rep.subrepresentation A _ (inf_ker_le_comap T hT D hD)) *
        χ (Rep.subrepresentation A _ (map_le_comap T hT D hD)) := by
  have hdvd : Nat.card D ∣ Nat.card A :=
    AddSubgroup.card_addSubgroup_dvd_card D.toAddSubgroup
  exact hχ.shortExact (rangeStepComplex_shortExact T hT D hD) (hPdvd _ _ hdvd hA)
end GroundTheory.ProfCoh.IsMultiplicativeOn
