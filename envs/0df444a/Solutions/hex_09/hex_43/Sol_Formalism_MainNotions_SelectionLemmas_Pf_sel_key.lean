-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sel_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:14:31.672882+00:00
-- url     : https://prove2.me/submissions/f1027dc1-8414-481f-8e9e-a804cd456953

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_73.hex_08.Def_Lemmata_ComplementLifts_ComplLift
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
import Theorems.hex_97.hex_4b.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sel_red_sum
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution {ι : Type} [Fintype ι] (v : ι → MvPolynomial σ O)
    (hv : LinearIndependent (FF O) fun i => MvPolynomial.map (IsLocalRing.residue O) (v i))
    {ϖ : O} (hϖ : Irreducible ϖ) (c : ι → O) (x : MvPolynomial σ O) (h : ∑ i, c i • v i = ϖ • x) :
    ∃ c' : ι → O, (∀ i, c i = ϖ * c' i) ∧ ∑ i, c' i • v i = x := by
  have hres : IsLocalRing.residue O ϖ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    exact hϖ.not_isUnit
  have h1 : ∑ i, IsLocalRing.residue O (c i) • MvPolynomial.map (IsLocalRing.residue O) (v i) = 0 := by
    rw [← sel_red_sum, h, smul_eq_C_mul, map_mul, map_C, hres, C_0, zero_mul]
  have h2 := Fintype.linearIndependent_iff.mp hv _ h1
  have h3 : ∀ i, ϖ ∣ c i := fun i => by
    have := (IsLocalRing.residue_eq_zero_iff _).mp (h2 i)
    rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at this
  choose c' hc' using h3
  refine ⟨c', hc', ?_⟩
  have h4 : ϖ • ∑ i, c' i • v i = ϖ • x := by
    rw [← h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc' i, mul_smul]
  exact smul_right_injective _ hϖ.ne_zero h4
end Formalism.MainNotions.SelectionLemmas.Pf
