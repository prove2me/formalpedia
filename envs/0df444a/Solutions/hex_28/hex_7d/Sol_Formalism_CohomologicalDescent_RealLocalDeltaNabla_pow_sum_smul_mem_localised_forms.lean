-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.pow_sum_smul_mem_localised_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:42.102786+00:00
-- url     : https://prove2.me/submissions/1c704e28-dc8a-4725-9af5-cff28d865691

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_34.hex_30.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_pow_sum_smul_mem_forms_and_min_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.RealLocalDeltaNabla
open Formalism.GradedWeylDivisibility Formalism.UG Formalism.RankGapBounds.JumpSetsAlt Formalism.RankGapBounds.FormsTensorLocalization Formalism.CohomologicalDescent.LA Formalism.CohomologicalDescent.SL2BinomialLattices
variable (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] [CharZero O] (l : ℕ) (hl : l.Prime)
  (hlO : ¬ IsUnit (l : O)) (ι : Type) [Fintype ι] (r n : ι → ℕ) (hn : ∀ i, n i ≤ r i)
  (ν : ∀ i, Fin (n i) → ℕ) (e : ι → ℕ) (he : ∀ i, InclZ (r i) (n i) (hn i) (ν i) l (e i))
include hl hlO he
namespace Formalism.CohomologicalDescent.RealLocalDeltaNabla
theorem _root_.solution (G : Type) [Group G] (Γ K : Subgroup G)
    (ρK : Representation O K (Nabla O r n ν))
    (T : Type) [CommRing T] [Algebra O T] [Module T (AMFK O Γ K ρK)]
    [IsScalarTower O T (AMFK O Γ K ρK)] (S : Submonoid T) :
    (∀ y : LocalizedModule S (AMFK O Γ K ρK),
        (algebraMap O T (l : O)) ^ (∑ i, e i) • y ∈
          locSet S {x : AMFK O Γ K ρK | (x : G → Nabla O r n ν) ∈
            formsIn Γ K ρK (Delta O r n hn ν)}) ∧
    sInf {J : ℕ | ∀ y : LocalizedModule S (AMFK O Γ K ρK),
        (algebraMap O T (l : O)) ^ J • y ∈
          locSet S {x : AMFK O Γ K ρK | (x : G → Nabla O r n ν) ∈
            formsIn Γ K ρK (Delta O r n hn ν)}} ≤ ∑ i, e i := by
  have h1 : ∀ y : LocalizedModule S (AMFK O Γ K ρK),
        (algebraMap O T (l : O)) ^ (∑ i, e i) • y ∈
          locSet S {x : AMFK O Γ K ρK | (x : G → Nabla O r n ν) ∈
            formsIn Γ K ρK (Delta O r n hn ν)} := by
    intro y
    induction y using LocalizedModule.induction_on with
    | h m s =>
      refine ⟨((l : O) ^ (∑ i, e i)) • m, ?_, s, ?_⟩
      · exact (pow_sum_smul_mem_forms_and_min_le O l hl hlO ι r n hn ν e he G Γ K ρK).1 _ m.2
      · rw [LocalizedModule.smul'_mk, ← map_pow, algebraMap_smul]
  exact ⟨h1, Nat.sInf_le h1⟩
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
