-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.pow_sum_smul_mem_forms_and_min_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:07:26.122328+00:00
-- url     : https://prove2.me/submissions/40befb96-ec9d-4d39-a82b-bc4cd70c2b7d

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_0d.hex_f9.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_pow_sum_smul_mem_delta_tensor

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
    (ρK : Representation O K (Nabla O r n ν)) :
    (∀ f ∈ AMFK O Γ K ρK, (l : O) ^ (∑ i, e i) • f ∈ formsIn Γ K ρK (Delta O r n hn ν)) ∧
    sInf {J : ℕ | ∀ f ∈ AMFK O Γ K ρK, (l : O) ^ J • f ∈ formsIn Γ K ρK (Delta O r n hn ν)} ≤
      ∑ i, e i := by
  have h1 : ∀ f ∈ AMFK O Γ K ρK, (l : O) ^ (∑ i, e i) • f ∈ formsIn Γ K ρK (Delta O r n hn ν) := by
    intro f hf
    unfold formsIn
    exact ⟨(AMFK O Γ K ρK).smul_mem _ hf, fun g _ => pow_sum_smul_mem_delta_tensor O l hl hlO ι r n hn ν e he (f g)⟩
  exact ⟨h1, Nat.sInf_le h1⟩
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
