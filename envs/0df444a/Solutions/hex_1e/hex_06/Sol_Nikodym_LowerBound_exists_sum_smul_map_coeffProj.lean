-- Prove2me | solution 1 for Nikodym.LowerBound.exists_sum_smul_map_coeffProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:55:04.500705+00:00
-- url     : https://prove2.me/submissions/eda7d0a5-49c7-4eab-ae3d-5b71af744741

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_cd.hex_d2.Thm_Nikodym_LowerBound_sum_smul_map_coeffProj

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution {β : Type*} (b : Module.Basis β K K')
    (g' : MvPolynomial (Fin d) K') :
    ∃ s : Finset β, g' = ∑ j ∈ s, b j • ι (coeffProj (b.coord j) g') := by
  classical
  exact ⟨g'.support.biUnion fun α ↦ (b.repr (g'.coeff α)).support,
    (sum_smul_map_coeffProj b g' fun α hα ↦
      Finset.subset_biUnion_of_mem (fun α ↦ (b.repr (g'.coeff α)).support) hα).symm⟩
end Nikodym.LowerBound
