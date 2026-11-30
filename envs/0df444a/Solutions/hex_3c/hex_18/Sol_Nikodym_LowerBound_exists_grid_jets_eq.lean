-- Prove2me | solution 1 for Nikodym.LowerBound.exists_grid_jets_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:58:18.964133+00:00
-- url     : https://prove2.me/submissions/f5772f38-2023-4a4c-91f1-3b27b52b0f63

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_7b.hex_ca.Thm_Nikodym_LowerBound_exists_jets_eq
import Theorems.hex_35.hex_2b.Thm_Nikodym_LowerBound_liftGrid_injective

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
omit [Fintype F]
namespace Nikodym.LowerBound
theorem _root_.solution [Finite F] (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
    (w : ∀ x : Fin d → F, MvPolynomial (Fin d) K ⧸ jetIdeal I (fun i ↦ algebraMap F K (x i)) r) :
    ∃ f : MvPolynomial (Fin d) K, ∀ x : Fin d → F,
      Ideal.Quotient.mk (jetIdeal I (fun i ↦ algebraMap F K (x i)) r) f = w x :=
  exists_jets_eq I (liftGrid_injective K) r w
end Nikodym.LowerBound
