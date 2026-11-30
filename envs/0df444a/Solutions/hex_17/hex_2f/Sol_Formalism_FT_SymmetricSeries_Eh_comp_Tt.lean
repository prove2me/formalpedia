-- Prove2me | solution 1 for Formalism.FT.SymmetricSeries.Eh_comp_Tt
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T19:01:36.10311+00:00
-- url     : https://prove2.me/submissions/146e8d59-d282-4436-8736-3363ff66b41f

import Definitions.hex_85.hex_3d.Def_Formalism_ArtinHasse_Statement
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
import Theorems.hex_94.hex_12.Thm_Formalism_FT_SymmetricSeries_esymm_hsymm_rel
import Theorems.hex_a8.hex_22.Thm_Formalism_FT_SymmetricSeries_aeval_tri
import Theorems.hex_9d.hex_f9.Thm_Formalism_FT_SymmetricSeries_rel_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.FT Formalism.FT.SymmetricSeries
variable (R : Type*) [CommRing R] (n : ℕ)
variable {R n}
variable (R n)
variable {R n}
namespace Formalism.FT.SymmetricSeries
theorem _root_.solution : (Eh R n).comp (Tt R n) = Ee R n := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, Tt, Ee, Eh, MvPolynomial.aeval_X]
  exact aeval_tri (fun i => MvPolynomial.hsymm (Fin n) R i) (fun i => MvPolynomial.esymm (Fin n) R i)
    (MvPolynomial.hsymm_zero _ _) (MvPolynomial.esymm_zero _ _)
    (fun k hk _ => rel_swap _ _ k (esymm_hsymm_rel k hk)) (j + 1) (by have := j.isLt; omega)
end Formalism.FT.SymmetricSeries
