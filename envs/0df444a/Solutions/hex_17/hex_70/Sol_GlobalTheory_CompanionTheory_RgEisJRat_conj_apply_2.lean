-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgEisJRat.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:11.454278+00:00
-- url     : https://prove2.me/submissions/c8350664-35b6-4200-83f1-d91cd40402ce

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_14.hex_6b.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_val
import Theorems.hex_54.hex_80.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_inv_val
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RgEisJRat
theorem _root_.solution (t : Rˣ) (g : GL (ι ⊕ ι) R) (m n : ι ⊕ ι) :
    ((dg ι t * g * (dg ι t)⁻¹ : GL (ι ⊕ ι) R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R) m n =
      Sum.elim (fun _ => 1) (fun _ => (t : R)) m * (g : Matrix (ι ⊕ ι) (ι ⊕ ι) R) m n *
        Sum.elim (fun _ => 1) (fun _ => ((t⁻¹ : Rˣ) : R)) n := by
  rw [Units.val_mul, Units.val_mul, dg_inv_val, dg_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
end GlobalTheory.CompanionTheory.RgEisJRat
