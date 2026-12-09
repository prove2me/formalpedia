-- Prove2me | solution 1 for Formalism.L2.Ker.tl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:37:55.0681+00:00
-- url     : https://prove2.me/submissions/2381e8b9-3930-4473-8b0e-54c5926b36d5

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_31.hex_8d.Thm_Formalism_L2_Ker_mul_colA
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {k K : Type} [CommRing k] [Field K]
namespace Formalism.L2.Ker
theorem _root_.solution {r a b c : ℕ} (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) (P : Matrix (Fin a) (Fin b) k) (Q : Matrix (Fin b) (Fin c) k)
    (hQ : LLz r Q) :
    (P * Q).submatrix (Fin.castLE ha) (Fin.castLE hc) =
      P.submatrix (Fin.castLE ha) (Fin.castLE hb) * Q.submatrix (Fin.castLE hb) (Fin.castLE hc) := by
  ext s t
  rw [Matrix.submatrix_apply, mul_colA hb P Q hQ _ _ (show (Fin.castLE hc t).1 < r from t.2), Matrix.mul_apply]
  rfl
end Formalism.L2.Ker
