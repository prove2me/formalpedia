-- Prove2me | solution 1 for Formalism.L2.Ker.LLz.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:35.223891+00:00
-- url     : https://prove2.me/submissions/765e9ff3-884a-403e-bfc4-866b430e2aba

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
namespace LLz
theorem _root_.solution {r a b c : ℕ} (hb : r ≤ b) {P : Matrix (Fin a) (Fin b) k} {Q : Matrix (Fin b) (Fin c) k} (hP : LLz r P) (hQ : LLz r Q) :
    LLz r (P * Q) := by
  intro i j hi hj
  rw [mul_colA hb P Q hQ i j hj]
  exact Finset.sum_eq_zero fun s _ => by rw [hP _ _ hi (show (Fin.castLE hb s).1 < r from s.2), zero_mul]
end LLz
end Formalism.L2.Ker
