-- Prove2me | solution 3 for GlobalTheory.GKUnitaryRankOne.transv_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:20.671515+00:00
-- url     : https://prove2.me/submissions/7dad8045-f9f7-49b8-8bd1-9000cbe5d91f

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalVectorValueUnitaryRankOneGindikinKarpel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.GKUnitaryRankOne
variable {L : Type} [Field L]
theorem solution {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : L) :
    (((transv i j hij c)⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = 1 - Matrix.single i j c := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Matrix.single; first | rfl | simp_all | ring | omega | grind | aesop)
