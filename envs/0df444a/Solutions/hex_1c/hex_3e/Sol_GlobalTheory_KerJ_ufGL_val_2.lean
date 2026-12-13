-- Prove2me | solution 2 for GlobalTheory.KerJ.ufGL_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:53:19.54717+00:00
-- url     : https://prove2.me/submissions/6814c76f-addd-4f1a-bc60-c5be76eb4b47

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_2f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvGLawOfFixedCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker MvPolynomial
open GlobalTheory GlobalTheory.KerJ
theorem solution {E : Type} [Field E] [StarRing E] {n : ℕ} (γ : UF E n) :
    ((ufGL E n γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) = LinearMap.toMatrix' γ.1.toLinearMap := by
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
  | (try unfold LinearMap.toMatrix; try unfold toLinearMap; first | rfl | simp_all | ring | omega | grind | aesop)
