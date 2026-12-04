-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions.condO_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:57:47.602911+00:00
-- url     : https://prove2.me/submissions/cc6691ee-54a5-4100-80ed-e34ac0d44822

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnfoldingOperatorConditions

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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions
open Formalism.L2.Col Formalism.L2.Col.Loc
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions
theorem _root_.solution {X : Formalism.L2.Col.Fields} {SB : Finset (HeightOneSpectrum (𝓞 X.E))} {cst : LocCst X SB} (h : cst.Ok) (P : SB) :
    CondO P.1 (cst.psi P) (cst.D P) :=
  ⟨h.psi_add P, h.psi_int P, h.psi_ne P⟩
end GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions
