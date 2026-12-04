-- Prove2me | solution 1 for GlobalTheory.MuOffMove.conjP_notMem_vT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:20:06.832994+00:00
-- url     : https://prove2.me/submissions/1f3aa908-67ba-41b4-8feb-af3e6b95e9b7

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Theorems.hex_fe.hex_4b.Thm_GlobalTheory_MuOffMove_mem_vT
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
open GlobalTheory GlobalTheory.MuOffMove
variable {X : Fields} {Pr : Primes X} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S}
namespace GlobalTheory.MuOffMove
theorem _root_.solution (hPr : Pr.Ok) {u : Pr.Word} {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ Pr.vT u) : conjPrime₂ P ∉ Pr.vT u :=
  fun h => conj_piT_notMem hPr u ⟨P, hP⟩ ((mem_conjP _ _).1 ((mem_vT hPr u _).1 h))
end GlobalTheory.MuOffMove
