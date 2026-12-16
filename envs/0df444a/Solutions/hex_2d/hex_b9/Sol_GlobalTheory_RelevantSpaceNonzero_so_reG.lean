-- Prove2me | solution 1 for GlobalTheory.RelevantSpaceNonzero.so_reG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:30:31.248475+00:00
-- url     : https://prove2.me/submissions/c1f8d454-ed22-4030-9fbc-24d55ec863c6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_3d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitContinuous
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedProductMemSchwartz
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseArchimedeanSchwartzStatement
import Definitions.hex_7e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaRelevantSo
import Theorems.hex_c6.hex_da.Thm_GlobalTheory_RelevantSpaceNonzero_so_reS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.RelevantSpaceNonzero
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.RelevantSpaceNonzero
theorem _root_.solution {a a' : ℕ} (G : Geo σ a a') (V : Spc F E a) (V' : Spc F E a') (W : Spc F E (a + a'))
    (ψ : AddChar (AF F) ℂ) {v : Pl F} (t : E →ₐ[F] Fv F v) : (reG G V V' W).M'.So ψ t = G.M'.So ψ t :=
  so_reS G.M' ψ t
end GlobalTheory.RelevantSpaceNonzero
