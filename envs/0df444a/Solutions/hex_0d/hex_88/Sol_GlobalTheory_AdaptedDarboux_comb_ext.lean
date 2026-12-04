-- Prove2me | solution 1 for GlobalTheory.AdaptedDarboux.comb_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:35:34.868507+00:00
-- url     : https://prove2.me/submissions/f0450ff4-1d94-4c1c-b210-9fde58de0916

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_68.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrixStatement
import Definitions.hex_cb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBlockDecompositionHyperbolicStatement
import Definitions.hex_60.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairSplittingMatrixStatement
import Definitions.hex_b4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticExtensionSymplecticCoordinatesStatement
import Definitions.hex_89.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitian
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
noncomputable section
open GlobalTheory GlobalTheory.AdaptedDarboux
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n₁ d : ℕ}
namespace GlobalTheory.AdaptedDarboux
theorem _root_.solution {u v : Fin (n₁ + 2) × Fin d → R} (h1 : ∀ i l, u (Fin.castAdd 2 i, l) = v (Fin.castAdd 2 i, l))
    (h2 : ∀ t l, u (Fin.natAdd n₁ t, l) = v (Fin.natAdd n₁ t, l)) : u = v := by
  funext k
  rcases k with ⟨i, l⟩
  refine Fin.addCases (fun i => ?_) (fun t => ?_) i
  · exact h1 i l
  · exact h2 t l
end GlobalTheory.AdaptedDarboux
