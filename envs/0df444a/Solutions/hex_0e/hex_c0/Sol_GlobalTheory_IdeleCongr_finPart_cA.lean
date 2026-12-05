-- Prove2me | solution 1 for GlobalTheory.IdeleCongr.finPart_cA
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:00:44.714927+00:00
-- url     : https://prove2.me/submissions/4768459c-1a6a-4230-8b4a-76a2d3934137

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowOfRestrictsToQuadrati
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNontrivialHeckeChar
import Definitions.hex_ee.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAEMulMem
import Definitions.hex_f0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenSigmaStableUnitNeighborhood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.IdeleCongr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) (y : AdeleRing (𝓞 F) F ⊗[F] E) : HeckeCharacterZeroLocus.ThmBIn.finPart F E (HeckeCharacterZeroLocus.ThmBIn.cA σ y) = HeckeCharacterZeroLocus.ThmBIn.sigR (FiniteAdeleRing (𝓞 F) F) σ (HeckeCharacterZeroLocus.ThmBIn.finPart F E y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [RingHom.map_zero]
  | add x y hx hy => simp only [RingHom.map_add, hx, hy]
  | tmul a x => rfl
