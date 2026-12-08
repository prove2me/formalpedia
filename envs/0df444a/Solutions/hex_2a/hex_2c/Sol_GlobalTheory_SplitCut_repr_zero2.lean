-- Prove2me | solution 1 for GlobalTheory.SplitCut.repr_zero2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T01:00:28.122956+00:00
-- url     : https://prove2.me/submissions/1a0a4a82-38ff-41da-b987-314363bbcdfe

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElement
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinPartAlgebraMap
import Definitions.hex_f6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSumFiniteCoordsOfInfinitePartZero
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentMulEntryEqZeroOfCutInverse
import Theorems.hex_55.hex_98.Thm_GlobalTheory_InfZeroFinSum_repr_map_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitCut
variable {D : D7}
namespace GlobalTheory.SplitCut
theorem _root_.solution {F E A A' A'' ι : Type} [Field F] [CommRing E] [Algebra F E] [CommRing A] [Algebra F A]
    [CommRing A'] [Algebra F A'] [CommRing A''] [Algebra F A''] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (f : A →ₐ[F] A') (g : A' →ₐ[F] A'') (y : A ⊗[F] E)
    (hy : Algebra.TensorProduct.map g (AlgHom.id F E) (Algebra.TensorProduct.map f (AlgHom.id F E) y) = 0) (k : ι) :
    g (f ((Algebra.TensorProduct.basis A b).repr y k)) = 0 := by
  rw [← GlobalTheory.InfZeroFinSum.repr_map_id b f, ← GlobalTheory.InfZeroFinSum.repr_map_id b g, hy, map_zero, Finsupp.zero_apply]
end GlobalTheory.SplitCut
