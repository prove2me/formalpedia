-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormGauss.norm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:30.161569+00:00
-- url     : https://prove2.me/submissions/687cc085-322e-4e86-9837-3ff6afcee73b

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Theorems.hex_cb.hex_8f.Thm_GlobalTheory_CompanionTheory_NormGauss_mem_int_iff_ord
import Theorems.hex_d5.hex_b2.Thm_GroundTheory_LocalField_ord_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
namespace GlobalTheory.CompanionTheory.NormGauss
theorem _root_.solution {u : E} (hu : u ∈ 𝒪[E]) : Algebra.norm F u ∈ 𝒪[F] := by
  rcases eq_or_ne u 0 with rfl | h0
  · rw [Algebra.norm_zero]
    exact zero_mem _
  · have hN : Algebra.norm F u ≠ 0 := Algebra.norm_ne_zero_iff.2 h0
    rw [mem_int_iff_ord hN, ord_norm]
    have := (mem_int_iff_ord h0).1 hu
    positivity
end GlobalTheory.CompanionTheory.NormGauss
