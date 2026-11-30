-- Prove2me | Definitions.hex_35.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryActionEulerProduct
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryActionEulerProduct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:03:29.454468+00:00
-- url     : https://prove2.me/theorems/3513f874-6207-5fc0-9487-4477af0e8206
-- title:
--   Unitary Action Euler Product
-- statement:
--   Definitions and structural lemmas for Unitary Action Euler Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/UnitaryActionEulerProduct.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.PfAct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
section Coord
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def actMat (n : ℕ) {d M : ℕ} (b : Module.Basis (Fin d) F E) (g : Matrix (Fin M) (Fin M) E) :
    Matrix (Fin n × Fin M × Fin d) (Fin n × Fin M × Fin d) F :=
  fun p q => if p.1 = q.1 then Algebra.leftMulMatrix b (g p.2.1 q.2.1) p.2.2 q.2.2 else 0
variable (R : Type) [CommRing R] [Algebra F R]
def coTup {n M d : ℕ} (b : Module.Basis (Fin d) F E) (X : Fin n → Fin M → R ⊗[F] E) :
    Fin n × Fin M × Fin d → R :=
  fun p => (Algebra.TensorProduct.basis R b).repr (X p.1 p.2.1) p.2.2
def coEquiv {n M d : ℕ} (b : Module.Basis (Fin d) F E) :
    (Fin n → Fin M → R ⊗[F] E) ≃ (Fin n × Fin M × Fin d → R) where
  toFun := coTup R b
  invFun y a i := (Algebra.TensorProduct.basis R b).equivFun.symm fun k => y (a, i, k)
  left_inv X := by
    funext a i
    exact (Algebra.TensorProduct.basis R b).equivFun.symm_apply_apply (X a i)
  right_inv y := by
    funext ⟨a, i, k⟩
    exact congrFun ((Algebra.TensorProduct.basis R b).equivFun.apply_symm_apply
      fun k => y (a, i, k)) k
section Top
variable [TopologicalSpace R] [IsTopologicalRing R]
def coHomeo {n M d : ℕ} (b : Module.Basis (Fin d) F E) :
    (Fin n → Fin M → R ⊗[F] E) ≃ₜ (Fin n × Fin M × Fin d → R) where
  toEquiv := coEquiv R b
  continuous_toFun := by
    refine continuous_pi fun p => ?_
    have h := (TopK.coordHomeo R b).continuous
    exact ((continuous_apply p.2.2).comp h).comp
      ((continuous_apply p.2.1).comp (continuous_apply p.1))
  continuous_invFun := by
    refine continuous_pi fun a => continuous_pi fun i => ?_
    exact (TopK.coordHomeo R b).symm.continuous.comp
      (continuous_pi fun k => continuous_apply (a, i, k))
end Top
end Coord
section Meas
variable {F E : Type} [Field F] [Field E] [Algebra F E] [Module.Finite F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R] [MeasurableSpace R] [BorelSpace R]
end Meas
end GlobalTheory.CompanionTheory.SW.PfAct


