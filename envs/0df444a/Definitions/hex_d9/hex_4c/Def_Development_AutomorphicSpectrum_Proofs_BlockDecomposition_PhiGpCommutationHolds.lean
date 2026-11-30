-- Prove2me | Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:04:12.091957+00:00
-- url     : https://prove2.me/theorems/d94c2f1f-8272-57e9-bc12-108542d64ee0
-- title:
--   Phi Gp Commutation Holds
-- statement:
--   Definitions and structural lemmas for Phi Gp Commutation Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiGpCommutationHolds.lean

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapIntertwinesRestrictionStatement
import Definitions.hex_19.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelSpanTwistedCharacterStatement
import Definitions.hex_c3.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapInducedSurjectiveIntertwinerStatement
import Definitions.hex_b0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentLeParabolicStatement
import Definitions.hex_df.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjUnipotentCharacterCompatStatement
import Definitions.hex_5c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipotentLiftParabolicProjStatement
import Definitions.hex_5e.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicIffMemEmbeddedStatement
import Definitions.hex_b7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompatStatement
import Definitions.hex_84.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDichotomyStatement
import Definitions.hex_d4.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolicStatement
import Definitions.hex_8d.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddedSmallNeighbourhoodFactorStatement
import Definitions.hex_a5.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProjStatement
import Definitions.hex_72.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirabolicEmbeddingStatement
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentNormalStatement
import Definitions.hex_36.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistEquivStatement
import Definitions.hex_ce.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionCongrEquivStatement
import Definitions.hex_28.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquivStatement
import Definitions.hex_d3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusParabolicProjFactorStatement
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.LeibPhi
section AbsMain
variable {G G' W W' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
end AbsMain
section PhiProd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end PhiProd
section Final
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def twistEquiv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W} (e : ρ.Equiv ρ') (χ : G →* ℂˣ) :
    (twist ρ χ).Equiv (twist ρ' χ) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun (e.isIntertwining' g) v
    show e.toLinearEquiv ((χ g : ℂ) • ρ g v) = (χ g : ℂ) • ρ' g (e.toLinearEquiv v)
    rw [map_smul]
    exact congrArg _ h
def extEquiv {G₁ G₂ M V V' W W' : Type} [Group G₁] [Group G₂] [Group M] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {a : Representation ℂ G₁ V} {a' : Representation ℂ G₁ V'} {b : Representation ℂ G₂ W}
    {b' : Representation ℂ G₂ W'} (e : a.Equiv a') (f : b.Equiv b') (s : M →* G₁ × G₂) :
    Representation.Equiv ((extTensor a b).comp s) ((extTensor a' b').comp s) :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv) fun g => by
    refine TensorProduct.ext' fun v w => ?_
    have h1 := LinearMap.congr_fun (e.isIntertwining' (s g).1) v
    have h2 := LinearMap.congr_fun (f.isIntertwining' (s g).2) w
    show TensorProduct.congr e.toLinearEquiv f.toLinearEquiv (extTensor a b (s g) (v ⊗ₜ w)) =
      extTensor a' b' (s g) (TensorProduct.congr e.toLinearEquiv f.toLinearEquiv (v ⊗ₜ w))
    rw [extTensor_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul, extTensor_tmul]
    exact congrArg₂ _ h1 h2
def eqvOfEq {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ ρ' : Representation ℂ G V} (h : ρ = ρ') :
    ρ.Equiv ρ' := h ▸ Representation.Equiv.refl ρ
end Final
end GlobalTheory.CompanionTheory.LeibPhi
end


