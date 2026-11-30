-- Prove2me | Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:21:53.989126+00:00
-- url     : https://prove2.me/theorems/16159fa8-372e-5184-867d-7b6a71d22c5d
-- title:
--   Rel Index Ne Zero And Le Of Nsmul Mem
-- statement:
--   Definitions and structural lemmas for Rel Index Ne Zero And Le Of Nsmul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/RelIndexNeZeroAndLeOfNsmulMem.lean

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
section Index
end Index
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
section Coordinates
variable (F) in

def coordEquiv (v : Basis ι E W) : W ≃+ (ι → F ⊗[F] E) :=
  v.equivFun.toAddEquiv.trans
    (AddEquiv.piCongrRight fun _ => (Algebra.TensorProduct.lid F E).symm.toAddEquiv)
end Coordinates
section Equivariance
variable (h : HermitianForm F E W) (v : Basis ι E W)
variable [IsTotallyReal F] [IsTotallyComplex E]
end Equivariance
section Lattice
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ F E) (h : HermitianForm F E W)
  (v : Basis ι E W)
def dictLattice (d : ℤ) (g : unitaryPoints F E (gram h.toSesq v) (FinAdele F)) : AddSubgroup W :=
  (coreLattice b (gram h.toSesq v) g).comap
    ((coordEquiv F v : W →+ (ι → F ⊗[F] E)).comp (DistribMulAction.toAddMonoidHom W ((d : E)⁻¹)))
variable {b h v}
variable [IsTotallyReal F] [IsTotallyComplex E]
end Lattice
end GroundTheory.Heights₂.Heights.FiniteCovolume


