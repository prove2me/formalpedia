-- Prove2me | Definitions.hex_8b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopSpacesMapOntoChainTopInCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopSpacesMapOntoChainTopInCoordinates
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:48:18.221714+00:00
-- url     : https://prove2.me/theorems/8b9ca0dc-963b-5294-b409-2170dcb826c1
-- title:
--   Top Spaces Map Onto Chain Top In Coordinates
-- statement:
--   Definitions and structural lemmas for Top Spaces Map Onto Chain Top In Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopSpacesMapOntoChainTopInCoordinates.lean

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_08.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumsEqPairingsTopChainLiftsStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
noncomputable section
namespace GlobalTheory.TopRead
section Gen
variable {K : Type} [Field K] (σ : K →+* ℂ) {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W]
def constrOf (j : (Fin n → K) →ₛₗ[σ] V) (hli : LinearIndependent ℂ fun i => j (Pi.single i 1))
    (hsp : Submodule.span ℂ (Set.range fun i => j (Pi.single i 1)) = ⊤) (a : (Fin n → K) →ₛₗ[σ] W) : V →ₗ[ℂ] W :=
  (Module.Basis.mk hli hsp.ge).constr ℂ (fun k => a (Pi.single k 1))
end Gen
end GlobalTheory.TopRead
namespace GlobalTheory.TopRead
section Iso
variable {K : Type} [Field K] (σ : K →+* ℂ) {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W]
end Iso
end GlobalTheory.TopRead
namespace GlobalTheory.TopRead
end GlobalTheory.TopRead


