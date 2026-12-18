-- Prove2me | Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRankOfTorsionCount
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRankOfTorsionCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:55.517508+00:00
-- url     : https://prove2.me/theorems/d63d8cf9-4ec1-5987-a687-6bc65b53acc5
-- title:
--   Omega Rank Of Torsion Count
-- statement:
--   Definitions and structural lemmas for Omega Rank Of Torsion Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaRankOfTorsionCount.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_14.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtStalkInvariantDifferentialsStatement
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_91.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppLESecEpsZeroEpsFn
import Definitions.hex_c7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSurjective
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Theorems.hex_fd.hex_81.Thm_GlobalTheory_LieVB_TangentSurj_tangent_surjective
import Theorems.hex_3a.hex_01.Thm_GlobalTheory_LieVB_tangent_injective
import Theorems.hex_3a.hex_d5.Thm_GlobalTheory_LieVB_toOmega_smul
import Theorems.hex_9d.hex_9d.Thm_GlobalTheory_OmegaGlobal_toOmega_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.OmegaRankGen
open GlobalTheory.SqZeroPt in

def wmodEquiv (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [QuasiSeparated G.hom] [Smooth G.hom] :
    Wmod G ≃ₗ[R] Pdiv.omega G :=
  LinearEquiv.ofBijective
    ({ toFun := fun w : Wmod G => GlobalTheory.LieVB.toOmega G w
       map_add' := map_add (GlobalTheory.LieVB.toOmega G)
       map_smul' := fun a w => by exact GlobalTheory.LieVB.toOmega_smul (G := G) a w } : Wmod G →ₗ[R] Pdiv.omega G)
    (GlobalTheory.OmegaGlobal.toOmega_bijective R G
      ⟨GlobalTheory.LieVB.tangent_injective R G, GlobalTheory.LieVB.TangentSurj.tangent_surjective R G⟩)
end GlobalTheory.OmegaRankGen


