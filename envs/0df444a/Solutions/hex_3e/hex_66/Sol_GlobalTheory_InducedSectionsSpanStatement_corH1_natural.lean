-- Prove2me | solution 1 for GlobalTheory.InducedSectionsSpanStatement.corH1_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:29:22.574094+00:00
-- url     : https://prove2.me/submissions/776ee70c-5098-4b33-a1f6-31147941d2e2

import Mathlib
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_83.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferCocycleFormula
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransferContinuousOfContinuousOn
import Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedSectionsSpanStatement
variable {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL]
namespace GlobalTheory.InducedSectionsSpanStatement
theorem _root_.solution [IsTopologicalGroup G'] (ι : G →* G') (hι : Continuous ι)
    (he : Topology.IsEmbedding ι) (ho : IsOpen (ι.range : Set G')) [Fintype (G' ⧸ ι.range)]
    (T₁ T₂ : LocLat G' Qp LL O) (F : LatHom T₁.L T₂.L) (κ : LatticeCohomology (LiftingTheory.resLoc ι hι T₁).L) :
    corH1 ι hι he ho T₂ ((LiftingTheory.resHom ι hι F).H1map κ) = F.H1map (corH1 ι hι he ho T₁ κ) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ κ
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  funext g
  change ∑ q : G' ⧸ ι.range, T₂.ρ (g • q).out
        (F.f (c.1 (Function.invFun ι ((g • q).out⁻¹ * g * q.out))))
    = F.f (∑ q : G' ⧸ ι.range, T₁.ρ (g • q).out
        (c.1 (Function.invFun ι ((g • q).out⁻¹ * g * q.out))))
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ => (F.equiv _ _).symm
end GlobalTheory.InducedSectionsSpanStatement
