-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.exists_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:32:24.450952+00:00
-- url     : https://prove2.me/submissions/b66b3575-f693-4dd9-9ac5-3eb81fba721c

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution {U X : Scheme.{0}} [TopologicalSpace.NoetherianSpace U] (j : U ⟶ X) [IsDominant j] (x : X) :
    ∃ u : U, j u ⤳ x := by
  have hfin : (genericPoints U).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hcl : IsClosed (⋃ u ∈ genericPoints U, closure {j u}) := hfin.isClosed_biUnion fun _ _ => isClosed_closure
  have hsub : Set.range j ⊆ ⋃ u ∈ genericPoints U, closure {j u} := by
    rintro _ ⟨y, rfl⟩
    let g := genericPoints.ofComponent ⟨_, irreducibleComponent_mem_irreducibleComponents y⟩
    have hg : g.1 ⤳ y := (genericPoints.isGenericPoint_ofComponent _).specializes mem_irreducibleComponent
    exact Set.mem_biUnion g.2 (hg.map j.continuous).mem_closure
  have hx : x ∈ ⋃ u ∈ genericPoints U, closure {j u} :=
    hcl.closure_subset_iff.2 hsub (j.denseRange x)
  obtain ⟨u, -, hu⟩ := Set.mem_iUnion₂.1 hx
  exact ⟨u, specializes_iff_mem_closure.2 hu⟩
end GlobalTheory.DefiniteAbelian
