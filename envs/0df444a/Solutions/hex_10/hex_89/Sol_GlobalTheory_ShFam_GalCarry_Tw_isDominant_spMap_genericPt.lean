-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.Tw.isDominant_spMap_genericPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:09:51.129859+00:00
-- url     : https://prove2.me/submissions/529d6899-65a6-4824-99e3-82323715a005

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_91.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFrameTriangularThroughStalkFrames
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_a6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedIsoGenericRelation
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure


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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
  GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Tw
namespace GlobalTheory.ShFam.GalCarry.Tw
theorem _root_.solution {F : Type} [Field F] (Y : Var F) {K : Type} [Field K] (a : Y.Fn →+* K) :
    IsDominant (spMap a ≫ genericPt Y) := by
  constructor
  have hz : (spMap a ≫ genericPt Y) (IsLocalRing.closedPoint K) ⤳ genericPoint Y.X := by
    have : (spMap a ≫ genericPt Y) (IsLocalRing.closedPoint K) ∈ Set.range (Y.X.fromSpecStalk (genericPoint Y.X)) :=
      Set.mem_range.2 ⟨spMap a (IsLocalRing.closedPoint K), rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  have hg : genericPoint Y.X ∈ closure (Set.range (spMap a ≫ genericPt Y)) :=
    closure_mono (Set.singleton_subset_iff.2 (Set.mem_range_self _)) (specializes_iff_mem_closure.1 hz)
  have hu : closure ({genericPoint Y.X} : Set Y.X) = Set.univ := genericPoint_spec Y.X
  rw [DenseRange, dense_iff_closure_eq, ← Set.univ_subset_iff, ← hu]
  exact closure_minimal (Set.singleton_subset_iff.2 hg) isClosed_closure
end GlobalTheory.ShFam.GalCarry.Tw
