-- Prove2me | Definitions.hex_5c.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LbIsoPullPull
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_LbIsoPullPull
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:56:46.438701+00:00
-- url     : https://prove2.me/theorems/5cc0c784-c7a0-5f51-b95c-fea07a51a0ec
-- title:
--   Lb Iso Pull Pull
-- statement:
--   Definitions and structural lemmas for Lb Iso Pull Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/LbIsoPullPull.lean

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_59.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_iB_hom
import Theorems.hex_34.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_iB_isKernel
import Theorems.hex_bc.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_qB_flat
import Theorems.hex_a9.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_qB_sq
import Theorems.hex_65.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_qB_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace PositivityTheory.HtPt.Cf
def PF {k : Type} [Field k] (G : Over (Sp k)) [GrpObj G] (L : LB G.left) : Prop :=
  ∃ (T : TorusExtension G) (M : LB T.B.left),
    letI := T.grpB
    M.IsLB ∧ Out.KTriv T.B M ∧ LBIso L (M.pull T.q.left)
def teBC {k k₂ : Type} [Field k] [Field k₂] (f : Sp k₂ ⟶ Sp k) {G : Over (Sp k)} [GrpObj G]
    (T : TorusExtension G) : TorusExtension ((Over.pullback f).obj G) :=
  letI := T.grpB
  letI := T.addCommGroup
  haveI := T.q_hom
  haveI := T.i_hom
  { X := T.X
    addCommGroup := T.addCommGroup
    free := T.free
    finite := T.finite
    B := (Over.pullback f).obj T.B
    isAbelian :=
      { comm := by have := T.isAbelian.comm; infer_instance
        smooth := by have := T.isAbelian.smooth; show Smooth (pullback.snd _ _); infer_instance
        proper := by have := T.isAbelian.proper; show IsProper (pullback.snd _ _); infer_instance
        geomConnected := by
          have := T.isAbelian.geomConnected; show GeometricallyConnected (pullback.snd _ _); infer_instance }
    q := Out.GtBCPf.qB f T.q
    q_hom := inferInstance
    q_flat := Out.GtBCPf.qB_flat f T.q T.q_flat
    q_surjective := Out.GtBCPf.qB_surj f T.q T.q_surjective
    q_quasiCompact := MorphismProperty.of_isPullback (P := @QuasiCompact) (Out.GtBCPf.qB_sq f T.q) T.q_quasiCompact
    i := Out.GtBCPf.iB f T.X T.i
    i_hom := Out.GtBCPf.iB_hom f T.X T.i
    isKernel := Out.GtBCPf.iB_isKernel f T.X T.q T.i T.isKernel }
end PositivityTheory.HtPt.Cf


