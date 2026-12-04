-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.existsUnique_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:36:58.430583+00:00
-- url     : https://prove2.me/submissions/1abe036c-4082-4406-8a2e-5f8460d04ba5

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_40.hex_f0.Thm_GlobalTheory_FramedCMPointCompare_gx_isPullback
import Theorems.hex_09.hex_5a.Thm_GlobalTheory_FramedCMPointCompare_toFibre_ext
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory.SecTransport GlobalTheory.SecTieEx
open GlobalTheory GlobalTheory.FramedCMPointCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} {c : Coeff l}
variable {Dw : Datum H} {Xo : Moduli Dw l}
namespace GlobalTheory.FramedCMPointCompare
theorem _root_.solution {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {A : Over (Sp S)}
    {ψ : A.left ⟶ Xo.univ.t.G.left} (hp : IsPullback ψ A.hom Xo.univ.t.G.hom x) :
    ∃! eY : A ≅ Over.mk (gxSnd x), eY.hom.left ≫ gxFst x = ψ := by
  have hx := gx_isPullback x
  refine ⟨Over.isoMk (hp.isoIsPullback _ _ hx) (hp.isoIsPullback_hom_snd _ _ hx),
    hp.isoIsPullback_hom_fst _ _ hx, fun e he => Iso.ext (Over.OverMorphism.ext ?_)⟩
  exact toFibre_ext (he.trans (hp.isoIsPullback_hom_fst _ _ hx).symm) (Over.w e.hom)
    (hp.isoIsPullback_hom_snd _ _ hx)
end GlobalTheory.FramedCMPointCompare
