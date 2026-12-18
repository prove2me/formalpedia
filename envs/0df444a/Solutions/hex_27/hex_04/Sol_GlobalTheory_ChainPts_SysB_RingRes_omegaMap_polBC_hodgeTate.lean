-- Prove2me | solution 1 for GlobalTheory.ChainPts.SysB.RingRes.omegaMap_polBC_hodgeTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:21:44.182375+00:00
-- url     : https://prove2.me/submissions/39678a6d-4741-4eef-abb2-f7579b63b6ec

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_79.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapPolBCBijective
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_ChainPts_SysB_RingRes_hodgeTate_bcTate
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_68.hex_57.Thm_GlobalTheory_HeckeTate_IsUnimod_skew
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_66.hex_c1.Thm_GlobalTheory_PDivGroup_SemiHom_omega_naturality
import Theorems.hex_b9.hex_dd.Thm_GlobalTheory_PDivGroup_dlog_tateMap
import Theorems.hex_92.hex_49.Thm_GlobalTheory_PDivGroup_hodgeTate_apply
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_PerfdLat_dlog_bcChar
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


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
open CategoryTheory NumberField WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.RingChain
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingRes
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [CommRing A'] {GG : PDivGroup p A} {GG' : PDivGroup p A'}
namespace GlobalTheory.ChainPts.SysB.RingRes
theorem _root_.solution (pol : GG ≅ GG.dual) (skew : GG.bidual.hom ≫ dualHom GG GG.dual pol.hom = -pol.hom)
    (R : Type) [CommRing R] [Algebra A R] (t : GG.Tate) :
    omegaMap _ _ (polBC pol R) (hodgeTate _ (bcTate R t)) = -dlog _ (bcChar R (tateMap _ _ A pol.hom t)) := by
  rw [polBC, omegaMap_comp, LinearMap.comp_apply, hodgeTate_bcTate,
    ← (GG.toBase R).omega_naturality (GG.dual.toBase R) pol.hom _ (fun _ _ => rfl), hodgeTate_apply, ← dlog_tateMap,
    ← tateMap_comp, skew, map_neg, LinearMap.neg_apply, map_neg, map_neg, dlog_bcChar]
end GlobalTheory.ChainPts.SysB.RingRes
