-- Prove2me | solution 1 for GlobalTheory.GyLat.latTied_fillsC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T05:01:50.970496+00:00
-- url     : https://prove2.me/submissions/214c28fb-56e3-453f-bc59-a9636117f5ae

import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_4a.hex_bf.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ComparisonZeroEmbedding
import Definitions.hex_cb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeLayerTrueColumnsSizeFree
import Theorems.hex_f8.hex_af.Thm_GlobalTheory_GyLat_latTiedAt_canon
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_64.hex_e9.Thm_Formalism_L2_G_latTied_iff
import Theorems.hex_5c.hex_64.Thm_Formalism_L2_G_rRec_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GyLat
open Formalism.L2.G Formalism.MainNotions.G Formalism.UG Formalism.FrobeniusOrbits
attribute [local instance] Formalism.BasicNotions.factResChar
variable (D : D7) (sc : Scale) (Ce : ℝ)
  (Lc : ∀ u, ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u))
  (X : ∀ u (w : D.what₂.places.Pl), GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w) →
    LocPack D u (Lc u) (D.what₂.places.resChar w))
  (hd : ∀ u w h, ((X u w h).gat (rSc sc D.R.k (D.what₂.places.resChar w)) (epSc D.R sc Ce (D.what₂.places.resChar w))).d =
    Module.finrank ℂ (D.mem u).A.Mu0)
set_option maxHeartbeats 4000000
namespace GlobalTheory.GyLat
theorem _root_.solution (c : ℕ) (hcl : ∀ u, CloudBound (recG D sc Ce Lc X hd) u c)
    (Lv : ∀ u w h, Levels (fillsC D sc Ce Lc X hd c hcl u w h)) (Ch : ∀ u w h, Chain (Lv u w h))
    (Vram : ∀ u w h, Submodule ((recG D sc Ce Lc X hd).gat u w h).O ((recG D sc Ce Lc X hd).gat u w h).Fn)
    (L : SizeData₂ (recG D sc Ce Lc X hd)) (hsc : L.sc = sc) (hcc : (c : ℝ) ≤ cG L) (Xi : Inst (recG D sc Ce Lc X hd) L)
    (hb : ∀ h t, Xi.bs h t = Formalism.L2.GlobalTheoryTheory.Arith.bsH h t)
    (hfill : D.what₂.places.Pl → ∀ j ∈ SizeData₂.lifts (recG D sc Ce Lc X hd), ∀ (τ : D.what₂.Tau) (z : Bool × HH D),
      (D.eTau τ : D.R.GG) = plGG D z → fill Xi (bL L) j z = wj (recG D sc Ce Lc X hd) j τ) :
    LatTied (gatTiesG D sc Ce Lc X hd) Xi
      ⟨fun _ w _ => vOfH D.R.toFrame (hP D (D.what₂.places.resChar w)), fillsC D sc Ce Lc X hd c hcl, Lv, Ch, Vram⟩ := by
  rw [latTied_iff]
  intro (u : D.what₂.Word) (w : D.what₂.places.Pl) (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
  exact latTiedAt_canon (D := recG D sc Ce Lc X hd) L Xi hb (hfill w) u h.2.2.1 (X u w h).hS
    (rSc sc D.R.k (D.what₂.places.resChar w)) (by rw [rRec_eq, hsc]; rfl) (Lc u) (X u w h).I (X u w h).ψ (repP (Lc u) _)
    (epSc D.R sc Ce (D.what₂.places.resChar w)) c (hcl u) hcc
end GlobalTheory.GyLat
