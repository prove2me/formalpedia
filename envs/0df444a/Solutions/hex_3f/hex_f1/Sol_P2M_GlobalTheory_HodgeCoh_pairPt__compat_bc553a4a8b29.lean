-- Prove2me | solution 1 for P2M_GlobalTheory_HodgeCoh_pairPt__compat_bc553a4a8b29
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:52:09.960949+00:00
-- url     : https://prove2.me/submissions/c7f76f50-e83f-41cb-ab5b-9cfc1a09747d

import Mathlib
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapSecEq
import Theorems.hex_ae.hex_c3.Thm_GlobalTheory_CechDR_SemiHom_mOm_mOm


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
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}}
variable {s : X ⟶ Sp k} {s' : X' ⟶ Sp k} {f : X' ⟶ X}
namespace GlobalTheory.HodgeCoh
theorem _root_.solution (hf : f ≫ s = s') (q : ℕ) (p : (Pair f)ᵒᵖ)
    (x : (OmF (OPt s) q).obj ((pairPtX hf).G.obj p)) :
    (omMor (pairPtX' hf) q).τ p (((OmF (OPt s) q).map ((pairPtθ hf).app p)).hom x) =
      (omMor (pairPtX hf) q).τ p x :=
  SemiHom.mOm_mOm _ _ _ (fun _ ↦ rfl) x
end GlobalTheory.HodgeCoh
