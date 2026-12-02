-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.FlatBC.flatBC_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:43:49.356148+00:00
-- url     : https://prove2.me/submissions/c77ae2c7-227d-4d1b-932f-0c220d29db68

import Mathlib
import Definitions.hex_c4.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBTransport
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Theorems.hex_24.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_flatBC_gen
import Theorems.hex_7d.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_isoRel_inj_left
import Theorems.hex_1e.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_isoRel_inj_right
import Theorems.hex_0f.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_isoRel
import Theorems.hex_68.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_isoRel_smul
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB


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
open TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {X X' : Scheme.{0}}
  (p : X ⟶ Spec (CommRingCat.of R)) (p' : X' ⟶ Spec (CommRingCat.of S)) (φ : X' ⟶ X)
  (H : IsPullback φ p' p (Spec.map (CommRingCat.ofHom (algebraMap R S))))
include H
namespace ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
theorem _root_.solution [Module.Flat R S] [CompactSpace X]
    (hinter : ∀ U W : X.Opens, IsAffineOpen U → IsAffineOpen W → IsAffineOpen (U ⊓ W))
    (L : LB X) (hL : L.IsLB) (θ : LB.Sec L)
    (hθ : ∀ σ : LB.Sec L, ∃! a : R, ∀ i, σ.f i = algX p (L.U i) a * θ.f i)
    (L' : LB X') (hL' : L'.IsLB) (w : LB.Iso L' (L.pull φ)) (hw : w.IsGen) (σ' : LB.Sec L') (θ2 : LB.Sec (L.pull φ))
    (hσ : IsoRel w σ' θ2)
    (hθ2 : ∀ j (h : (L.pull φ).U j ≤ φ ⁻¹ᵁ L.U (j PUnit.unit)), θ2.f j = (φ.appLE _ _ h).hom (θ.f (j PUnit.unit))) :
    ∀ s' : LB.Sec L', ∃! a : S, ∀ i, s'.f i = algX p' (L'.U i) a * σ'.f i := by
  intro s'
  have hLp : (L.pull φ).IsLB := linComb_isLB L hL _ _
  obtain ⟨s2, hs2⟩ := exists_isoRel hL' hLp hw s'
  obtain ⟨a, ha, hu⟩ := flatBC_gen p p' φ H hinter L hL θ hθ θ2 hθ2 s2
  have hs2a : s2 = smulSec p' (L.pull φ) a θ2 := by
    cases s2 with | mk f cp =>
    simp only [smulSec, LB.Sec.mk.injEq]
    funext i; exact ha i
  refine ⟨a, fun i => ?_, fun b hb => hu b ?_⟩
  · have e : s' = smulSec p' L' a σ' := isoRel_inj_left hLp hs2 (hs2a ▸ isoRel_smul p' hσ a)
    rw [e]; rfl
  · have e : s' = smulSec p' L' b σ' := by
      cases s' with | mk f cp =>
      simp only [smulSec, LB.Sec.mk.injEq]
      funext i; exact hb i
    have e2 : s2 = smulSec p' (L.pull φ) b θ2 := isoRel_inj_right hL' hs2 (e ▸ isoRel_smul p' hσ b)
    intro J
    rw [e2]; rfl
end ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
