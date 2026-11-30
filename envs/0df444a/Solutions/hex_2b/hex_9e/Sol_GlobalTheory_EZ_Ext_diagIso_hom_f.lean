-- Prove2me | solution 1 for GlobalTheory.EZ.Ext.diagIso_hom_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:32:04.416084+00:00
-- url     : https://prove2.me/submissions/eb53ef8f-8f93-4449-8234-2d6da9b7eae9

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ab.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairPowerSumValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
universe u v
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Ext
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
open GlobalTheory.EtC
variable (R : Type) [CommRing R]
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.EZ.Ext
theorem _root_.solution (X : SimplicialObject Spc) (n : ℕ) :
    (diagIso R X).hom.f (-(n : ℤ)) = (chainsXIso R (bidiag.obj X) n).hom ≫
      ((diagCx ((freeBi R).obj X)).extendXIso ComplexShape.embeddingDownNat (fN n)).inv := by
  change (HomologicalComplex.extendMap ((alternatingFaceMapComplex _).map (diagSIso R X).hom)
    ComplexShape.embeddingDownNat).f (-(n:ℤ)) = _
  rw [HomologicalComplex.extendMap_f _ _ (fN n)]
  have h1 : ((alternatingFaceMapComplex (Shv R)).map (diagSIso R X).hom).f n = 𝟙 _ := by
    rw [AlgebraicTopology.alternatingFaceMapComplex_map_f]; rfl
  rw [h1, Category.id_comp]
  rfl
end GlobalTheory.EZ.Ext
