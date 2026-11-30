-- Prove2me | solution 1 for GlobalTheory.HilbAff.glue_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:30:09.820451+00:00
-- url     : https://prove2.me/submissions/f410d27d-7944-443c-8656-8d3aaba80c46

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafComapEqOfOpenCoverStatement
import Definitions.hex_a6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataExtOfOpenCoverStatement
import Definitions.hex_8a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteFlatRankClosedSubschemeOfOpenCoverStatement
import Definitions.hex_ea.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeFunctorIsSheafZariski
import Theorems.hex_56.hex_84.Thm_GlobalTheory_T_exists_idealSheaf_comap_eq_of_openCover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
open GlobalTheory GlobalTheory.HilbAff
namespace GlobalTheory.HilbAff
theorem _root_.solution {X : Scheme.{0}} {ι : Type u} (V : ι → Scheme.{0}) (f : ∀ i, V i ⟶ X)
    (hf : ∀ i, IsOpenImmersion (f i)) (hcov : ∀ x : X, ∃ i y, f i y = x)
    (J : ∀ i, (V i).IdealSheafData)
    (hJ : ∀ i j (Y : Scheme.{0}) (a : Y ⟶ V i) (a' : Y ⟶ V j), a ≫ f i = a' ≫ f j →
      (J i).comap a = (J j).comap a') :
    ∃ I : X.IdealSheafData, ∀ i, I.comap (f i) = J i :=
  GlobalTheory.T.exists_idealSheaf_comap_eq_of_openCover V f hf hcov J hJ
end GlobalTheory.HilbAff
