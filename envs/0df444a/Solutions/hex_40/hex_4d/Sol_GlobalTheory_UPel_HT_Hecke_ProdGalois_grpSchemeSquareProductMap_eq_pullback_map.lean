-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Hecke.ProdGalois.grpSchemeSquareProductMap_eq_pullback_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:43:30.146099+00:00
-- url     : https://prove2.me/submissions/83d66123-a83a-4048-90dd-640d755db15d

import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_b6.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGaloisCoverGrpSchemeSquareProductMap
import Theorems.hex_36.hex_02.Thm_GlobalTheory_UPel_HT_Hecke_ProdGalois_grpScheme_square_hom_ext_fst_snd
import Theorems.hex_bd.hex_a0.Thm_GlobalTheory_UPel_HT_Hecke_ProdGalois_grpSchemeSquareProductMap_comp_fst
import Theorems.hex_94.hex_2c.Thm_GlobalTheory_UPel_HT_Hecke_ProdGalois_grpSchemeSquareProductMap_comp_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.ProdGalois
variable {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.Hecke.ProdGalois
theorem _root_.solution {A A' : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'] (ψ : A ⟶ A') :
    sq2 ψ = pullback.map A.hom A.hom A'.hom A'.hom ψ.left ψ.left (𝟙 S) (by simp) (by simp) := by
  apply grpScheme_square_hom_ext_fst_snd
  · rw [grpSchemeSquareProductMap_comp_fst]; exact (pullback.lift_fst _ _ _).symm
  · rw [grpSchemeSquareProductMap_comp_snd]; exact (pullback.lift_snd _ _ _).symm
end GlobalTheory.UPel.HT.Hecke.ProdGalois
